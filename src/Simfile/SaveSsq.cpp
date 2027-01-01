#include <Core/Core.h>
#include <Core/StringUtils.h>

#include <Managers/StyleMan.h>

#include <Simfile/Chart.h>
#include <Simfile/Notes.h>
#include <Simfile/SegmentGroup.h>
#include <Simfile/Simfile.h>
#include <Simfile/Tempo.h>

#include <System/Debug.h>
#include <System/File.h>

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <map>
#include <set>
#include <utility>
#include <vector>

namespace Vortex {
namespace Ssq {
namespace {

constexpr double TICKS_PER_BEAT = 1024.0;
constexpr double TICKS_PER_ROW =
    TICKS_PER_BEAT / static_cast<double>(ROWS_PER_BEAT);
constexpr double CLEARED_DELAY_SEC = 3.0;
constexpr double END_DELAY_SEC = 3.5;

inline void AppendU16LE(std::vector<uint8_t>& out, uint16_t v) {
    out.push_back(static_cast<uint8_t>(v & 0xFF));
    out.push_back(static_cast<uint8_t>((v >> 8) & 0xFF));
}

inline void AppendU32LE(std::vector<uint8_t>& out, uint32_t v) {
    out.push_back(static_cast<uint8_t>(v & 0xFF));
    out.push_back(static_cast<uint8_t>((v >> 8) & 0xFF));
    out.push_back(static_cast<uint8_t>((v >> 16) & 0xFF));
    out.push_back(static_cast<uint8_t>((v >> 24) & 0xFF));
}

inline void AppendI32LE(std::vector<uint8_t>& out, int32_t v) {
    AppendU32LE(out, static_cast<uint32_t>(v));
}

inline uint16_t ReadU16LE(const uint8_t* p) {
    return static_cast<uint16_t>(p[0] | (p[1] << 8));
}

inline uint32_t ReadU32LE(const uint8_t* p) {
    return static_cast<uint32_t>(p[0]) | (static_cast<uint32_t>(p[1]) << 8) |
           (static_cast<uint32_t>(p[2]) << 16) |
           (static_cast<uint32_t>(p[3]) << 24);
}

inline int32_t ReadI32LE(const uint8_t* p) {
    return static_cast<int32_t>(ReadU32LE(p));
}

inline int32_t RowToTick(int row) {
    return std::max(0, static_cast<int32_t>(std::llround(
                           static_cast<double>(row) * TICKS_PER_ROW)));
}

static bool GetChartParam(const Chart* chart, uint16_t& outParam,
                          int& outNumCols) {
    if (!chart || !chart->style) return false;
    const std::string& id = chart->style->id;
    const bool isSingle = (id == "dance-single" && chart->style->numCols == 4);
    const bool isDouble = (id == "dance-double" && chart->style->numCols == 8);
    if (!isSingle && !isDouble) return false;

    uint16_t diffCode = 0;
    switch (chart->difficulty) {
        case DIFF_BEGINNER:
            diffCode = 0x0400;
            break;
        case DIFF_EASY:
            diffCode = 0x0100;
            break;
        case DIFF_MEDIUM:
            diffCode = 0x0200;
            break;
        case DIFF_HARD:
            diffCode = 0x0300;
            break;
        case DIFF_CHALLENGE:
            diffCode = 0x0600;
            break;
        default:
            return false;
    }

    outNumCols = isSingle ? 4 : 8;
    outParam = static_cast<uint16_t>(diffCode | (isSingle ? 0x14 : 0x18));
    return true;
}

static void AppendChunk(std::vector<uint8_t>& out, uint16_t ctype,
                        uint16_t param, const std::vector<uint8_t>& pay) {
    uint32_t sz = static_cast<uint32_t>(8 + pay.size());
    AppendU32LE(out, sz);
    AppendU16LE(out, ctype);
    AppendU16LE(out, param);
    out.insert(out.end(), pay.begin(), pay.end());
}

struct TempoKnot {
    double tick = 0.0;
    double sec = 0.0;
};

struct TempoTimeline {
    uint16_t fps = 1000;
    double firstBpm = static_cast<double>(SIM_DEFAULT_BPM);
    double lastBpm = static_cast<double>(SIM_DEFAULT_BPM);
    std::vector<TempoKnot> knots;

    explicit TempoTimeline(const Simfile* sim) {
        fps = (sim->ssqFps > 0) ? sim->ssqFps : 1000;

        std::map<int, double> bpmMap;
        for (auto it = sim->tempo->segments->begin<BpmChange>(),
                  end = sim->tempo->segments->end<BpmChange>();
             it != end; ++it) {
            if (it->bpm > 0.0) {
                bpmMap[std::max(0, it->row)] = it->bpm;
            }
        }
        if (bpmMap.empty()) {
            bpmMap[0] = static_cast<double>(SIM_DEFAULT_BPM);
        } else if (bpmMap.begin()->first > 0) {
            bpmMap[0] = bpmMap.begin()->second;
        }

        std::vector<std::pair<int, double>> bpms(bpmMap.begin(), bpmMap.end());
        firstBpm = bpms.front().second;
        lastBpm = bpms.back().second;

        std::map<int, double> stops;
        for (auto it = sim->tempo->segments->begin<Stop>(),
                  end = sim->tempo->segments->end<Stop>();
             it != end; ++it) {
            if (it->seconds > 0.0) {
                stops[std::max(0, it->row)] += it->seconds;
            }
        }

        std::set<int> knotRows;
        knotRows.insert(0);
        for (const auto& b : bpms) knotRows.insert(b.first);
        for (const auto& s : stops) knotRows.insert(s.first);

        auto rowToSecNoStops = [&](int row) -> double {
            double sec = -sim->tempo->offset;
            for (size_t i = 0; i < bpms.size(); ++i) {
                int r0 = bpms[i].first;
                int r1 = (i + 1 < bpms.size()) ? bpms[i + 1].first : row;
                if (row <= r0) break;
                int hi = (i + 1 == bpms.size()) ? row : std::min(row, r1);
                double beats = static_cast<double>(hi - r0) /
                               static_cast<double>(ROWS_PER_BEAT);
                sec += beats * (60.0 / bpms[i].second);
            }
            return sec;
        };

        double accStop = 0.0;
        for (int r : knotRows) {
            double baseSec = rowToSecNoStops(r) + accStop;
            double tk = static_cast<double>(RowToTick(r));
            knots.push_back({tk, baseSec});

            auto sit = stops.find(r);
            if (sit != stops.end() && sit->second > 0.0) {
                accStop += sit->second;
                knots.push_back({tk, baseSec + sit->second});
            }
        }
    }

    double tickToSec(int32_t tk) const {
        if (knots.empty()) return 0.0;
        const double t = static_cast<double>(tk);
        if (t < knots.front().tick) {
            return knots.front().sec - (knots.front().tick - t) *
                                           (60.0 / (firstBpm * TICKS_PER_BEAT));
        }
        for (size_t i = 0; i + 1 < knots.size(); ++i) {
            const double t0 = knots[i].tick;
            const double t1 = knots[i + 1].tick;
            if (t1 > t0 && t >= t0 && t < t1) {
                return knots[i].sec +
                       (knots[i + 1].sec - knots[i].sec) * (t - t0) / (t1 - t0);
            }
        }
        return knots.back().sec +
               (t - knots.back().tick) * (60.0 / (lastBpm * TICKS_PER_BEAT));
    }

    int32_t secToTick(double sec) const {
        if (knots.empty()) return 0;
        if (sec <= knots.front().sec) {
            double tk = knots.front().tick - (knots.front().sec - sec) *
                                                 (firstBpm / 60.0) *
                                                 TICKS_PER_BEAT;
            return std::max<int32_t>(0, static_cast<int32_t>(std::llround(tk)));
        }
        for (size_t i = 0; i + 1 < knots.size(); ++i) {
            const double s0 = knots[i].sec;
            const double s1 = knots[i + 1].sec;
            if (sec >= s0 && sec <= s1) {
                if (knots[i + 1].tick == knots[i].tick) {
                    return std::max<int32_t>(
                        0, static_cast<int32_t>(std::llround(knots[i].tick)));
                }
                if (s1 > s0) {
                    double tk =
                        knots[i].tick + (knots[i + 1].tick - knots[i].tick) *
                                            (sec - s0) / (s1 - s0);
                    return std::max<int32_t>(
                        0, static_cast<int32_t>(std::llround(tk)));
                }
            }
        }
        double tk = knots.back().tick + (sec - knots.back().sec) *
                                            (lastBpm / 60.0) * TICKS_PER_BEAT;
        return std::max<int32_t>(0, static_cast<int32_t>(std::llround(tk)));
    }

    void buildTempoPoints(int32_t c2EndTick, std::vector<int32_t>& outTicks,
                          std::vector<int32_t>& outFrames) const {
        outTicks.clear();
        outFrames.clear();

        const double fpsD = static_cast<double>(fps);
        const int32_t endTk = std::max<int32_t>(0, c2EndTick);

        for (const TempoKnot& k : knots) {
            int32_t tk = static_cast<int32_t>(std::llround(k.tick));
            if (tk >= endTk) break;
            int32_t fr = static_cast<int32_t>(std::llround(k.sec * fpsD));
            if (!outTicks.empty() && outTicks.back() == tk &&
                fr <= outFrames.back()) {
                continue;
            }
            outTicks.push_back(tk);
            outFrames.push_back(fr);
        }

        // Always anchor the final Chunk 1 point at Chunk 2's final 0x0402
        // tick so gamemdx.dll (0x18011EE30) emits it before ending the merge
        // loop and interpolates timestamps for all notes and 0x0302.
        if (outTicks.empty() || outTicks.back() < endTk) {
            int32_t frEnd =
                static_cast<int32_t>(std::llround(tickToSec(endTk) * fpsD));
            outTicks.push_back(endTk);
            outFrames.push_back(frEnd);
        }
    }
};

static int32_t FindFreeSplitTick(int32_t baseTick,
                                 const std::set<int32_t>& used) {
    static const int32_t deltas[] = {4, 1, 2, 3, 5, 6, 7, 8};
    for (int32_t d : deltas) {
        if (used.find(baseTick + d) == used.end()) return baseTick + d;
    }
    return baseTick + 4;
}

struct StepEntry {
    int32_t tick = 0;
    uint8_t note = 0;
    uint8_t tailMask = 0;
    uint8_t tailSub = 0;
};

struct FreezeSpan {
    int32_t startTick = 0;
    int32_t endTick = 0;
    int col = 0;
};

static std::vector<uint8_t> BuildStepChunk(const Chart* chart, int numCols,
                                           int& outQuadSplits,
                                           int& outSkippedShockInFreeze,
                                           int32_t& ioLastTick) {
    std::map<int32_t, uint8_t> tapMasks;
    std::map<int32_t, uint8_t> mineMasks;
    std::vector<FreezeSpan> freezeSpans;

    for (const Note& n : chart->notes) {
        if (static_cast<int>(n.col) >= numCols) continue;
        int32_t tk = RowToTick(n.row);
        uint8_t bit = static_cast<uint8_t>(1U << n.col);

        if (n.type == NOTE_MINE) {
            mineMasks[tk] |= bit;
            if (tk > ioLastTick) ioLastTick = tk;
        } else if (n.type == NOTE_STEP_OR_HOLD || n.type == NOTE_ROLL) {
            tapMasks[tk] |= bit;
            if (tk > ioLastTick) ioLastTick = tk;
            if (n.endrow > n.row) {
                int32_t endTk = RowToTick(n.endrow);
                if (endTk > tk) {
                    freezeSpans.push_back({tk, endTk, static_cast<int>(n.col)});
                    if (endTk > ioLastTick) ioLastTick = endTk;
                }
            }
        }
    }

    auto hasActiveFreezeOnPad = [&](int32_t tk, int padStart,
                                    int padEnd) -> bool {
        for (const FreezeSpan& sp : freezeSpans) {
            if (sp.col >= padStart && sp.col < padEnd && sp.startTick <= tk &&
                tk <= sp.endTick) {
                return true;
            }
        }
        return false;
    };

    std::set<int32_t> allTicks;
    for (const auto& kv : tapMasks) allTicks.insert(kv.first);
    for (const auto& kv : mineMasks) allTicks.insert(kv.first);

    std::set<int32_t> usedTicks = allTicks;
    std::vector<StepEntry> tapEntries;
    std::set<int32_t> occupiedTicks;

    for (int32_t tk : allTicks) {
        uint8_t tap = tapMasks.count(tk) ? tapMasks[tk] : 0;
        uint8_t mine = mineMasks.count(tk) ? mineMasks[tk] : 0;

        if (numCols == 4) {
            if (mine != 0 && hasActiveFreezeOnPad(tk, 0, 4)) {
                mine = 0;
                ++outSkippedShockInFreeze;
            }
            if (mine != 0) {
                tapEntries.push_back({tk, 0x0F, 0x00, 0x00});  // Shock Arrow
                occupiedTicks.insert(tk);
            } else if (tap == 0x0F) {
                // Protect normal Quad from becoming a Shock Arrow.
                int32_t splitTk = FindFreeSplitTick(tk, usedTicks);
                usedTicks.insert(splitTk);
                tapEntries.push_back({tk, 0x07, 0x00, 0x00});
                tapEntries.push_back({splitTk, 0x08, 0x00, 0x00});
                occupiedTicks.insert(tk);
                occupiedTicks.insert(splitTk);
                ++outQuadSplits;
            } else if (tap != 0) {
                tapEntries.push_back({tk, tap, 0x00, 0x00});
                occupiedTicks.insert(tk);
            }
        } else {
            uint8_t p1Tap = tap & 0x0F;
            uint8_t p2Tap = tap & 0xF0;
            uint8_t p1Mine = mine & 0x0F;
            uint8_t p2Mine = mine & 0xF0;

            if (p1Mine != 0 && hasActiveFreezeOnPad(tk, 0, 4)) {
                p1Mine = 0;
                ++outSkippedShockInFreeze;
            }
            if (p2Mine != 0 && hasActiveFreezeOnPad(tk, 4, 8)) {
                p2Mine = 0;
                ++outSkippedShockInFreeze;
            }

            // Emit pure 0x0F / 0xF0 / 0xFF shock bytes so every DDR engine
            // recognizes Shock Arrows cleanly even when paired with steps.
            if (p1Mine != 0 && p2Mine != 0) {
                tapEntries.push_back({tk, 0xFF, 0x00, 0x00});
                occupiedTicks.insert(tk);
            } else {
                uint8_t shockByte = 0;
                uint8_t normalByte = 0;
                uint8_t splitExtra = 0;

                if (p1Mine != 0) {
                    shockByte = 0x0F;
                } else if (p1Tap == 0x0F) {
                    normalByte |= 0x07;
                    splitExtra |= 0x08;
                    ++outQuadSplits;
                } else {
                    normalByte |= p1Tap;
                }

                if (p2Mine != 0) {
                    shockByte = 0xF0;
                } else if (p2Tap == 0xF0) {
                    normalByte |= 0x70;
                    splitExtra |= 0x80;
                    ++outQuadSplits;
                } else {
                    normalByte |= p2Tap;
                }

                if (shockByte != 0) {
                    tapEntries.push_back({tk, shockByte, 0x00, 0x00});
                    occupiedTicks.insert(tk);
                }
                if (normalByte != 0) {
                    tapEntries.push_back({tk, normalByte, 0x00, 0x00});
                    occupiedTicks.insert(tk);
                }
                if (splitExtra != 0) {
                    int32_t splitTk = FindFreeSplitTick(tk, usedTicks);
                    usedTicks.insert(splitTk);
                    tapEntries.push_back({splitTk, splitExtra, 0x00, 0x00});
                    occupiedTicks.insert(splitTk);
                }
            }
        }
    }

    // Emit one single-bit freeze tail entry per column (matching stock Konami
    // DDR .ssq files where multi-bit tail masks never appear). Shift -64 ticks
    // if colliding with a tap/shock, while guaranteeing tailTick > startTick.
    std::set<std::pair<int32_t, int>> emittedTails;
    std::vector<StepEntry> tailEntries;
    for (const FreezeSpan& sp : freezeSpans) {
        int32_t tk = sp.endTick;
        if (occupiedTicks.find(tk) != occupiedTicks.end()) {
            int32_t shifted = tk - 64;
            if (shifted > sp.startTick) {
                tk = shifted;
            } else if (sp.endTick - 1 > sp.startTick) {
                tk = sp.endTick - 1;
            } else {
                continue;
            }
        }
        if (emittedTails.insert({tk, sp.col}).second) {
            tailEntries.push_back(
                {tk, 0x00, static_cast<uint8_t>(1U << sp.col), 0x01});
        }
    }

    std::vector<StepEntry> entries;
    entries.reserve(tapEntries.size() + tailEntries.size());
    for (const StepEntry& e : tailEntries) {
        entries.push_back(e);
    }
    for (const StepEntry& e : tapEntries) {
        entries.push_back(e);
    }

    std::sort(entries.begin(), entries.end(),
              [](const StepEntry& a, const StepEntry& b) {
                  if (a.tick != b.tick) return a.tick < b.tick;
                  int ta = (a.note == 0 ? 0 : 1);
                  int tb = (b.note == 0 ? 0 : 1);
                  if (ta != tb) return ta < tb;
                  if (ta == 0) return a.tailMask < b.tailMask;
                  return a.note < b.note;
              });

    std::vector<uint8_t> pay;
    AppendU32LE(pay, static_cast<uint32_t>(entries.size()));
    for (const StepEntry& e : entries) AppendI32LE(pay, e.tick);
    for (const StepEntry& e : entries) pay.push_back(e.note);

    if (!tailEntries.empty()) {
        if ((pay.size() & 1U) != 0) pay.push_back(0);
        for (const StepEntry& e : entries) {
            if (e.note == 0) {
                pay.push_back(e.tailMask);
                pay.push_back(e.tailSub);
            }
        }
    }

    while (((8 + pay.size()) % 4) != 0) pay.push_back(0);
    return pay;
}

struct EventChunkResult {
    uint16_t param = 1;
    std::vector<uint8_t> payload;
    int32_t endTick = 0;
};

static EventChunkResult BuildEventChunk(const Simfile* sim,
                                        const TempoTimeline& timeline,
                                        int32_t lastNoteTick) {
    double lastSec = timeline.tickToSec(std::max<int32_t>(0, lastNoteTick));
    int32_t clearedTick = timeline.secToTick(lastSec + CLEARED_DELAY_SEC);
    int32_t endTick = timeline.secToTick(lastSec + END_DELAY_SEC);
    if (endTick <= clearedTick) endTick = clearedTick + 1024;

    for (const SsqRawChunk& raw : sim->ssqExtraChunks) {
        if (raw.type == 2 && raw.payload.size() >= 4) {
            uint32_t cnt = ReadU32LE(raw.payload.data());
            if (4 + static_cast<size_t>(cnt) * 6 <= raw.payload.size()) {
                std::vector<std::pair<int32_t, uint16_t>> events;
                events.reserve(cnt);
                for (uint32_t i = 0; i < cnt; ++i) {
                    int32_t t = ReadI32LE(raw.payload.data() + 4 + i * 4);
                    uint16_t e =
                        ReadU16LE(raw.payload.data() + 4 + cnt * 4 + i * 2);
                    events.emplace_back(t, e);
                }

                int32_t maxClearedTick = -1;
                for (auto& ev : events) {
                    if (ev.second == 0x0302) {
                        ev.first = std::max(ev.first, clearedTick);
                        maxClearedTick = std::max(maxClearedTick, ev.first);
                    }
                }
                for (auto& ev : events) {
                    if (ev.second == 0x0402) {
                        ev.first = std::max(ev.first, endTick);
                        if (maxClearedTick >= 0 && ev.first <= maxClearedTick) {
                            ev.first = maxClearedTick + 1024;
                        }
                    }
                }

                std::stable_sort(events.begin(), events.end(),
                                 [](const std::pair<int32_t, uint16_t>& a,
                                    const std::pair<int32_t, uint16_t>& b) {
                                     if (a.first != b.first)
                                         return a.first < b.first;
                                     int ea = (a.second == 0x0402) ? 1 : 0;
                                     int eb = (b.second == 0x0402) ? 1 : 0;
                                     return ea < eb;
                                 });

                std::vector<uint8_t> pay;
                AppendU32LE(pay, cnt);
                for (const auto& ev : events) AppendI32LE(pay, ev.first);
                for (const auto& ev : events) AppendU16LE(pay, ev.second);
                while (((8 + pay.size()) % 4) != 0) pay.push_back(0);

                EventChunkResult res;
                res.param = raw.param;
                res.payload = std::move(pay);
                res.endTick = events.empty() ? endTick : events.back().first;
                return res;
            }
        }
    }

    clearedTick = std::max<int32_t>(clearedTick, 5120);
    endTick = std::max<int32_t>(endTick, clearedTick + 1024);

    const int32_t evTicks[] = {0, 0, 4096, 4096, clearedTick, endTick};
    const uint16_t evCodes[] = {0x0401, 0x0102, 0x0202, 0x0502, 0x0302, 0x0402};
    std::vector<uint8_t> pay;
    AppendU32LE(pay, 6);
    for (int32_t t : evTicks) AppendI32LE(pay, t);
    for (uint16_t e : evCodes) AppendU16LE(pay, e);
    while (((8 + pay.size()) % 4) != 0) pay.push_back(0);

    EventChunkResult res;
    res.param = 1;
    res.payload = std::move(pay);
    res.endTick = endTick;
    return res;
}

}  // anonymous namespace

bool SaveSsq(const Simfile* sim, bool backup) {
    fs::path path = utf8ToPath(sim->dir);
    path.append(stringToUtf8(sim->file));
    path.replace_extension(".ssq");

    if (backup && fs::exists(path)) {
        fs::path oldPath = path;
        oldPath.replace_extension(".ssq.old");
        std::error_code error;
        fs::rename(path, oldPath, error);
        if (error) {
            HudError("Could not backup \"%s\".",
                     pathToUtf8(path.filename()).c_str());
        }
    }

    // First build all supported step chunks and determine lastNoteTick.
    std::vector<std::pair<uint16_t, std::vector<uint8_t>>> stepChunks;
    std::set<uint16_t> writtenParams;
    int quadSplits = 0;
    int skippedShockInFreeze = 0;
    int32_t lastNoteTick = 0;

    for (const Chart* chart : sim->charts) {
        uint16_t param = 0;
        int numCols = 0;
        if (!GetChartParam(chart, param, numCols)) {
            HudWarning(
                "Chart \"%s %s\" is not supported in SSQ format, skipping.",
                chart->style ? chart->style->id.c_str() : "unknown",
                GetDifficultyName(chart->difficulty));
            continue;
        }
        if (writtenParams.count(param) != 0) {
            HudWarning("Duplicate SSQ difficulty 0x%X, skipping.", param);
            continue;
        }
        writtenParams.insert(param);
        stepChunks.emplace_back(
            param, BuildStepChunk(chart, numCols, quadSplits,
                                  skippedShockInFreeze, lastNoteTick));
    }

    if (quadSplits > 0) {
        HudNote(
            "SSQ: auto-split %d normal quad(s) (+4 ticks) to prevent Shock "
            "Arrow collision.",
            quadSplits);
    }
    if (skippedShockInFreeze > 0) {
        HudWarning(
            "SSQ: skipped %d Shock Arrow(s) overlapping active freeze arrow(s) "
            "(DDR does not allow Shock Arrows during freezes).",
            skippedShockInFreeze);
    }

    // Build Chunk 2 (Events) first so Chunk 1's final anchor matches 0x0402.
    TempoTimeline timeline(sim);
    EventChunkResult eventChunk = BuildEventChunk(sim, timeline, lastNoteTick);

    std::vector<int32_t> c1Ticks;
    std::vector<int32_t> c1Frames;
    timeline.buildTempoPoints(eventChunk.endTick, c1Ticks, c1Frames);

    std::vector<uint8_t> tempoPay;
    AppendU32LE(tempoPay, static_cast<uint32_t>(c1Ticks.size()));
    for (int32_t t : c1Ticks) AppendI32LE(tempoPay, t);
    for (int32_t f : c1Frames) AppendI32LE(tempoPay, f);

    // Serialize canonical SSQ: Chunk 1 -> Chunk 2 -> Chunk 3s -> extras -> 0.
    std::vector<uint8_t> out;
    AppendChunk(out, 1, timeline.fps, tempoPay);
    AppendChunk(out, 2, eventChunk.param, eventChunk.payload);
    for (const auto& sc : stepChunks) {
        AppendChunk(out, 3, sc.first, sc.second);
    }
    for (const SsqRawChunk& raw : sim->ssqExtraChunks) {
        if (raw.type == 2) continue;
        AppendChunk(out, raw.type, raw.param, raw.payload);
    }
    AppendU32LE(out, 0);

    std::ofstream file(path,
                       std::ios::out | std::ios::binary | std::ios::trunc);
    if (!file.is_open()) return false;
    file.write(reinterpret_cast<const char*>(out.data()),
               static_cast<std::streamsize>(out.size()));
    file.flush();
    if (!file.good()) return false;

    HudInfo("Saved: %s", pathToUtf8(path.filename()).c_str());
    return true;
}

}  // namespace Ssq
}  // namespace Vortex
