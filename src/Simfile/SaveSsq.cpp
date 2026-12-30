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

struct TempoTable {
    uint16_t fps = 150;
    std::vector<int32_t> ticks;
    std::vector<int32_t> frames;

    double tickToFrame(int32_t tk) const {
        if (ticks.empty()) return 0.0;
        for (size_t i = 0; i + 1 < ticks.size(); ++i) {
            int32_t t0 = ticks[i];
            int32_t t1 = ticks[i + 1];
            if (t0 <= tk && tk <= t1 && t1 > t0) {
                return frames[i] + (frames[i + 1] - frames[i]) *
                                       static_cast<double>(tk - t0) /
                                       static_cast<double>(t1 - t0);
            }
        }
        return (tk <= ticks.front()) ? static_cast<double>(frames.front())
                                     : static_cast<double>(frames.back());
    }

    int32_t frameToTick(double fr) const {
        if (ticks.empty()) return 0;
        for (size_t i = 0; i + 1 < ticks.size(); ++i) {
            double f0 = static_cast<double>(frames[i]);
            double f1 = static_cast<double>(frames[i + 1]);
            if (f0 <= fr && fr <= f1 && f1 > f0) {
                return static_cast<int32_t>(
                    std::llround(ticks[i] + (ticks[i + 1] - ticks[i]) *
                                                (fr - f0) / (f1 - f0)));
            }
        }
        return (fr <= static_cast<double>(frames.front())) ? ticks.front()
                                                           : ticks.back();
    }
};

static TempoTable BuildTempoTable(const Simfile* sim, int32_t lastNoteTick) {
    TempoTable tbl;
    tbl.fps = (sim->ssqFps > 0) ? sim->ssqFps : 150;
    const double fps = static_cast<double>(tbl.fps);

    std::vector<std::pair<int, double>> bpms;
    for (auto it = sim->tempo->segments->begin<BpmChange>(),
              end = sim->tempo->segments->end<BpmChange>();
         it != end; ++it) {
        if (it->bpm > 0.0) {
            bpms.emplace_back(std::max(0, it->row), it->bpm);
        }
    }
    std::sort(bpms.begin(), bpms.end(),
              [](const auto& a, const auto& b) { return a.first < b.first; });
    if (bpms.empty() || bpms.front().first > 0) {
        double initBpm = bpms.empty() ? static_cast<double>(SIM_DEFAULT_BPM)
                                      : bpms.front().second;
        bpms.insert(bpms.begin(), {0, initBpm});
    }

    std::map<int, double> stops;
    for (auto it = sim->tempo->segments->begin<Stop>(),
              end = sim->tempo->segments->end<Stop>();
         it != end; ++it) {
        if (it->seconds > 0.0) {
            stops[std::max(0, it->row)] += it->seconds;
        }
    }

    double lastBpm = bpms.back().second;
    int endRow =
        std::max(ROWS_PER_MEASURE,
                 static_cast<int>(std::ceil(static_cast<double>(lastNoteTick) /
                                            TICKS_PER_ROW)) +
                     ROWS_PER_MEASURE);
    // Ensure tempo table covers at least +3.5s past the last note.
    int extraEndRows = static_cast<int>(
        std::ceil(((END_DELAY_SEC + 1.0) * lastBpm / 60.0) * ROWS_PER_BEAT));
    endRow = std::max(
        endRow, static_cast<int>(std::ceil(static_cast<double>(lastNoteTick) /
                                           TICKS_PER_ROW)) +
                    extraEndRows);

    // Also cover any preserved Chunk 2 event ticks.
    for (const SsqRawChunk& raw : sim->ssqExtraChunks) {
        if (raw.type == 2 && raw.payload.size() >= 4) {
            uint32_t cnt = ReadU32LE(raw.payload.data());
            if (4 + static_cast<size_t>(cnt) * 6 <= raw.payload.size()) {
                for (uint32_t i = 0; i < cnt; ++i) {
                    int32_t t = ReadI32LE(raw.payload.data() + 4 + i * 4);
                    int r = static_cast<int>(
                        std::ceil(static_cast<double>(t) / TICKS_PER_ROW));
                    if (r > endRow) endRow = r;
                }
            }
        }
    }

    std::set<int> eventRows;
    eventRows.insert(0);
    eventRows.insert(endRow);
    for (const auto& b : bpms) {
        if (b.first >= 0 && b.first <= endRow) eventRows.insert(b.first);
    }
    for (const auto& s : stops) {
        if (s.first >= 0 && s.first <= endRow) eventRows.insert(s.first);
    }

    auto rowToSecNoStops = [&](int row) -> double {
        double sec = -sim->tempo->offset;
        for (size_t i = 0; i < bpms.size(); ++i) {
            int r0 = bpms[i].first;
            int r1 = (i + 1 < bpms.size()) ? bpms[i + 1].first : row;
            if (row <= r0) break;
            int hi = std::min(row, r1);
            if (i + 1 == bpms.size()) hi = row;
            double beats = static_cast<double>(hi - r0) /
                           static_cast<double>(ROWS_PER_BEAT);
            sec += beats * (60.0 / bpms[i].second);
        }
        return sec;
    };

    double accStop = 0.0;
    for (int r : eventRows) {
        double baseSec = rowToSecNoStops(r) + accStop;
        int32_t tk = RowToTick(r);
        int32_t fr = static_cast<int32_t>(std::llround(baseSec * fps));
        tbl.ticks.push_back(tk);
        tbl.frames.push_back(fr);

        auto sit = stops.find(r);
        if (sit != stops.end() && sit->second > 0.0) {
            accStop += sit->second;
            int32_t frAfter = static_cast<int32_t>(
                std::llround((baseSec + sit->second) * fps));
            if (frAfter > fr) {
                tbl.ticks.push_back(tk);
                tbl.frames.push_back(frAfter);
            }
        }
    }

    return tbl;
}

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

static std::pair<uint16_t, std::vector<uint8_t>> BuildEventChunk(
    const Simfile* sim, const TempoTable& tbl, int32_t lastNoteTick) {
    double lastFrame = tbl.tickToFrame(std::max(0, lastNoteTick));
    int32_t clearedTick =
        tbl.frameToTick(lastFrame + CLEARED_DELAY_SEC * tbl.fps);
    int32_t endTick = tbl.frameToTick(lastFrame + END_DELAY_SEC * tbl.fps);
    if (endTick <= clearedTick) endTick = clearedTick + 1024;

    for (const SsqRawChunk& raw : sim->ssqExtraChunks) {
        if (raw.type == 2 && raw.payload.size() >= 4) {
            uint32_t cnt = ReadU32LE(raw.payload.data());
            if (4 + static_cast<size_t>(cnt) * 6 <= raw.payload.size()) {
                std::vector<int32_t> ticks(cnt);
                std::vector<uint16_t> evs(cnt);
                for (uint32_t i = 0; i < cnt; ++i) {
                    ticks[i] = ReadI32LE(raw.payload.data() + 4 + i * 4);
                    evs[i] =
                        ReadU16LE(raw.payload.data() + 4 + cnt * 4 + i * 2);
                    if (evs[i] == 0x0302 && clearedTick > ticks[i]) {
                        ticks[i] = clearedTick;
                    } else if (evs[i] == 0x0402 && endTick > ticks[i]) {
                        ticks[i] = endTick;
                    }
                }
                std::vector<uint8_t> pay;
                AppendU32LE(pay, cnt);
                for (int32_t t : ticks) AppendI32LE(pay, t);
                for (uint16_t e : evs) AppendU16LE(pay, e);
                while (((8 + pay.size()) % 4) != 0) pay.push_back(0);
                return {raw.param, pay};
            }
        }
    }

    const int32_t evTicks[] = {0, 0, 4096, 4096, clearedTick, endTick};
    const uint16_t evCodes[] = {0x0401, 0x0102, 0x0202, 0x0502, 0x0302, 0x0402};
    std::vector<uint8_t> pay;
    AppendU32LE(pay, 6);
    for (int32_t t : evTicks) AppendI32LE(pay, t);
    for (uint16_t e : evCodes) AppendU16LE(pay, e);
    while (((8 + pay.size()) % 4) != 0) pay.push_back(0);
    return {1, pay};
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

    // Build Chunk 1 (Tempo) and Chunk 2 (Events).
    TempoTable tbl = BuildTempoTable(sim, lastNoteTick);
    std::vector<uint8_t> tempoPay;
    AppendU32LE(tempoPay, static_cast<uint32_t>(tbl.ticks.size()));
    for (int32_t t : tbl.ticks) AppendI32LE(tempoPay, t);
    for (int32_t f : tbl.frames) AppendI32LE(tempoPay, f);

    auto eventChunk = BuildEventChunk(sim, tbl, lastNoteTick);

    // Serialize canonical SSQ: Chunk 1 -> Chunk 2 -> Chunk 3s -> extras -> 0.
    std::vector<uint8_t> out;
    AppendChunk(out, 1, tbl.fps, tempoPay);
    AppendChunk(out, 2, eventChunk.first, eventChunk.second);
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
