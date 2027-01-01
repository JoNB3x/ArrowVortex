#include <Core/Core.h>
#include <Core/StringUtils.h>
#include <Core/Utils.h>

#include <Editor/Common.h>

#include <Managers/StyleMan.h>

#include <Simfile/Chart.h>
#include <Simfile/Notes.h>
#include <Simfile/Parsing.h>
#include <Simfile/SegmentGroup.h>
#include <Simfile/Simfile.h>
#include <Simfile/Tempo.h>

#include <System/Debug.h>
#include <System/File.h>

#include <algorithm>
#include <cctype>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>

namespace Vortex {
namespace Ssq {
namespace {

constexpr double TICKS_PER_BEAT = 1024.0;
constexpr double ROWS_PER_TICK =
    static_cast<double>(ROWS_PER_BEAT) / TICKS_PER_BEAT;

inline uint16_t ReadU16LE(const uint8_t* p) {
    return static_cast<uint16_t>(p[0] | (p[1] << 8));
}

inline uint32_t ReadU32LE(const uint8_t* p) {
    return static_cast<uint32_t>(p[0]) | (static_cast<uint32_t>(p[1]) << 8) |
           (static_cast<uint32_t>(p[2]) << 16) |
           (static_cast<uint32_t>(p[3]) << 24);
}

inline int32_t ReadI32LE(const uint8_t* p) {
    uint32_t v = ReadU32LE(p);
    int32_t out = 0;
    std::memcpy(&out, &v, sizeof(out));
    return out;
}

inline int TickToRow(int32_t tick) {
    return std::max(0, static_cast<int>(std::llround(static_cast<double>(tick) *
                                                     ROWS_PER_TICK)));
}

inline uint32_t RowToQuant(int row) {
    int r = row % ROWS_PER_MEASURE;
    if (r < 0) r += ROWS_PER_MEASURE;
    int g = std::gcd(r, ROWS_PER_MEASURE);
    int q = ROWS_PER_MEASURE / g;
    if (q < 4) q = 4;
    return static_cast<uint32_t>(std::min(q, ROWS_PER_MEASURE));
}

inline bool MapChartParam(uint16_t param, const char*& outStyleId,
                          int& outNumCols, Difficulty& outDiff) {
    switch (param) {
        case 0x0414:
            outStyleId = "dance-single";
            outNumCols = 4;
            outDiff = DIFF_BEGINNER;
            return true;
        case 0x0114:
            outStyleId = "dance-single";
            outNumCols = 4;
            outDiff = DIFF_EASY;
            return true;
        case 0x0214:
            outStyleId = "dance-single";
            outNumCols = 4;
            outDiff = DIFF_MEDIUM;
            return true;
        case 0x0314:
            outStyleId = "dance-single";
            outNumCols = 4;
            outDiff = DIFF_HARD;
            return true;
        case 0x0614:
            outStyleId = "dance-single";
            outNumCols = 4;
            outDiff = DIFF_CHALLENGE;
            return true;
        case 0x0418:
            outStyleId = "dance-double";
            outNumCols = 8;
            outDiff = DIFF_BEGINNER;
            return true;
        case 0x0118:
            outStyleId = "dance-double";
            outNumCols = 8;
            outDiff = DIFF_EASY;
            return true;
        case 0x0218:
            outStyleId = "dance-double";
            outNumCols = 8;
            outDiff = DIFF_MEDIUM;
            return true;
        case 0x0318:
            outStyleId = "dance-double";
            outNumCols = 8;
            outDiff = DIFF_HARD;
            return true;
        case 0x0618:
            outStyleId = "dance-double";
            outNumCols = 8;
            outDiff = DIFF_CHALLENGE;
            return true;
        default:
            return false;
    }
}

static double MaxFrameErrorFromSec(const std::vector<int32_t>& ticks,
                                   const std::vector<int32_t>& frames,
                                   size_t start, size_t end, double bpm,
                                   double baseSec, double fps) {
    if (bpm <= 0.0) return 1e9;
    const double secPerTick = 60.0 / (bpm * TICKS_PER_BEAT);
    const double baseTick = static_cast<double>(ticks[start]);
    double maxErr = 0.0;
    for (size_t k = start + 1; k <= end; ++k) {
        double predSec =
            baseSec + (static_cast<double>(ticks[k]) - baseTick) * secPerTick;
        double err =
            std::abs(predSec - static_cast<double>(frames[k]) / fps) * fps;
        if (err > maxErr) maxErr = err;
    }
    return maxErr;
}

static double ChooseCleanBpm(const std::vector<int32_t>& ticks,
                             const std::vector<int32_t>& frames, size_t start,
                             size_t end, double rawBpm, double baseSec,
                             double fps) {
    const double snapTol = (fps >= 500.0) ? 0.6 : 0.55;
    const double scales[] = {1.0, 2.0, 10.0, 100.0, 1000.0};
    for (double scale : scales) {
        double cand = std::round(rawBpm * scale) / scale;
        if (cand > 0.0 && MaxFrameErrorFromSec(ticks, frames, start, end, cand,
                                               baseSec, fps) <= snapTol) {
            return cand;
        }
    }
    return rawBpm;
}

static void ParseTempoChunk(Simfile* sim, const uint8_t* pay, size_t payLen,
                            uint16_t param) {
    const uint16_t fpsU16 = (param > 0) ? param : 150;
    sim->ssqFps = fpsU16;
    const double fps = static_cast<double>(fpsU16);

    if (payLen < 4) return;
    const uint32_t count = ReadU32LE(pay);
    if (count == 0 || 4 + static_cast<size_t>(count) * 8 > payLen) return;

    std::vector<int32_t> ticks(count);
    std::vector<int32_t> frames(count);
    for (uint32_t i = 0; i < count; ++i) {
        ticks[i] = ReadI32LE(pay + 4 + i * 4);
        frames[i] = ReadI32LE(pay + 4 + count * 4 + i * 4);
    }

    // Track exact cumulative reconstructed time so rounding residuals never
    // drift.
    double curSec = static_cast<double>(frames[0]) / fps;
    const bool deferOffset = (ticks[0] > 0);
    bool offsetSet = false;
    if (!deferOffset) {
        sim->tempo->offset = -curSec;
        offsetSet = true;
    }

    const double keepTol = (fps >= 500.0) ? 1.0 : 0.75;
    bool hasBpm = false;
    double lastBpm = 0.0;
    int lastStopRow = -1;
    double accStopSec = 0.0;

    auto flushStop = [&]() {
        if (lastStopRow >= 0 && accStopSec > 0.0) {
            sim->tempo->segments->append(Stop(lastStopRow, accStopSec));
        }
        lastStopRow = -1;
        accStopSec = 0.0;
    };

    size_t i = 0;
    while (i + 1 < count) {
        int64_t dt = static_cast<int64_t>(ticks[i + 1]) - ticks[i];
        int64_t df = static_cast<int64_t>(frames[i + 1]) - frames[i];

        if (dt == 0) {
            if (df > 0) {
                int stopRow = TickToRow(ticks[i]);
                double targetAfter = static_cast<double>(frames[i + 1]) / fps;
                double dur = targetAfter - curSec;
                if (dur <= 0.0) {
                    dur = static_cast<double>(df) / fps;
                }
                if (lastStopRow == stopRow) {
                    accStopSec += dur;
                } else {
                    flushStop();
                    lastStopRow = stopRow;
                    accStopSec = dur;
                }
                curSec += dur;
            }
            ++i;
            continue;
        }

        flushStop();
        if (dt < 0 || df <= 0) {
            ++i;
            continue;
        }

        // First, check if keeping lastBpm fits the next segment(s) within
        // tolerance.
        if (hasBpm) {
            size_t kEnd = i;
            while (kEnd + 1 < count) {
                int64_t nextDt =
                    static_cast<int64_t>(ticks[kEnd + 1]) - ticks[kEnd];
                int64_t nextDf =
                    static_cast<int64_t>(frames[kEnd + 1]) - frames[kEnd];
                if (nextDt <= 0 || nextDf <= 0) break;
                if (MaxFrameErrorFromSec(ticks, frames, i, kEnd + 1, lastBpm,
                                         curSec, fps) <= keepTol) {
                    ++kEnd;
                } else {
                    break;
                }
            }
            if (kEnd > i) {
                curSec += static_cast<double>(ticks[kEnd] - ticks[i]) *
                          (60.0 / (lastBpm * TICKS_PER_BEAT));
                i = kEnd;
                continue;
            }
        }

        // Start a new BPM run anchored at curSec.
        size_t runStart = i;
        size_t runEnd = i + 1;
        double segDur = static_cast<double>(frames[runEnd]) / fps - curSec;
        if (segDur <= 1e-6) {
            segDur =
                static_cast<double>(frames[runEnd] - frames[runStart]) / fps;
        }
        double runBpm = (static_cast<double>(ticks[runEnd] - ticks[runStart]) /
                         TICKS_PER_BEAT) *
                        60.0 / segDur;

        while (runEnd + 1 < count) {
            int64_t nextDt =
                static_cast<int64_t>(ticks[runEnd + 1]) - ticks[runEnd];
            int64_t nextDf =
                static_cast<int64_t>(frames[runEnd + 1]) - frames[runEnd];
            if (nextDt <= 0 || nextDf <= 0) break;

            size_t candEnd = runEnd + 1;
            double totDur = static_cast<double>(frames[candEnd]) / fps - curSec;
            if (totDur <= 1e-6) break;
            double candBpm =
                (static_cast<double>(ticks[candEnd] - ticks[runStart]) /
                 TICKS_PER_BEAT) *
                60.0 / totDur;
            if (MaxFrameErrorFromSec(ticks, frames, runStart, candEnd, candBpm,
                                     curSec, fps) <= keepTol) {
                runEnd = candEnd;
                runBpm = candBpm;
            } else {
                break;
            }
        }

        double chosenBpm = ChooseCleanBpm(ticks, frames, runStart, runEnd,
                                          runBpm, curSec, fps);

        // Peek across a trailing #STOP to see if a clean BPM fits both sides.
        if (runEnd + 2 < count && ticks[runEnd + 1] == ticks[runEnd] &&
            ticks[runEnd + 2] > ticks[runEnd + 1]) {
            int64_t stopDf =
                static_cast<int64_t>(frames[runEnd + 1]) - frames[runEnd];
            int64_t postDt =
                static_cast<int64_t>(ticks[runEnd + 2]) - ticks[runEnd + 1];
            int64_t postDf =
                static_cast<int64_t>(frames[runEnd + 2]) - frames[runEnd + 1];
            if (stopDf > 0 && postDt > 0 && postDf > 0) {
                double totBeats =
                    static_cast<double>((ticks[runEnd] - ticks[runStart]) +
                                        postDt) /
                    TICKS_PER_BEAT;
                double totSecNoStop =
                    (static_cast<double>(frames[runEnd + 2]) / fps - curSec) -
                    (static_cast<double>(stopDf) / fps);
                if (totSecNoStop > 1e-6) {
                    double jointRaw = totBeats * 60.0 / totSecNoStop;
                    const double jointScales[] = {1.0, 2.0, 10.0, 100.0};
                    for (double scale : jointScales) {
                        double cand = std::round(jointRaw * scale) / scale;
                        if (cand <= 0.0) continue;
                        double e1 = MaxFrameErrorFromSec(
                            ticks, frames, runStart, runEnd, cand, curSec, fps);
                        double afterStopSec =
                            static_cast<double>(frames[runEnd + 1]) / fps;
                        double predPost =
                            afterStopSec +
                            (static_cast<double>(postDt) / TICKS_PER_BEAT) *
                                (60.0 / cand);
                        double e2 =
                            std::abs(predPost -
                                     static_cast<double>(frames[runEnd + 2]) /
                                         fps) *
                            fps;
                        if (e1 <= keepTol && e2 <= keepTol) {
                            chosenBpm = cand;
                            break;
                        }
                    }
                }
            }
        }

        int row = TickToRow(ticks[runStart]);
        if (!hasBpm) {
            if (!offsetSet) {
                double secAtTick0 =
                    curSec - (static_cast<double>(ticks[0]) / TICKS_PER_BEAT) *
                                 (60.0 / chosenBpm);
                sim->tempo->offset = -secAtTick0;
                offsetSet = true;
            }
            if (row > 0) {
                sim->tempo->segments->append(BpmChange(0, chosenBpm));
            }
            sim->tempo->segments->append(BpmChange(row, chosenBpm));
            hasBpm = true;
            lastBpm = chosenBpm;
        } else if (std::abs(chosenBpm - lastBpm) > 0.001) {
            sim->tempo->segments->append(BpmChange(row, chosenBpm));
            lastBpm = chosenBpm;
        }

        curSec += static_cast<double>(ticks[runEnd] - ticks[runStart]) *
                  (60.0 / (chosenBpm * TICKS_PER_BEAT));
        i = runEnd;
    }

    flushStop();

    if (!offsetSet) {
        double secAtTick0 =
            curSec - (static_cast<double>(ticks[0]) / TICKS_PER_BEAT) *
                         (60.0 / static_cast<double>(SIM_DEFAULT_BPM));
        sim->tempo->offset = -secAtTick0;
    }
    if (!hasBpm) {
        sim->tempo->segments->append(
            BpmChange(0, static_cast<double>(SIM_DEFAULT_BPM)));
    }
}

static bool HasNoteAt(const std::vector<Note>& notes, int row, uint32_t col) {
    for (auto it = notes.rbegin(); it != notes.rend(); ++it) {
        if (it->row < row) break;
        if (it->row == row && it->col == col) return true;
    }
    return false;
}

static bool ParseStepChunk(Simfile* sim, uint16_t param, const uint8_t* pay,
                           size_t payLen) {
    const char* styleId = nullptr;
    int numCols = 0;
    Difficulty diff = DIFF_CHALLENGE;
    if (!MapChartParam(param, styleId, numCols, diff)) {
        return false;
    }

    if (payLen < 4) return false;
    const uint32_t count = ReadU32LE(pay);
    if (4 + static_cast<size_t>(count) * 5 > payLen) return false;

    std::vector<int32_t> ticks(count);
    for (uint32_t i = 0; i < count; ++i) {
        ticks[i] = ReadI32LE(pay + 4 + i * 4);
    }
    const uint8_t* noteBytes = pay + 4 + static_cast<size_t>(count) * 4;

    size_t numZeros = 0;
    for (uint32_t i = 0; i < count; ++i) {
        if (noteBytes[i] == 0) ++numZeros;
    }

    size_t extraOff = 4 + static_cast<size_t>(count) * 5;
    if (numZeros > 0 && (extraOff & 1U) != 0) ++extraOff;
    if (numZeros > 0 && extraOff + numZeros * 2 > payLen) {
        HudWarning("SSQ chart 0x%X has truncated freeze tail data.", param);
        return true;
    }

    std::vector<Note> parsed;
    parsed.reserve(count * 2);
    int openCol[8] = {-1, -1, -1, -1, -1, -1, -1, -1};
    size_t extraCursor = extraOff;

    auto emitNote = [&](int row, int col, uint32_t type) {
        if (HasNoteAt(parsed, row, static_cast<uint32_t>(col))) return;
        Note n{};
        n.row = row;
        n.endrow = row;
        n.col = static_cast<uint32_t>(col);
        n.player = 0;
        n.type = type;
        n.quant = RowToQuant(row);
        parsed.push_back(n);
        if (type == NOTE_STEP_OR_HOLD && col >= 0 && col < 8) {
            openCol[col] = static_cast<int>(parsed.size() - 1);
        }
    };

    for (uint32_t i = 0; i < count; ++i) {
        int row = TickToRow(ticks[i]);
        uint8_t mask = noteBytes[i];

        if (mask == 0) {
            uint8_t tailMask = pay[extraCursor];
            uint8_t subType = pay[extraCursor + 1];
            extraCursor += 2;
            if (subType == 0x01) {
                for (int c = 0; c < numCols; ++c) {
                    if ((tailMask & (1U << c)) != 0 && openCol[c] >= 0) {
                        Note& head = parsed[static_cast<size_t>(openCol[c])];
                        head.endrow = std::max(head.row + 1, row);
                        uint32_t tailQuant = RowToQuant(head.endrow);
                        head.quant = std::min<uint32_t>(
                            192U, std::lcm(head.quant, tailQuant));
                        openCol[c] = -1;
                    }
                }
            }
            continue;
        }

        if (numCols == 4) {
            if (mask == 0x0F || mask == 0xFF) {
                for (int c = 0; c < 4; ++c) emitNote(row, c, NOTE_MINE);
            } else {
                for (int c = 0; c < 4; ++c) {
                    if ((mask & (1U << c)) != 0) {
                        emitNote(row, c, NOTE_STEP_OR_HOLD);
                    }
                }
            }
        } else {
            const bool p1Shock = (mask & 0x0F) == 0x0F;
            const bool p2Shock = (mask & 0xF0) == 0xF0;
            for (int c = 0; c < 4; ++c) {
                if (p1Shock) {
                    emitNote(row, c, NOTE_MINE);
                } else if ((mask & (1U << c)) != 0) {
                    emitNote(row, c, NOTE_STEP_OR_HOLD);
                }
            }
            for (int c = 4; c < 8; ++c) {
                if (p2Shock) {
                    emitNote(row, c, NOTE_MINE);
                } else if ((mask & (1U << c)) != 0) {
                    emitNote(row, c, NOTE_STEP_OR_HOLD);
                }
            }
        }
    }

    std::sort(parsed.begin(), parsed.end(), LessThanRowCol<Note, Note>);

    // Clamp rare overlapping holds and drop duplicate (row, col) entries
    // caused by tick-to-row rounding so NoteList::sanitize keeps all notes.
    int lastIdxByCol[8] = {-1, -1, -1, -1, -1, -1, -1, -1};
    std::vector<Note> cleaned;
    cleaned.reserve(parsed.size());
    for (Note n : parsed) {
        if (n.col >= static_cast<uint32_t>(numCols)) continue;
        int prevIdx = lastIdxByCol[n.col];
        if (prevIdx >= 0) {
            Note& prev = cleaned[static_cast<size_t>(prevIdx)];
            if (prev.row == n.row) continue;
            if (prev.endrow >= n.row) {
                prev.endrow = std::max(prev.row, n.row - 1);
            }
        }
        lastIdxByCol[n.col] = static_cast<int>(cleaned.size());
        cleaned.push_back(n);
    }

    Chart* chart = new Chart;
    chart->difficulty = diff;
    chart->meter = 1;
    chart->style = gStyle->findStyle(styleId);
    if (!chart->style) {
        chart->style =
            gStyle->findStyle(chart->description(), numCols, 1, styleId);
    }
    for (const Note& n : cleaned) {
        chart->notes.append(n);
    }

    sim->charts.emplace_back(chart);
    return true;
}

static std::string FindMatchingAudio(const fs::path& ssqPath) {
    const fs::path dir = ssqPath.parent_path();
    const std::string stem = pathToUtf8(ssqPath.stem());

    const std::string candidates[] = {
        stem + ".xwb",
        stem + ".wav",
        stem + ".ogg",
        stem + ".mp3",
        "../../sound/win/dance/" + stem + ".xwb",
        "../sound/win/dance/" + stem + ".xwb",
    };

    for (const std::string& rel : candidates) {
        std::error_code ec;
        fs::path full = dir / utf8ToPath(rel);
        if (fs::is_regular_file(full, ec) && !ec) {
            return rel;
        }
    }

    return std::string();
}

struct MusicDbEntry {
    std::string title;
    std::string artist;
    int diffLv[10] = {};
};

static std::string ToLowerAscii(const std::string& s) {
    std::string out = s;
    for (char& ch : out) {
        ch = static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
    }
    return out;
}

static bool DecompressKonamiLz77(const uint8_t* src, size_t srcLen,
                                 size_t expectedLen, std::string& out) {
    out.clear();
    out.reserve(expectedLen);
    size_t i = 0;
    while (i < srcLen && out.size() < expectedLen) {
        uint8_t flags = src[i++];
        for (int bit = 0; bit < 8; ++bit) {
            if (i >= srcLen || out.size() >= expectedLen) break;
            if ((flags & (1U << bit)) != 0) {
                out.push_back(static_cast<char>(src[i++]));
            } else {
                if (i + 1 >= srcLen) return out.size() == expectedLen;
                uint16_t val =
                    static_cast<uint16_t>((src[i] << 8) | src[i + 1]);
                i += 2;
                if (val == 0) return true;
                size_t dist = static_cast<size_t>(val >> 4);
                size_t len = static_cast<size_t>(val & 0x0F) + 3;
                for (size_t k = 0; k < len && out.size() < expectedLen; ++k) {
                    if (dist == 0 || dist > out.size()) {
                        out.push_back('\0');
                    } else {
                        out.push_back(out[out.size() - dist]);
                    }
                }
            }
        }
    }
    return !out.empty();
}

static bool ExtractMusicDbXmlFromArc(const fs::path& arcPath,
                                     std::string& outXml) {
    std::ifstream file(arcPath,
                       std::ios::in | std::ios::binary | std::ios::ate);
    if (!file.is_open()) return false;
    const std::streamsize fileSize = file.tellg();
    if (fileSize < 16) return false;
    file.seekg(0, std::ios::beg);

    std::vector<uint8_t> data(static_cast<size_t>(fileSize));
    if (!file.read(reinterpret_cast<char*>(data.data()), fileSize)) {
        return false;
    }

    uint32_t magic = ReadU32LE(data.data());
    uint32_t ver = ReadU32LE(data.data() + 4);
    uint32_t count = ReadU32LE(data.data() + 8);
    uint32_t comp = ReadU32LE(data.data() + 12);
    if (magic != 0x19751120U || ver != 1U) return false;
    if (16ULL + static_cast<uint64_t>(count) * 16ULL > data.size()) {
        return false;
    }

    for (uint32_t i = 0; i < count; ++i) {
        const uint8_t* entry = data.data() + 16 + static_cast<size_t>(i) * 16;
        uint32_t noff = ReadU32LE(entry);
        uint32_t doff = ReadU32LE(entry + 4);
        uint32_t dsz = ReadU32LE(entry + 8);
        uint32_t csz = ReadU32LE(entry + 12);
        if (noff >= data.size()) continue;
        size_t nameEnd = noff;
        while (nameEnd < data.size() && data[nameEnd] != 0) ++nameEnd;
        std::string name(reinterpret_cast<const char*>(data.data() + noff),
                         nameEnd - noff);
        const std::string suffix = "musicdb.xml";
        if (name.size() < suffix.size() ||
            ToLowerAscii(name.substr(name.size() - suffix.size())) != suffix) {
            continue;
        }
        if (static_cast<uint64_t>(doff) + static_cast<uint64_t>(csz) >
            data.size()) {
            return false;
        }
        const uint8_t* src = data.data() + doff;
        if (comp == 0 || csz == dsz) {
            outXml.assign(reinterpret_cast<const char*>(src), dsz);
            return true;
        }
        if (comp == 2) {
            return DecompressKonamiLz77(src, csz, dsz, outXml);
        }
        return false;
    }
    return false;
}

static void AppendUtf8Codepoint(std::string& out, uint32_t cp) {
    if (cp <= 0x7F) {
        out.push_back(static_cast<char>(cp));
    } else if (cp <= 0x7FF) {
        out.push_back(static_cast<char>(0xC0 | ((cp >> 6) & 0x1F)));
        out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
    } else if (cp <= 0xFFFF) {
        out.push_back(static_cast<char>(0xE0 | ((cp >> 12) & 0x0F)));
        out.push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3F)));
        out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
    } else if (cp <= 0x10FFFF) {
        out.push_back(static_cast<char>(0xF0 | ((cp >> 18) & 0x07)));
        out.push_back(static_cast<char>(0x80 | ((cp >> 12) & 0x3F)));
        out.push_back(static_cast<char>(0x80 | ((cp >> 6) & 0x3F)));
        out.push_back(static_cast<char>(0x80 | (cp & 0x3F)));
    }
}

static std::string UnescapeXml(const std::string& s) {
    std::string out;
    out.reserve(s.size());
    for (size_t i = 0; i < s.size(); ++i) {
        if (s[i] != '&') {
            out.push_back(s[i]);
            continue;
        }
        size_t semi = s.find(';', i + 1);
        if (semi == std::string::npos || semi - i > 12) {
            out.push_back(s[i]);
            continue;
        }
        std::string ent = s.substr(i + 1, semi - i - 1);
        if (ent == "amp") {
            out.push_back('&');
        } else if (ent == "lt") {
            out.push_back('<');
        } else if (ent == "gt") {
            out.push_back('>');
        } else if (ent == "quot") {
            out.push_back('"');
        } else if (ent == "apos") {
            out.push_back('\'');
        } else if (ent.size() >= 2 && ent[0] == '#') {
            uint32_t cp = 0;
            bool ok = false;
            if (ent[1] == 'x' || ent[1] == 'X') {
                char* endp = nullptr;
                unsigned long v = std::strtoul(ent.c_str() + 2, &endp, 16);
                if (endp && *endp == '\0') {
                    cp = static_cast<uint32_t>(v);
                    ok = true;
                }
            } else {
                char* endp = nullptr;
                unsigned long v = std::strtoul(ent.c_str() + 1, &endp, 10);
                if (endp && *endp == '\0') {
                    cp = static_cast<uint32_t>(v);
                    ok = true;
                }
            }
            if (ok && cp > 0) {
                AppendUtf8Codepoint(out, cp);
            } else {
                out.append(s, i, semi - i + 1);
            }
        } else {
            out.append(s, i, semi - i + 1);
        }
        i = semi;
    }
    return out;
}

static std::string ExtractXmlTag(const std::string& block, const char* tag) {
    std::string openPrefix = std::string("<") + tag;
    std::string closeTag = std::string("</") + tag + ">";
    size_t pos = 0;
    while ((pos = block.find(openPrefix, pos)) != std::string::npos) {
        size_t after = pos + openPrefix.size();
        if (after < block.size() &&
            (block[after] == '>' ||
             std::isspace(static_cast<unsigned char>(block[after])))) {
            size_t gt = block.find('>', after);
            if (gt == std::string::npos) return std::string();
            if (gt > after && block[gt - 1] == '/') return std::string();
            size_t end = block.find(closeTag, gt + 1);
            if (end == std::string::npos) return std::string();
            return block.substr(gt + 1, end - (gt + 1));
        }
        pos = after;
    }
    return std::string();
}

static void ParseMusicDbXml(
    const std::string& xml,
    std::unordered_map<std::string, MusicDbEntry>& outMap) {
    outMap.clear();
    const std::string openMusic = "<music>";
    const std::string closeMusic = "</music>";
    size_t pos = 0;
    while ((pos = xml.find(openMusic, pos)) != std::string::npos) {
        size_t bodyStart = pos + openMusic.size();
        size_t bodyEnd = xml.find(closeMusic, bodyStart);
        if (bodyEnd == std::string::npos) break;
        std::string block = xml.substr(bodyStart, bodyEnd - bodyStart);
        pos = bodyEnd + closeMusic.size();

        std::string basename = ExtractXmlTag(block, "basename");
        if (basename.empty()) continue;

        MusicDbEntry entry;
        entry.title = UnescapeXml(ExtractXmlTag(block, "title"));
        entry.artist = UnescapeXml(ExtractXmlTag(block, "artist"));

        std::string diffStr = ExtractXmlTag(block, "diffLv");
        if (!diffStr.empty()) {
            std::istringstream iss(diffStr);
            for (int k = 0; k < 10 && (iss >> entry.diffLv[k]); ++k) {
            }
        }
        outMap[ToLowerAscii(basename)] = std::move(entry);
    }
}

static bool LookupMusicDb(const fs::path& ssqPath, const std::string& stem,
                          MusicDbEntry& outEntry) {
    struct MusicDbCache {
        fs::path path;
        fs::file_time_type mtime{};
        bool loaded = false;
        std::unordered_map<std::string, MusicDbEntry> entries;
    };
    static MusicDbCache cache;

    const fs::path dir = ssqPath.parent_path();
    const char* candidates[] = {
        "../../arc/startup.arc",
        "../arc/startup.arc",
        "../../gamedata/musicdb.xml",
        "../gamedata/musicdb.xml",
    };

    fs::path foundPath;
    fs::file_time_type foundMtime{};
    for (const char* rel : candidates) {
        std::error_code ec;
        fs::path full = fs::weakly_canonical(dir / utf8ToPath(rel), ec);
        if (ec) full = dir / utf8ToPath(rel);
        ec.clear();
        if (fs::is_regular_file(full, ec) && !ec) {
            foundPath = full;
            foundMtime = fs::last_write_time(full, ec);
            if (ec) foundMtime = {};
            break;
        }
    }
    if (foundPath.empty()) return false;

    if (!cache.loaded || cache.path != foundPath || cache.mtime != foundMtime) {
        std::string xml;
        bool ok = false;
        if (ToLowerAscii(pathToUtf8(foundPath.extension())) == ".arc") {
            ok = ExtractMusicDbXmlFromArc(foundPath, xml);
        } else {
            std::ifstream f(foundPath, std::ios::in | std::ios::binary);
            if (f.is_open()) {
                std::ostringstream oss;
                oss << f.rdbuf();
                xml = oss.str();
                ok = !xml.empty();
            }
        }
        cache.path = foundPath;
        cache.mtime = foundMtime;
        cache.entries.clear();
        cache.loaded = true;
        if (ok) {
            ParseMusicDbXml(xml, cache.entries);
        }
    }

    auto it = cache.entries.find(ToLowerAscii(stem));
    if (it == cache.entries.end()) return false;
    outEntry = it->second;
    return true;
}

static int ChartDiffLvIndex(const Chart* chart) {
    if (!chart || !chart->style) return -1;
    int idx = -1;
    switch (chart->difficulty) {
        case DIFF_BEGINNER:
            idx = 0;
            break;
        case DIFF_EASY:
            idx = 1;
            break;
        case DIFF_MEDIUM:
            idx = 2;
            break;
        case DIFF_HARD:
            idx = 3;
            break;
        case DIFF_CHALLENGE:
            idx = 4;
            break;
        default:
            return -1;
    }
    if (chart->style->numCols == 8) {
        idx += 5;
    } else if (chart->style->numCols != 4) {
        return -1;
    }
    return idx;
}

}  // anonymous namespace

bool LoadSsq(fs::path path, Simfile* sim) {
    std::ifstream file(path, std::ios::in | std::ios::binary | std::ios::ate);
    if (!file.is_open()) return false;

    const std::streamsize fileSize = file.tellg();
    if (fileSize < 8) return false;
    file.seekg(0, std::ios::beg);

    std::vector<uint8_t> data(static_cast<size_t>(fileSize));
    if (!file.read(reinterpret_cast<char*>(data.data()), fileSize)) {
        return false;
    }

    bool sawTempo = false;
    size_t off = 0;
    while (off + 4 <= data.size()) {
        uint32_t sz = ReadU32LE(data.data() + off);
        if (sz == 0) break;
        if (sz < 8 || off + sz > data.size()) {
            Debug::blockBegin(Debug::ERROR, "could not load ssq");
            Debug::log("file: %s\n", pathToUtf8(path).c_str());
            Debug::log("reason: truncated chunk at offset %zu (size %u)\n", off,
                       sz);
            Debug::blockEnd();
            return false;
        }

        uint16_t ctype = ReadU16LE(data.data() + off + 4);
        uint16_t param = ReadU16LE(data.data() + off + 6);
        const uint8_t* pay = data.data() + off + 8;
        const size_t payLen = static_cast<size_t>(sz) - 8;

        if (ctype == 1) {
            ParseTempoChunk(sim, pay, payLen, param);
            sawTempo = true;
        } else if (ctype == 3) {
            if (!ParseStepChunk(sim, param, pay, payLen)) {
                SsqRawChunk raw;
                raw.type = ctype;
                raw.param = param;
                raw.payload.assign(pay, pay + payLen);
                sim->ssqExtraChunks.push_back(std::move(raw));
            }
        } else {
            SsqRawChunk raw;
            raw.type = ctype;
            raw.param = param;
            raw.payload.assign(pay, pay + payLen);
            sim->ssqExtraChunks.push_back(std::move(raw));
        }

        off += sz;
    }

    if (!sawTempo) {
        sim->tempo->segments->append(
            BpmChange(0, static_cast<double>(SIM_DEFAULT_BPM)));
    }

    sim->format = SIM_SSQ;
    const std::string stem = pathToUtf8(path.stem());
    sim->title = stem;
    sim->music = FindMatchingAudio(path);

    MusicDbEntry meta;
    if (LookupMusicDb(path, stem, meta)) {
        if (!meta.title.empty()) sim->title = meta.title;
        if (!meta.artist.empty()) sim->artist = meta.artist;
        for (Chart* chart : sim->charts) {
            int idx = ChartDiffLvIndex(chart);
            if (idx >= 0 && idx < 10 && meta.diffLv[idx] > 0) {
                chart->meter = meta.diffLv[idx];
            }
        }
    }

    return true;
}

}  // namespace Ssq
}  // namespace Vortex
