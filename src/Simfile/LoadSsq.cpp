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
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <numeric>
#include <string>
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

static double MaxFrameError(const std::vector<int32_t>& ticks,
                            const std::vector<int32_t>& frames, size_t start,
                            size_t end, double bpm, double fps) {
    if (bpm <= 0.0) return 1e9;
    const double secPerTick = 60.0 / (bpm * TICKS_PER_BEAT);
    const double baseFrame = static_cast<double>(frames[start]);
    const double baseTick = static_cast<double>(ticks[start]);
    double maxErr = 0.0;
    for (size_t k = start + 1; k <= end; ++k) {
        double pred = baseFrame + (static_cast<double>(ticks[k]) - baseTick) *
                                      secPerTick * fps;
        double err = std::abs(pred - static_cast<double>(frames[k]));
        if (err > maxErr) maxErr = err;
    }
    return maxErr;
}

static double ChooseCleanBpm(const std::vector<int32_t>& ticks,
                             const std::vector<int32_t>& frames, size_t start,
                             size_t end, double rawBpm, double fps) {
    const double snapTol = (fps >= 500.0) ? 1.0 : 0.6;
    const double scales[] = {1.0, 2.0, 10.0, 100.0, 1000.0};
    for (double scale : scales) {
        double cand = std::round(rawBpm * scale) / scale;
        if (cand > 0.0 &&
            MaxFrameError(ticks, frames, start, end, cand, fps) <= snapTol) {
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

    // Compute initial offset so beat 0 maps accurately to frames[0] / fps.
    if (ticks[0] == 0) {
        sim->tempo->offset = -static_cast<double>(frames[0]) / fps;
    } else {
        double firstBpm = static_cast<double>(SIM_DEFAULT_BPM);
        for (uint32_t i = 0; i + 1 < count; ++i) {
            int64_t dt = static_cast<int64_t>(ticks[i + 1]) - ticks[i];
            int64_t df = static_cast<int64_t>(frames[i + 1]) - frames[i];
            if (dt > 0 && df > 0) {
                firstBpm = (static_cast<double>(dt) / TICKS_PER_BEAT) * 60.0 /
                           (static_cast<double>(df) / fps);
                break;
            }
        }
        double secAtTick0 = (static_cast<double>(frames[0]) / fps) -
                            (static_cast<double>(ticks[0]) / TICKS_PER_BEAT) *
                                (60.0 / firstBpm);
        sim->tempo->offset = -secAtTick0;
    }

    const double maxErrFrames = (fps >= 500.0) ? 1.5 : 1.0;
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
                double dur = static_cast<double>(df) / fps;
                if (lastStopRow == stopRow) {
                    accStopSec += dur;
                } else {
                    flushStop();
                    lastStopRow = stopRow;
                    accStopSec = dur;
                }
            }
            ++i;
            continue;
        }

        flushStop();
        if (dt < 0 || df <= 0) {
            ++i;
            continue;
        }

        size_t runStart = i;
        size_t runEnd = i + 1;
        double runBpm =
            (static_cast<double>(ticks[runEnd] - ticks[runStart]) /
             TICKS_PER_BEAT) *
            60.0 /
            (static_cast<double>(frames[runEnd] - frames[runStart]) / fps);

        while (runEnd + 1 < count) {
            int64_t nextDt =
                static_cast<int64_t>(ticks[runEnd + 1]) - ticks[runEnd];
            int64_t nextDf =
                static_cast<int64_t>(frames[runEnd + 1]) - frames[runEnd];
            if (nextDt <= 0 || nextDf <= 0) break;

            size_t candEnd = runEnd + 1;
            double totalTicks =
                static_cast<double>(ticks[candEnd] - ticks[runStart]);
            double totalFrames =
                static_cast<double>(frames[candEnd] - frames[runStart]);
            double candBpm =
                (totalTicks / TICKS_PER_BEAT) * 60.0 / (totalFrames / fps);
            if (MaxFrameError(ticks, frames, runStart, candEnd, candBpm, fps) <=
                maxErrFrames) {
                runEnd = candEnd;
                runBpm = candBpm;
            } else {
                break;
            }
        }

        double chosenBpm =
            ChooseCleanBpm(ticks, frames, runStart, runEnd, runBpm, fps);
        int row = TickToRow(ticks[runStart]);
        if (!hasBpm) {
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

        i = runEnd;
    }

    flushStop();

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
    sim->title = pathToUtf8(path.stem());
    sim->music = FindMatchingAudio(path);

    return true;
}

}  // namespace Ssq
}  // namespace Vortex
