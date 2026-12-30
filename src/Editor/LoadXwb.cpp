#include <Editor/Sound.h>

extern "C" {
#include <libavcodec/avcodec.h>
#include <libavutil/channel_layout.h>
#include <libavutil/frame.h>
#include <libavutil/mem.h>
#include <libavutil/samplefmt.h>
}

#include <Core/Utils.h>

#include <System/Debug.h>

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <string>
#include <vector>

namespace Vortex {
namespace {

constexpr uint32_t XWB_FLAG_COMPACT = 0x00020000;
constexpr uint32_t XWB_TAG_PCM = 0;
constexpr uint32_t XWB_TAG_ADPCM = 2;
constexpr uint32_t ADPCM_BLOCKALIGN_OFFSET = 22;

inline uint32_t ReadU32LE(const uint8_t* p) {
    return static_cast<uint32_t>(p[0]) | (static_cast<uint32_t>(p[1]) << 8) |
           (static_cast<uint32_t>(p[2]) << 16) |
           (static_cast<uint32_t>(p[3]) << 24);
}

inline void WriteU16LE(uint8_t* p, uint16_t v) {
    p[0] = static_cast<uint8_t>(v & 0xFF);
    p[1] = static_cast<uint8_t>((v >> 8) & 0xFF);
}

inline void WriteI16LE(uint8_t* p, int16_t v) {
    WriteU16LE(p, static_cast<uint16_t>(v));
}

bool ReadAt(std::ifstream& file, uint64_t offset, void* dst, size_t len) {
    file.clear();
    file.seekg(static_cast<std::streamoff>(offset), std::ios::beg);
    if (!file.good()) return false;
    file.read(reinterpret_cast<char*>(dst), static_cast<std::streamsize>(len));
    return file.gcount() == static_cast<std::streamsize>(len);
}

struct XwbPcmLoader : public SoundSource {
    int getFrequency() override { return frequency; }
    int getNumFrames() override { return numFrames; }
    int getNumChannels() override { return numChannels; }
    int getBytesPerSample() override { return bytesPerSample; }
    int readFrames(int frames, short* buffer) override;

    std::ifstream file;
    int numFrames = 0;
    int numFramesLeft = 0;
    int numChannels = 2;
    int bytesPerSample = 2;
    int frequency = 48000;
};

int XwbPcmLoader::readFrames(int frames, short* buffer) {
    int toRead = std::min(numFramesLeft, frames);
    if (toRead <= 0) return 0;
    numFramesLeft -= toRead;

    std::streamsize bytesPerFrame =
        static_cast<std::streamsize>(bytesPerSample) * numChannels;
    file.read(reinterpret_cast<char*>(buffer), bytesPerFrame * toRead);
    return static_cast<int>(file.gcount() / bytesPerFrame);
}

struct XwbAdpcmLoader : public SoundSource {
    ~XwbAdpcmLoader() override;

    int getFrequency() override { return frequency; }
    int getNumFrames() override { return numFrames; }
    int getNumChannels() override { return numChannels; }
    int getBytesPerSample() override { return 2; }
    int readFrames(int frames, short* buffer) override;

    bool decodeNextPacket();

    std::ifstream file;
    uint64_t bytesRemaining = 0;
    uint32_t blockAlign = 0;
    int numFrames = 0;
    int numChannels = 2;
    int frequency = 44100;

    AVCodecContext* ctx = nullptr;
    AVPacket* pkt = nullptr;
    AVFrame* frame = nullptr;
    std::vector<uint8_t> packetBuf;
    std::vector<int16_t> outFifo;
    size_t outCursor = 0;
    bool eofSent = false;
};

XwbAdpcmLoader::~XwbAdpcmLoader() {
    if (frame) av_frame_free(&frame);
    if (pkt) av_packet_free(&pkt);
    if (ctx) avcodec_free_context(&ctx);
}

bool XwbAdpcmLoader::decodeNextPacket() {
    if (!ctx || !pkt || !frame) return false;

    while (true) {
        int ret = avcodec_receive_frame(ctx, frame);
        if (ret == 0) {
            const int ch = numChannels;
            const int nb = frame->nb_samples;
            outFifo.resize(static_cast<size_t>(nb) * ch);
            outCursor = 0;

            if (frame->format == AV_SAMPLE_FMT_S16) {
                std::memcpy(outFifo.data(), frame->data[0],
                            static_cast<size_t>(nb) * ch * sizeof(int16_t));
            } else if (frame->format == AV_SAMPLE_FMT_S16P) {
                for (int i = 0; i < nb; ++i) {
                    for (int c = 0; c < ch; ++c) {
                        const auto* plane =
                            reinterpret_cast<const int16_t*>(frame->data[c]);
                        outFifo[static_cast<size_t>(i) * ch + c] = plane[i];
                    }
                }
            } else {
                av_frame_unref(frame);
                return false;
            }
            av_frame_unref(frame);
            return true;
        }

        if (ret == AVERROR_EOF) {
            return false;
        }

        if (ret != AVERROR(EAGAIN)) {
            return false;
        }

        if (bytesRemaining >= blockAlign) {
            packetBuf.resize(blockAlign);
            file.read(reinterpret_cast<char*>(packetBuf.data()),
                      static_cast<std::streamsize>(blockAlign));
            std::streamsize got = file.gcount();
            if (got <= 0) {
                bytesRemaining = 0;
            } else {
                bytesRemaining -= static_cast<uint64_t>(got);
                av_packet_unref(pkt);
                pkt->data = packetBuf.data();
                pkt->size = static_cast<int>(got);
                if (avcodec_send_packet(ctx, pkt) < 0) return false;
                continue;
            }
        }

        if (!eofSent) {
            eofSent = true;
            if (avcodec_send_packet(ctx, nullptr) < 0) return false;
            continue;
        }

        return false;
    }
}

int XwbAdpcmLoader::readFrames(int frames, short* buffer) {
    if (frames <= 0) return 0;
    const int ch = numChannels;
    int written = 0;

    while (written < frames) {
        size_t availFrames = (outFifo.size() - outCursor) / ch;
        if (availFrames == 0) {
            if (!decodeNextPacket()) break;
            availFrames = (outFifo.size() - outCursor) / ch;
            if (availFrames == 0) break;
        }

        int copyFrames =
            std::min(frames - written, static_cast<int>(availFrames));
        std::memcpy(buffer + static_cast<size_t>(written) * ch,
                    outFifo.data() + outCursor,
                    static_cast<size_t>(copyFrames) * ch * sizeof(int16_t));
        outCursor += static_cast<size_t>(copyFrames) * ch;
        written += copyFrames;
    }

    return written;
}

XwbAdpcmLoader* CreateAdpcmLoader(std::ifstream&& file, uint64_t dataOffset,
                                  uint32_t dataLen, uint32_t sampleRate,
                                  uint32_t channels, uint32_t alignField) {
    const uint32_t blockAlign =
        (alignField + ADPCM_BLOCKALIGN_OFFSET) * channels;
    if (blockAlign <= 7 * channels || channels == 0 || sampleRate == 0) {
        return nullptr;
    }

    const uint32_t samplesPerBlock =
        ((blockAlign - 7 * channels) * 2) / channels + 2;
    if (samplesPerBlock == 0) return nullptr;

    const AVCodec* codec = avcodec_find_decoder(AV_CODEC_ID_ADPCM_MS);
    if (!codec) return nullptr;

    AVCodecContext* ctx = avcodec_alloc_context3(codec);
    if (!ctx) return nullptr;

    ctx->sample_rate = static_cast<int>(sampleRate);
    av_channel_layout_default(&ctx->ch_layout, static_cast<int>(channels));
    ctx->block_align = static_cast<int>(blockAlign);
    ctx->bits_per_coded_sample = 4;

    // Standard MS-ADPCM extradata (wSamplesPerBlock + wNumCoef + 7 coef pairs).
    constexpr int EXTRA_SIZE = 32;
    ctx->extradata = static_cast<uint8_t*>(
        av_mallocz(EXTRA_SIZE + AV_INPUT_BUFFER_PADDING_SIZE));
    if (!ctx->extradata) {
        avcodec_free_context(&ctx);
        return nullptr;
    }
    ctx->extradata_size = EXTRA_SIZE;
    WriteU16LE(ctx->extradata + 0, static_cast<uint16_t>(samplesPerBlock));
    WriteU16LE(ctx->extradata + 2, 7);
    static const int16_t COEFFS[7][2] = {
        {256, 0}, {512, -256}, {0, 0},      {192, 64},
        {240, 0}, {460, -208}, {392, -232},
    };
    for (int i = 0; i < 7; ++i) {
        WriteI16LE(ctx->extradata + 4 + i * 4, COEFFS[i][0]);
        WriteI16LE(ctx->extradata + 6 + i * 4, COEFFS[i][1]);
    }

    if (avcodec_open2(ctx, codec, nullptr) < 0) {
        avcodec_free_context(&ctx);
        return nullptr;
    }

    file.clear();
    file.seekg(static_cast<std::streamoff>(dataOffset), std::ios::beg);
    if (!file.good()) {
        avcodec_free_context(&ctx);
        return nullptr;
    }

    auto* loader = new XwbAdpcmLoader;
    loader->file = std::move(file);
    loader->bytesRemaining = dataLen;
    loader->blockAlign = blockAlign;
    loader->numChannels = static_cast<int>(channels);
    loader->frequency = static_cast<int>(sampleRate);
    loader->numFrames = static_cast<int>(
        (static_cast<uint64_t>(dataLen) / blockAlign) * samplesPerBlock);
    loader->ctx = ctx;
    loader->pkt = av_packet_alloc();
    loader->frame = av_frame_alloc();
    return loader;
}

}  // anonymous namespace

SoundSource* LoadXwb(std::ifstream&& file, std::string& title,
                     std::string& artist) {
    (void)artist;

    uint8_t hdr[52] = {};
    if (!ReadAt(file, 0, hdr, 12)) return nullptr;
    if (std::memcmp(hdr, "WBND", 4) != 0) {
        Debug::log(
            "XWB: unsupported signature (expected little-endian WBND)\n");
        return nullptr;
    }

    const uint32_t version = ReadU32LE(hdr + 4);
    const int lastSeg = (version <= 3) ? 3 : 4;
    const uint64_t segTableOff = (version >= 42) ? 12 : 8;
    const size_t segCount = static_cast<size_t>(lastSeg + 1);

    if (version == 1 || segCount > 5) return nullptr;

    uint8_t segBytes[40] = {};
    if (!ReadAt(file, segTableOff, segBytes, segCount * 8)) return nullptr;

    uint32_t segOff[5] = {};
    uint32_t segLen[5] = {};
    for (size_t i = 0; i < segCount; ++i) {
        segOff[i] = ReadU32LE(segBytes + i * 8);
        segLen[i] = ReadU32LE(segBytes + i * 8 + 4);
    }

    // Read WAVEBANKDATA (segment 0).
    uint8_t bd[96] = {};
    const size_t bankNameLen = (version == 2 || version == 3) ? 16 : 64;
    const size_t bdNeed = 8 + bankNameLen + 12;
    if (segLen[0] < bdNeed || !ReadAt(file, segOff[0], bd, bdNeed)) {
        return nullptr;
    }

    const uint32_t bankFlags = ReadU32LE(bd);
    const uint32_t entryCount = ReadU32LE(bd + 4);
    if (entryCount == 0) return nullptr;

    const uint32_t metaElemSize = ReadU32LE(bd + 8 + bankNameLen);
    const uint32_t nameElemSize = ReadU32LE(bd + 8 + bankNameLen + 4);
    const uint32_t alignment = ReadU32LE(bd + 8 + bankNameLen + 8);
    if (metaElemSize == 0) return nullptr;

    uint32_t compactFormat = 0;
    if ((bankFlags & XWB_FLAG_COMPACT) != 0) {
        uint8_t cfBytes[4] = {};
        if (!ReadAt(file, segOff[0] + bdNeed, cfBytes, 4)) return nullptr;
        compactFormat = ReadU32LE(cfBytes);
    }

    uint64_t waveDataBase = segOff[lastSeg];
    if (waveDataBase == 0) {
        waveDataBase = static_cast<uint64_t>(segOff[1]) +
                       static_cast<uint64_t>(entryCount) * metaElemSize;
    }

    // Select the longest entry (avoids picking the 15s preview track in DDR).
    uint32_t bestIdx = 0;
    uint32_t bestFmt = 0;
    uint32_t bestOff = 0;
    uint32_t bestLen = 0;

    for (uint32_t i = 0; i < entryCount; ++i) {
        uint8_t ent[24] = {};
        const size_t toRead = std::min<size_t>(metaElemSize, sizeof(ent));
        if (!ReadAt(file, segOff[1] + static_cast<uint64_t>(i) * metaElemSize,
                    ent, toRead)) {
            return nullptr;
        }

        uint32_t fmt = 0;
        uint32_t playOff = 0;
        uint32_t playLen = 0;

        if ((bankFlags & XWB_FLAG_COMPACT) != 0) {
            uint32_t compact = ReadU32LE(ent);
            fmt = compactFormat;
            playOff = (compact & ((1U << 21) - 1)) * alignment;
            uint32_t nextOff = 0;
            if (i + 1 == entryCount) {
                nextOff = segLen[lastSeg];
            } else {
                uint8_t nextEnt[4] = {};
                if (!ReadAt(
                        file,
                        segOff[1] + static_cast<uint64_t>(i + 1) * metaElemSize,
                        nextEnt, 4)) {
                    return nullptr;
                }
                nextOff = (ReadU32LE(nextEnt) & ((1U << 21) - 1)) * alignment;
            }
            if (nextOff > playOff) playLen = nextOff - playOff;
        } else {
            if (toRead < 16) return nullptr;
            fmt = ReadU32LE(ent + 4);
            playOff = ReadU32LE(ent + 8);
            playLen = ReadU32LE(ent + 12);
            if (playLen == 0) playLen = segLen[lastSeg];
        }

        if (playLen > bestLen) {
            bestIdx = i;
            bestFmt = fmt;
            bestOff = playOff;
            bestLen = playLen;
        }
    }

    if (bestLen == 0) return nullptr;

    uint32_t codec = bestFmt & 0x3U;
    const uint32_t channels = (bestFmt >> 2) & 0x7U;
    const uint32_t sampleRate = (bestFmt >> 5) & 0x3FFFFU;
    const uint32_t alignField = (bestFmt >> 23) & 0xFFU;
    const uint32_t bitsFlag = (bestFmt >> 31) & 0x1U;

    if (version <= 3 && codec == 1) codec = XWB_TAG_ADPCM;
    if (channels == 0 || sampleRate == 0) return nullptr;

    // Populate title from entry name segment if empty.
    const int nameSegIdx = (version >= 42) ? 3 : 2;
    if (title.empty() && nameElemSize > 0 && segOff[nameSegIdx] != 0 &&
        segLen[nameSegIdx] >=
            static_cast<uint32_t>((bestIdx + 1) * nameElemSize)) {
        std::vector<char> nameBuf(nameElemSize + 1, 0);
        if (ReadAt(file,
                   segOff[nameSegIdx] +
                       static_cast<uint64_t>(bestIdx) * nameElemSize,
                   nameBuf.data(), nameElemSize)) {
            title = std::string(nameBuf.data());
        }
    }

    const uint64_t absDataOff = waveDataBase + bestOff;

    if (codec == XWB_TAG_PCM) {
        const int bytesPerSample = bitsFlag ? 2 : 1;
        const int bytesPerFrame = bytesPerSample * static_cast<int>(channels);
        file.clear();
        file.seekg(static_cast<std::streamoff>(absDataOff), std::ios::beg);
        if (!file.good()) return nullptr;

        auto* loader = new XwbPcmLoader;
        loader->file = std::move(file);
        loader->frequency = static_cast<int>(sampleRate);
        loader->numChannels = static_cast<int>(channels);
        loader->bytesPerSample = bytesPerSample;
        loader->numFrames = static_cast<int>(bestLen / bytesPerFrame);
        loader->numFramesLeft = loader->numFrames;
        return loader;
    }

    if (codec == XWB_TAG_ADPCM) {
        return CreateAdpcmLoader(std::move(file), absDataOff, bestLen,
                                 sampleRate, channels, alignField);
    }

    Debug::blockBegin(Debug::ERROR, "could not load xwb audio");
    Debug::log("reason: unsupported XWB codec tag %u\n", codec);
    Debug::blockEnd();
    return nullptr;
}

}  // namespace Vortex
