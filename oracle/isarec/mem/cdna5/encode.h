// SPDX-License-Identifier: MIT
/// @file encode.h
/// @brief Encode one memory instruction with rocjitsu's generated cdna5 builders.
#pragma once

#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <vector>

namespace memrec {

using EncFields = std::map<std::string, uint32_t>;

/// Words of one instruction of encoding @p enc (SMEM VDS VBUFFER VGLOBAL VFLAT VSCRATCH
/// VIMAGE), opcode @p op. IOFFSET fields are 24-bit two's complement.
std::optional<std::vector<uint32_t>> encode_mem(const std::string &enc, unsigned op,
                                                const EncFields &f);

/// S_WAIT_ASYNCCNT @p count.
uint32_t encode_s_wait_asynccnt(uint16_t count);

} // namespace memrec
