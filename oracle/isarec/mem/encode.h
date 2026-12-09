// SPDX-License-Identifier: MIT
/// @file encode.h
/// @brief Encode one memory instruction with rocjitsu's generated cdna4 builders.
#pragma once

#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <vector>

namespace memrec {

using EncFields = std::map<std::string, uint32_t>;

/// Words of one instruction of encoding @p enc (SMEM DS FLAT MUBUF MTBUF), opcode @p op.
/// FLAT `offset` is 13 bits (bit 12 is the sign bit of GLOBAL/SCRATCH offsets).
std::optional<std::vector<uint32_t>> encode_mem(const std::string &enc, unsigned op,
                                                const EncFields &f);

} // namespace memrec
