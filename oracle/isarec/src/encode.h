// SPDX-License-Identifier: MIT
/// @file encode.h
/// @brief Encode one instruction with rocjitsu's generated cdna4 builders (G/cdna4/builders.h).
#pragma once

#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <vector>

namespace isarec {

using Fields = std::map<std::string, uint32_t>;

/// Words of one instruction of IR encoding @p enc (ENC_SOP1, VOP3P_MFMA, ...), opcode @p op,
/// with builder fields @p f; @p extra dwords follow (a literal, or the DPP/SDWA control word).
/// nullopt for an encoding without a builder.
std::optional<std::vector<uint32_t>> encode(const std::string &enc, unsigned op, const Fields &f,
                                            const std::vector<uint32_t> &extra);

/// Builder field that carries operand @p name of encoding @p enc ("" when the operand has no
/// field: implicit operands and literal dwords).
std::string field_of(const std::string &enc, const std::string &name);

} // namespace isarec
