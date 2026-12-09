// SPDX-License-Identifier: MIT
/// @file values.h
/// @brief Operand value formats and the mandatory boundary sweep tables (plan §3 "O1 input
/// generation"): per element type, zeros, signed zeros, infinities, quiet and signalling NaNs
/// with payloads, denormal and normal extremes, +-1, integer extremes, sign bits, all ones,
/// alternating bits and values next to rounding and conversion boundaries.
#pragma once

#include "isarec.h"

#include <cstdint>
#include <string>
#include <vector>

namespace isarec5 {

/// Element type of an operand format.
enum class Elem : uint8_t { B32, I32, F16, BF16, F32, F64, I16, I64, I8, FP8, BF8, FP6, FP4, I4, I24 };

/// An operand format: element type, element bits and elements per 32-bit word (packed formats)
/// and the operand's total width in dwords.
struct ValueFormat {
  Elem elem = Elem::B32;
  unsigned elem_bits = 32;
  unsigned dwords = 1;
  std::string name; ///< FMT_* without the prefix
};

ValueFormat parse_format(const std::string &fmt, unsigned size_bits);

/// Sweep table of an element type (bit patterns, low elem_bits used).
const std::vector<uint64_t> &sweep_table(Elem e);

/// Fill the @p dwords words of one lane of a source operand. @p c is the sweep counter
/// (phase * 32 + lane for vector operands, phase for scalar ones), @p role separates the
/// operands of one instruction, @p random selects uniformly random bits instead of the table.
void lane_value(const ValueFormat &f, uint64_t c, unsigned role, bool random, Rng &rng,
                uint32_t *out);

/// Sweep phases that cover every table value of every source (one value per lane) and every
/// (src0, src1) value pair for two or more vector sources, capped at @p cap.
unsigned sweep_phases(const std::vector<ValueFormat> &srcs, bool vector, unsigned cap);

} // namespace isarec5
