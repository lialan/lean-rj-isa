// SPDX-License-Identifier: MIT
/// @file encode.h
/// @brief Encode one gfx1250 instruction with rocjitsu's generated cdna5 builders
/// (G/cdna5/builders.h). The encodings without a builder are assembled from the generated
/// machine-instruction layouts (G/cdna5/machine_insts.h, vopd.cpp): the DPP16/DPP8 control dword
/// after a VOP1/VOP2/VOPC/VOP3/VOP3P word with src0 = 250/233/234, 32- and 64-bit literals, VOPD
/// and VOPD3, and the VOP3PX2 scaled-WMMA pair. A case is kept only if rocjitsu decodes its
/// words to the intended class (main.cpp), so these encoders are checked on every record.
#pragma once

#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <vector>

namespace isarec5 {

using Fields = std::map<std::string, uint32_t>;

/// Words of one instruction of IR encoding @p enc (ENC_SOP1, ENC_VOP3P, ...), opcode @p op,
/// with builder fields @p f; @p extra dwords follow (a DPP control dword, then a literal).
/// nullopt for an encoding without a builder.
std::optional<std::vector<uint32_t>> encode(const std::string &enc, unsigned op, const Fields &f,
                                            const std::vector<uint32_t> &extra);

/// Builder field that carries operand @p name of encoding @p enc ("" when the operand has no
/// field: implicit operands and literal dwords).
std::string field_of(const std::string &enc, const std::string &name);

/// VOPD (dual issue) slots: X and Y opcodes, sources and destinations as encoded.
struct VopdSlot {
  unsigned op = 0;
  unsigned src0 = 0;  ///< 9-bit source selector
  unsigned vsrc1 = 0; ///< VGPR (low 8 bits)
  unsigned vsrc2 = 0; ///< VOPD3: VGPR or SGPR (cndmask) selector
  unsigned vdst = 0;  ///< VGPR (low 8 bits)
  unsigned neg = 0;   ///< VOPD3 source negates
};
/// VOPD (64-bit, opx 4 bits, opy 5 bits; vdsty bit 0 is ~vdstx bit 0) or VOPD3 (96-bit, prefix
/// 0xCF); @p literal is appended for VOPD when present.
std::vector<uint32_t> encode_vopd(bool vopd3, const VopdSlot &x, const VopdSlot &y,
                                  std::optional<uint32_t> literal);

} // namespace isarec5
