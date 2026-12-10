// SPDX-License-Identifier: MIT
/// @file gen.h
/// @brief O1 input generation for gfx1250 (plan §3): per class, the mandatory boundary sweep,
/// then EXEC patterns (wave32 EXEC_LO with EXEC_HI/VCC_HI as scalar scratch), semantics modes,
/// MODE variants, VGPR-MSB bank selectors and bank-spanning register tuples, source kinds (SGPR,
/// inline constants, 32- and 64-bit literals, special registers), VOP3/VOP3P/WMMA modifiers,
/// DPP16/DPP8 controls, the setreg VGPR-MSB hazard latch, random cases, the issue boundary,
/// per-family budgets (tools/isarec/budgets/cdna5) and the gate witness sequences.
#pragma once

#include "isarec.h"

#include <optional>
#include <string>
#include <vector>

namespace isarec5 {

/// Special64Cross: the first 64-bit scalar source reads a selector whose pair crosses a register
/// region (kCross64; rocjitsu reports UB and reads 0).
enum class SrcMode : uint8_t { Default, Sgpr, Inline, Literal, Literal64, Special, Special64Cross };

/// One control case: what to vary for one record. Every field has a neutral default; schedule()
/// builds controls field by field.
struct Control {
  std::string label;
  std::string boundary = "callback"; ///< callback | issue | sequence
  int mode = 7;
  uint32_t mode_reg = 0x3f0; ///< MODE without the VGPR-MSB selectors (MODE[19:12])
  int exec = 0;    ///< EXEC_LO: 0 all, 1 zero, 2 alternating, 3 single lane, 4 random
  int exec_hi = 0; ///< EXEC_HI and VCC_HI (wave32 scalar scratch): 0 random, 1 zero, 2 all ones
  unsigned phase = 0;
  bool random = false;
  SrcMode src = SrcMode::Default;
  unsigned src_role = 0; ///< the source a non-default source kind applies to
  unsigned src_k = 0;    ///< selects among inline constants / special registers / controls
  bool mods = false;     ///< random VOP3/VOP3P/WMMA modifier fields
  bool alias = false;    ///< the VGPR destination aliases the first VGPR source
  /// VGPR-MSB selectors as the MODE-layout byte (MODE[19:12]: dst [1:0], src0 [3:2], src1 [5:4],
  /// src2 [7:6]); -1 all banks 0, -2 random.
  int msb = -1;
  /// 1: multi-dword VGPR tuples start below a bank boundary and run into the next bank;
  /// 2: they start at v1023 - k and run past the 1,024-register block.
  int span = 0;
  int modpath = 0;       ///< 1 DPP16, 2 DPP8, 3 DPP8 with FI
  int64_t mod_word = -1; ///< DPP control dword above its src0 byte (-1: drawn)
  bool discard = false;  ///< 256-VGPR allocation, VGPR destination in bank 1-3 (outside it)
  bool special_dst = false;
  bool priv = false; ///< STATUS.PRIV
  bool trap_handler = false;
  bool in_trap = false;
  uint32_t trapsts = 0;
  uint32_t trap_ctrl = 0; ///< WAVE_TRAP_CTRL (ALU exception enables [6:0])
  bool wmask = false;     ///< random VGPR write mask (otherwise all 32 lanes)
  bool hazard = false;    ///< the setreg VGPR-MSB hazard latch armed on entry
  int scc = -1;           ///< STATUS.SCC forced (-1: random)
  int64_t m0 = -1;        ///< M0 forced
  int sreg_sel = -1;      ///< the selector of OPR_SREG/OPR_SDST operands (-1: a free SGPR)
  int64_t imm = -1;       ///< the 16-bit immediate (-1: generated)
  std::optional<uint64_t> pc = std::nullopt; ///< PC at the callback boundary
  std::optional<uint64_t> vcc = std::nullopt;
  std::optional<uint64_t> sval = std::nullopt; ///< value of the first SGPR source
  uint32_t status_set = 0;
  /// VOPD (class 0): 0 VOPD, 1 VOPD3 (-1: drawn), and the X/Y opcodes (-1: drawn).
  int vopd3 = -1, opx = -1, opy = -1;
  /// WMMA F8F6F4 matrix formats (A = opsel, B = opsel_hi | opsel_hi_2 << 2; -1: 0 or drawn).
  int fmt_a = -1, fmt_b = -1;
  /// VOP3PX2 (class 1260): scale op 0x35/0x3a, matrix op 0x33/0x88, scale formats (-1: drawn).
  int scale_op = -1, matrix_op = -1, scale_a = -1, scale_b = -1;
  /// Forced VGPR low fields of the first VGPR source and the VGPR destination (-1: drawn).
  int vsrc = -1, vdst = -1;
  /// Gate witness sequence (sequence boundary; gen.cpp gate_sequence), -1 none.
  int gate = -1;
};

/// The control cases of one class, in record order.
std::vector<Control> schedule(const PlanClass &pc);

/// Build one case; nullopt when this control does not apply to the class. @p reason says why.
std::optional<Case> build_case(const PlanClass &pc, const Control &ctl, uint64_t seed,
                               std::string &reason);

} // namespace isarec5
