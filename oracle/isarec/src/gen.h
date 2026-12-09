// SPDX-License-Identifier: MIT
/// @file gen.h
/// @brief O1 input generation (plan §3): per class, the mandatory boundary sweep first, then
/// EXEC patterns, semantics modes, MODE variants, source kinds (SGPR, inline constants, literals,
/// special registers), VOP3/VOP3P modifiers, M0 GPR indexing, DPP/SDWA controls on modifier
/// paths, allocation/TTMP rules, random cases, and the issue-boundary cases.
#pragma once

#include "isarec.h"

#include <optional>
#include <string>
#include <vector>

namespace isarec {

enum class SrcMode : uint8_t { Default, Sgpr, Inline, Literal, Special };

/// One control case: what to vary for one record.
struct Control {
  std::string label;
  std::string boundary = "callback";
  int mode = 7;
  uint32_t mode_reg = 0x3f0;
  int exec = 0; ///< 0 all, 1 zero, 2 alternating, 3 single lane, 4 random
  unsigned phase = 0;
  bool random = false;
  SrcMode src = SrcMode::Default;
  bool mods = false;     ///< random VOP3/VOP3P/MFMA modifier fields
  bool alias = false;    ///< destination aliases the first VGPR source
  bool gpr_idx = false;  ///< MODE.GPR_IDX_EN with M0 index and enables
  int modpath = 0;       ///< 1 DPP, 2 SDWA
  bool discard = false;  ///< VGPR destination outside a small allocation
  bool special_dst = false;
  bool priv = false;     ///< STATUS.PRIV (shader may write TTMPs)
  bool trap_handler = false;
  bool in_trap = false;
  uint32_t trapsts = 0;
  unsigned src_k = 0; ///< selects among inline constants / special registers / DPP controls
  bool wmask = false; ///< random VGPR write mask (otherwise all lanes)
  // MFMA budget (gen.cpp add_mfma_budget): CBSZ/ABID/BLGP/ACC/ACC_CD values replacing the drawn
  // ones (-1 keeps the draw), and the D tuple placement: 1 across v255 into the AccVGPRs, 2 past
  // a255 (outside the wave's registers), 3 C in place (C aliases D).
  int cbsz = -1, abid = -1, blgp = -1, acc = -1, acc_cd = -1;
  int place = 0;
  // U-SALU budgets (gen.cpp add_salu_budget):
  int scc = -1;          ///< STATUS.SCC forced to 0 or 1 (-1: random)
  int64_t m0 = -1;       ///< M0 forced (-1: random); with m0_rel, the selector M0 indexes to
  bool m0_rel = false;   ///< M0 = m0 - the OPR_SREG operand's selector (S_MOVREL), wrapping
  int sreg_sel = -1;     ///< the selector of the OPR_SREG operands (-1: a free SGPR)
  unsigned src_role = 0; ///< the source a non-default source kind applies to
  // U-SCTRL budgets (gen.cpp add_sctrl_budget, Builder::sctrl_frame):
  int64_t imm = -1; ///< the 16-bit / SIMM4 / SIMM8 immediate (-1: generated)
  /// PC at the callback boundary (the issue boundary fetches at kCodePc).
  std::optional<uint64_t> pc = std::nullopt;
  std::optional<uint64_t> vcc = std::nullopt;
  /// The value of the first SGPR source (both words of a pair).
  std::optional<uint64_t> sval = std::nullopt;
  uint32_t status_set = 0;  ///< STATUS bits forced on
  bool self_halted = false; ///< the self-halt latch set
  bool trap_saved = false;  ///< random trap-handler saved STATUS and EXEC
  /// DPP/SDWA budget (gen.cpp add_dppsdwa_budget): the modifier-path dword above its src0 byte,
  /// replacing the drawn one (-1: drawn). SDWA S0 [23] and S1 [31] and VOPC SD [15] take SGPRs.
  int64_t mod_word = -1;
};

/// The control cases of one class, in record order.
std::vector<Control> schedule(const PlanClass &pc);

/// Build one case; nullopt when this control does not apply to the class (for example a
/// literal on an encoding without one). @p reason receives why.
std::optional<Case> build_case(const PlanClass &pc, const Control &ctl, uint64_t seed,
                               std::string &reason);

} // namespace isarec
