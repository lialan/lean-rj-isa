-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form
import RjIsa.State.Hwreg

/-!
# cdna5 family SCTRL (Phase 8)

Owned by the p8-scalar unit. `table` maps a cdna5 class id to its form (`RjIsa.Exec.Cdna5.Form`);
`classes` lists exactly the ids `table` covers, all assigned to SCTRL in
`inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`). `RjIsa.Exec.Table` joins
the family tables (`families5`) and checks that the lists are disjoint and match the tables.

Covered: the walking-skeleton forms of classes 137 `s_nop` (SOPP, `sNopSopp`), 142
`s_set_vgpr_msb` (SOPP, `sSetVgprMsbSopp`), 186 `s_setreg_b32` and 187 `s_setreg_imm32_b32`
(SOPK, `sSetreg`, a full-state kernel). The last three carry the setreg / `S_SET_VGPR_MSB`
adjacency hazard (`RjIsa.Exec.Families.Cdna5Step`): `s_set_vgpr_msb` sets the form's
`setVgprMsb` flag, and the HWREG write arms the latch.
-/

namespace RjIsa.Exec.Hand.Cdna5

open RjIsa.Operand (failed execMaskP vgprWriteMaskP writeSccW)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjArith

/-- `SSetVgprMsbSopp::execute_impl`: `set_vgpr_msb_mode(simm16 & 0xff)`, MODE[19:12] in MODE
layout.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:41-43 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:233-238 @ e74d2436 -/
def sSetVgprMsbSopp (simm16 : Nat) : Body :=
  let v : BitVec 8 := BitVec.ofNat 8 simm16
  done [.bits .mode WaveState.vgprMsbModeMask
    ((WaveState.setVgprMsbToModeLayout v).setWidth 32 <<< WaveState.vgprMsbModeShift)]

/-- `SNopSopp::execute_impl`: nothing.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:24 @ e74d2436 -/
def sNopSopp : Body := done []

/-- `SSetregB32Sopk::execute_impl` (`kind = setreg`, source `sdst` read as a scalar) and
`SSetregImm32B32Sopk::execute_impl` (`kind = setregImm32`, source the literal): read the source,
then `write_hwreg_field` with the write kind; a failed write only logs. A full-state kernel: the
write may change TRAP_CTRL and the other wave-owned GFX12 words and arm the
`S_SET_VGPR_MSB` hazard latch, which are not storage words.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopk_exec.cpp:113-131 @ e74d2436 -/
def sSetreg (kind : HwregWriteKind) (c : WaveConfig) (simm16 : Nat) (src : Opnd)
    (s : WaveState c) : Except Gap (WaveState c × Result) :=
  let (value, s1) := readScalar32 s src
  match Hwreg.setregKind s.cu s1 (BitVec.ofNat 16 simm16) value kind with
  | none => .error { reason := "the HWREG table of this family is not ported" }
  | some (_, t) => .ok (t, { writes := [] })

end RjIsa.Exec.Hand.Cdna5

namespace RjIsa.Exec.Families.Cdna5.Sctrl

open RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Hand.Cdna5

/-- The forms of this family, by cdna5 class id (the positions of the classes' callbacks in the
cdna5 dispatch table: `SNopSopp` at 137, `SSetVgprMsbSopp` at 142, `SSetregB32Sopk` at 186,
`SSetregImm32B32Sopk` at 187). Operands follow the carrier's rocjitsu order: SOPP
`srcs = [simm16]`; SOPK setreg `srcs = [sdst or literal]`, `dsts = [simm16]`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:55 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:192 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:197 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:241-244 @ e74d2436 -/
def table : Nat → Option Cdna5.Form
  | 137 => some { name := "s_nop", isValu := false, isSalu := true,
                  kernel := .body fun _ _ => sNopSopp }
  | 142 => some { name := "s_set_vgpr_msb", isValu := false, isSalu := true, setVgprMsb := true,
                  kernel := .body fun _ i => sSetVgprMsbSopp (opnd i.srcs 0).ev }
  | 186 => some { name := "s_setreg_b32", isValu := false, isSalu := true,
                  kernel := .full fun c i s =>
                    sSetreg .setreg c (opnd i.dsts 0).ev (opnd i.srcs 0) s }
  | 187 => some { name := "s_setreg_imm32_b32", isValu := false, isSalu := true,
                  kernel := .full fun c i s =>
                    sSetreg .setregImm32 c (opnd i.dsts 0).ev (opnd i.srcs 0) s }
  | _ => none

/-- The class ids `table` covers. -/
def classes : List Nat := [137, 142, 186, 187]

end RjIsa.Exec.Families.Cdna5.Sctrl
