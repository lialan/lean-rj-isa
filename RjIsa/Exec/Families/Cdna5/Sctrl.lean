-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form
import RjIsa.Exec.Families.Cdna5.Gen.Sctrl
import RjIsa.Glue.Cdna5.ScalarCtrl
import RjIsa.State.Hwreg

/-!
# cdna5 family SCTRL (Phase 8)

Owned by the p8-scalar unit. `table` maps a cdna5 class id to its form (`RjIsa.Exec.Cdna5.Form`);
`classes` lists exactly the ids `table` covers, all assigned to SCTRL in
`inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`). `RjIsa.Exec.Table` joins
the family tables (`families5`) and checks that the lists are disjoint and match the tables.

Every SCTRL class is covered: the 19 `noop` classes by the generated empty bodies of
`RjIsa.Exec.Gen.Cdna5.Sctrl` (`tools/exec_gen/sctrl.py --arch cdna5`, among them 137 `s_nop`),
`s_set_vgpr_msb` (142) and `s_setreg*` (186, 187) by the hand forms below, which carry the
setreg / `S_SET_VGPR_MSB` adjacency hazard (`RjIsa.Exec.Families.Cdna5Step`: `s_set_vgpr_msb`
sets the form's `setVgprMsb` flag, and the HWREG write arms the latch), and the rest by the hand
bodies of `RjIsa.Glue.Cdna5.ScalarCtrl`. `s_trap` (`softwareTrap`), `s_code_end` (`codeEnd`) and
`s_set_pc_i64` / `s_swap_pc_i64` (`indirectPc`) also have issue-step behaviour
(`RjIsa.Step.Cdna5.issue`). CU inputs outside `CuView` take `ScalarCtrl.CuInputs`' defaults.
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

open RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Hand.Cdna5 RjIsa.Glue.Cdna5.ScalarCtrl

/-- The instruction's size in bytes (its words). -/
def size (i : Inst) : Nat := 4 * i.words.size

/-- The encoding value of source 0 (SOPP/SOPK `simm16`). -/
def simm (i : Inst) : Nat := (opnd i.srcs 0).ev

/-- A form with a body kernel (`isSalu`: the encoding is SOP*). -/
def bodyForm (name : String) (k : WaveConfig → Inst → Body) (isSalu : Bool := true) : Form :=
  { name, isValu := false, isSalu, kernel := .body k }

/-- A form with a full-state kernel. -/
def fullForm (name : String)
    (k : (c : WaveConfig) → Inst → WaveState c → Except Gap (WaveState c × Result))
    (isSalu : Bool := true) : Form :=
  { name, isValu := false, isSalu, kernel := .full k }

/-- The hand-written forms. Operands follow the carrier's rocjitsu order: SOP1 `srcs = [ssrc0]`,
`dsts = [sdst]`; SOPP `srcs = [simm16]`; SOPK `s_getreg_b32` `srcs = [simm16]`, `dsts = [sdst]`,
`s_setreg*` `srcs = [sdst or literal]`, `dsts = [simm16]`, `s_call_i64` `srcs = [simm16]`,
`dsts = [sdst]`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:55 @ e74d2436 -/
def hand : Nat → Option Form
  | 7 => some (bodyForm "s_get_shader_cycles_u64" fun c i =>
      sGetShaderCyclesU64Sop1 c {} (opnd i.dsts 0))
  | 62 => some { bodyForm "s_set_pc_i64" (fun c i => sSetPcI64Sop1 c (opnd i.srcs 0) (size i))
                 with indirectPc := true }
  | 63 => some { bodyForm "s_swap_pc_i64"
                   (fun c i => sSwapPcI64Sop1 c (opnd i.dsts 0) (opnd i.srcs 0) (size i))
                 with indirectPc := true }
  | 64 => some (bodyForm "s_rfe_i64" fun c i => sRfeI64Sop1 c (opnd i.srcs 0) (size i))
  | 65 => some (bodyForm "s_add_pc_i64" fun c i => sAddPcI64Sop1 c (opnd i.srcs 0))
  | 66 => some (fullForm "s_sendmsg_rtn_b32" fun c i s =>
      runBody (sSendmsgRtn c {} s.ident.dispatchId (opnd i.dsts 0) (opnd i.srcs 0)) s)
  | 67 => some (fullForm "s_sendmsg_rtn_b64" fun c i s =>
      runBody (sSendmsgRtn c {} s.ident.dispatchId (opnd i.dsts 0) (opnd i.srcs 0)) s)
  | 73 => some (bodyForm "s_alloc_vgpr" fun _ _ => emptyBody)
  | 75 => some (fullForm "s_sleep_var" fun c i s => sSleepVarSop1 c (opnd i.srcs 0) s)
  | 138 => some (bodyForm "s_sethalt" fun _ i => sSethaltSopp (simm i))
  | 139 => some (fullForm "s_sleep" fun _ i s => sSleepSopp (simm i) s)
  | 142 => some { bodyForm "s_set_vgpr_msb" (fun _ i => sSetVgprMsbSopp (simm i))
                  with setVgprMsb := true }
  | 143 => some (bodyForm "s_delay_alu" fun _ _ => emptyBody)
  | 144 => some (bodyForm "s_wait_alu" fun _ _ => emptyBody)
  | 145 => some (bodyForm "s_wait_idle" fun _ i => sWaitSopp 145 (simm i))
  | 146 => some { bodyForm "s_trap" (fun _ _ => emptyBody) with softwareTrap := true }
  | 151 => some { bodyForm "s_code_end" (fun _ _ => sCodeEndSopp) with codeEnd := true }
  | 152 => some (bodyForm "s_branch" fun c i => branchIf (branchCond c 152) (simm i) (size i))
  | 153 => some (bodyForm "s_cbranch_scc0" fun c i =>
      branchIf (branchCond c 153) (simm i) (size i))
  | 154 => some (bodyForm "s_cbranch_scc1" fun c i =>
      branchIf (branchCond c 154) (simm i) (size i))
  | 155 => some (bodyForm "s_cbranch_vccz" fun c i =>
      branchIf (branchCond c 155) (simm i) (size i))
  | 156 => some (bodyForm "s_cbranch_vccnz" fun c i =>
      branchIf (branchCond c 156) (simm i) (size i))
  | 157 => some (bodyForm "s_cbranch_execz" fun c i =>
      branchIf (branchCond c 157) (simm i) (size i))
  | 158 => some (bodyForm "s_cbranch_execnz" fun c i =>
      branchIf (branchCond c 158) (simm i) (size i))
  | 159 => some (bodyForm "s_endpgm" fun _ _ => sEndpgm .normal)
  | 160 => some (bodyForm "s_endpgm_saved" fun _ _ => sEndpgm .saved)
  | 161 => some (bodyForm "s_wakeup" fun _ _ => sWakeupSopp)
  | 162 => some (bodyForm "s_setprio" fun _ i => sSetprioSopp (simm i))
  | 163 => some (bodyForm "s_sendmsg" fun _ i => sSendmsgSopp (simm i))
  | 164 => some (bodyForm "s_sendmsghalt" fun _ i => sSendmsghaltSopp (simm i))
  | 169 => some (bodyForm "s_icache_inv" fun _ _ => sIcacheInvSopp)
  | 171 => some (bodyForm "s_wait_loadcnt" fun _ i => sWaitSopp 171 (simm i))
  | 172 => some (bodyForm "s_wait_storecnt" fun _ i => sWaitSopp 172 (simm i))
  | 174 => some (bodyForm "s_wait_dscnt" fun _ i => sWaitSopp 174 (simm i))
  | 175 => some (bodyForm "s_wait_kmcnt" fun _ i => sWaitSopp 175 (simm i))
  | 176 => some (bodyForm "s_wait_loadcnt_dscnt" fun _ i => sWaitSopp 176 (simm i))
  | 177 => some (bodyForm "s_wait_storecnt_dscnt" fun _ i => sWaitSopp 177 (simm i))
  | 178 => some (bodyForm "s_wait_asynccnt" fun _ i => sWaitSopp 178 (simm i))
  | 179 => some (bodyForm "s_wait_tensorcnt" fun _ i => sWaitSopp 179 (simm i))
  | 181 => some (bodyForm "s_version" fun _ _ => emptyBody)
  | 185 => some (fullForm "s_getreg_b32" fun c i s => sGetregB32Sopk c (simm i) (opnd i.dsts 0) s)
  | 186 => some (fullForm "s_setreg_b32" fun c i s =>
      sSetreg .setreg c (opnd i.dsts 0).ev (opnd i.srcs 0) s)
  | 187 => some (fullForm "s_setreg_imm32_b32" fun c i s =>
      sSetreg .setregImm32 c (opnd i.dsts 0).ev (opnd i.srcs 0) s)
  | 188 => some (bodyForm "s_call_i64" fun c i => sCallI64Sopk c (opnd i.dsts 0) (simm i) (size i))
  | 283 => some (bodyForm "s_dcache_inv" (fun _ _ => sDcacheInvSmem) (isSalu := false))
  | 1280 => some (bodyForm "ds_nop" (fun _ _ => emptyBody) (isSalu := false))
  | 1559 => some (bodyForm "global_inv" (fun _ i => globalInvVglobal i.words) (isSalu := false))
  | 1588 => some (bodyForm "global_wbinv" (fun _ _ => emptyBody) (isSalu := false))
  | _ => none

/-- The hand-written class ids. -/
def handClasses : List Nat :=
  [7, 62, 63, 64, 65, 66, 67, 73, 75, 138, 139, 142, 143, 144, 145, 146, 151, 152, 153, 154, 155,
   156, 157, 158, 159, 160, 161, 162, 163, 164, 169, 171, 172, 174, 175, 176, 177, 178, 179, 181,
   185, 186, 187, 188, 283, 1280, 1559, 1588]

/-- The form of a generated `noop` class. -/
def genForm (e : Nat × String × Bool × Body) : Form :=
  bodyForm e.2.1 (fun _ _ => e.2.2.2) e.2.2.1

/-- The forms of this family, by cdna5 class id (the position of the class's callback in the
cdna5 dispatch table): the hand forms, then the generated ones.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:55 @ e74d2436 -/
def table (k : Nat) : Option Form :=
  match hand k with
  | some f => some f
  | none => (Gen.Cdna5.Sctrl.forms.find? (·.1 == k)).map genForm

/-- The class ids `table` covers. -/
def classes : List Nat := handClasses ++ Gen.Cdna5.Sctrl.forms.map (·.1)

end RjIsa.Exec.Families.Cdna5.Sctrl
