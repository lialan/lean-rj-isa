-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.V5.Common

/-!
# V5 case studies: the instructions

The decoded instructions of the V5 regions (gfx950 encodings, operands as the decoder produces
them) and one issue-step equation each: from a `Ready` state at a window that decodes to the
instruction, the production issue step on plain ALU issues (`WaveAlu.aluMachine`) continues
in `issuePost` with the writes given in closed form. Decoding, the table lookup and the class
body's operands are checked by `rfl`; the bodies by the specs of `RjIsa.Verify.V5` and
`RjIsa.Exec.Salu`.

Class ids: `s_cmp_eq_u32` 60, `s_cmp_lg_u32` 61, `s_cmp_ge_u32` 63, `s_add_i32` 129,
`s_addc_u32` 131, `s_cselect_b32` 137, `s_cselect_b64` 138 (SALU); `v_mov_b32_e32` 265 (pilot);
`v_cndmask_b32_e32` 550, `v_lshrrev_b32_e32` 566, `v_and_b32_e32` 569, `v_or_b32_e32` 570,
`v_xor_b32_e32` 571, `v_bfi_b32` 864, `v_bitop3_b32` 924 (VINT).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.V5

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Verify.V5
open RjIsa.Logic.WaveAlu

/-! ## Forms -/

/-- The SALU family's form of a generated entry. -/
abbrev salu (k : Nat) (name : String) (sp : Exec.Salu.Spec) (ops : List Exec.Salu.Slot) :
    Cdna4.Form :=
  Families.Salu.genForm ⟨k, name, sp, ops⟩

/-- The production form of a VINT class: its descriptor's form with the class's DPP/SDWA
modifier path joined. -/
abbrev vint (k : Nat) (sp : Vint.Spec) : Cdna4.Form :=
  Families.DppSdwa.compose k (Hand.Cdna4.Vint.specForm sp)

theorem forms_vint {k : Nat} {sp : Vint.Spec} (hk : k ∈ Families.Vint.classes)
    (h : Families.Vint.table k = some (Hand.Cdna4.Vint.specForm sp)) :
    Table.forms k = some (vint k sp) := by
  rw [Vint.table_forms_vint hk, h]
  rfl


/-- A scalar source (`OPR_SSRC`) of `w` bits. -/
def sS (ev : Nat) (w : Nat := 32) : Opnd := { type := .ssrc, size := w, ev }
/-- A scalar destination (`OPR_SDST`) of `w` bits. -/
def sD (ev : Nat) (w : Nat := 32) : Opnd := { type := .sdst, size := w, ev }
/-- A VOP2 `src0` of type `t`. -/
def vS0 (ev : Nat) (t : OprType := .src) : Opnd := { type := t, size := 32, ev, role := .src0 }
/-- A VOP2 `vsrc1`. -/
def vV1 (r : Nat) : Opnd := { type := .vgpr, size := 32, ev := r, role := .src1 }
/-- A VOP3 source of type `t` in role `role`. -/
def v3 (t : OprType) (ev : Nat) (role : VgprMsbRole) : Opnd := { type := t, size := 32, ev, role }
/-- A VGPR destination. -/
def vD (r : Nat) : Opnd := { type := .vgpr, size := 32, ev := r, role := .dst }

theorem vD0 : VDst (vD 0) 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩
theorem vD1 : VDst (vD 1) 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

theorem vs0_v0 : VSrc (vS0 256) 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem vs0_v1 : VSrc (vS0 257) 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem vv1_v0 : VSrc (vV1 0) 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem vv1_v1 : VSrc (vV1 1) 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem vv1_v2 : VSrc (vV1 2) 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem v3_a_v0 : VSrc (v3 .srcNolit 256 .src0) 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem v3_b_v1 : VSrc (v3 .srcSimple 257 .src1) 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem v3_b_v2 : VSrc (v3 .srcSimple 258 .src1) 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem v3_c_v0 : VSrc (v3 .srcSimple 256 .src2) 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem v3_c_v1 : VSrc (v3 .srcSimple 257 .src2) 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Scalar reads -/

theorem rd_sgpr (s : WaveState cfg) (k : Nat) (hk : k ≤ 3) :
    (readScalar32P cfg (sS k)).run (readLoc s) = (s.readCell (.sgpr k), []) := by
  have h : (readScalar32P cfg (sS k)).run (readLoc s) =
      ((readLoc s (.cell (.sgpr k))).setWidth 32, []) := by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  rw [h, readLoc_cell, setWidth_64_32]

theorem rd_lane_s0 (s : WaveState cfg) (l : Nat) :
    (readLane32P cfg (vS0 0) l).run (readLoc s) = (s.readCell (.sgpr 0), []) := by
  have h : (readLane32P cfg (vS0 0) l).run (readLoc s) =
      ((readLoc s (.cell (.sgpr 0))).setWidth 32, []) := rfl
  rw [h, readLoc_cell, setWidth_64_32]



/-! ## SALU instructions -/

/-- `s_cmp_eq_u32 s0, 0`. -/
def iCmpEq : Decode.DecodedInst := { cls := 60, words := #[0xbf068000#32] }
/-- `s_cmp_lg_u32 s0, 0`. -/
def iCmpLg : Decode.DecodedInst := { cls := 61, words := #[0xbf078000#32] }
/-- `s_cmp_ge_u32 s0, s1`. -/
def iCmpGe : Decode.DecodedInst := { cls := 63, words := #[0xbf090100#32] }
/-- `s_cselect_b32 s0, -1, 0`. -/
def iSelM1 : Decode.DecodedInst := { cls := 137, words := #[0x850080c1#32] }
/-- `s_cselect_b32 s0, 1, 0`. -/
def iSel1 : Decode.DecodedInst := { cls := 137, words := #[0x85008081#32] }
/-- `s_cselect_b32 s0, s3, s2`. -/
def iSelS3S2 : Decode.DecodedInst := { cls := 137, words := #[0x85000203#32] }
/-- `s_cselect_b64 vcc, -1, 0`. -/
def iSelVcc : Decode.DecodedInst := { cls := 138, words := #[0x85ea80c1#32] }
/-- `s_add_i32 s3, s2, 1`. -/
def iAddI : Decode.DecodedInst := { cls := 129, words := #[0x81038102#32] }
/-- `s_addc_u32 s0, s2, 0`. -/
def iAddc : Decode.DecodedInst := { cls := 131, words := #[0x82008002#32] }

open Gen.Cdna4.Salu in
/-- `s_cmp_eq_u32`. -/
abbrev fCmpEq : Cdna4.Form := salu 60 "s_cmp_eq_u32" sCmpEqU32Sopc [.src 0, .src 1]
open Gen.Cdna4.Salu in
/-- `s_cmp_lg_u32`. -/
abbrev fCmpLg : Cdna4.Form := salu 61 "s_cmp_lg_u32" sCmpLgU32Sopc [.src 0, .src 1]
open Gen.Cdna4.Salu in
/-- `s_cmp_ge_u32`. -/
abbrev fCmpGe : Cdna4.Form := salu 63 "s_cmp_ge_u32" sCmpGeU32Sopc [.src 0, .src 1]
open Gen.Cdna4.Salu in
/-- `s_cselect_b32`. -/
abbrev fSel : Cdna4.Form := salu 137 "s_cselect_b32" sCselectB32Sop2 [.src 0, .src 1, .dst 0]
open Gen.Cdna4.Salu in
/-- `s_cselect_b64`. -/
abbrev fSel64 : Cdna4.Form := salu 138 "s_cselect_b64" sCselectB64Sop2 [.src 0, .src 1, .dst 0]
open Gen.Cdna4.Salu in
/-- `s_add_i32`. -/
abbrev fAddI : Cdna4.Form := salu 129 "s_add_i32" sAddI32Sop2 [.src 0, .src 1, .dst 0]
open Gen.Cdna4.Salu in
/-- `s_addc_u32`. -/
abbrev fAddc : Cdna4.Form := salu 131 "s_addc_u32" sAddcU32Sop2 [.src 0, .src 1, .dst 0]

theorem forms_cmpEq : Table.forms 60 = some fCmpEq := Salu.forms_of_salu (by rfl)
theorem forms_cmpLg : Table.forms 61 = some fCmpLg := Salu.forms_of_salu (by rfl)
theorem forms_cmpGe : Table.forms 63 = some fCmpGe := Salu.forms_of_salu (by rfl)
theorem forms_sel : Table.forms 137 = some fSel := Salu.forms_of_salu (by rfl)
theorem forms_sel64 : Table.forms 138 = some fSel64 := Salu.forms_of_salu (by rfl)
theorem forms_addI : Table.forms 129 = some fAddI := Salu.forms_of_salu (by rfl)
theorem forms_addc : Table.forms 131 = some fAddc := Salu.forms_of_salu (by rfl)

open Gen.Cdna4.Salu in
theorem cb_cmpEq : fCmpEq.callback cfg iCmpEq =
    Glue.Salu.run cfg sCmpEqU32Sopc [sS 0, sS 128] := by rfl
open Gen.Cdna4.Salu in
theorem cb_cmpLg : fCmpLg.callback cfg iCmpLg =
    Glue.Salu.run cfg sCmpLgU32Sopc [sS 0, sS 128] := by rfl
open Gen.Cdna4.Salu in
theorem cb_cmpGe : fCmpGe.callback cfg iCmpGe =
    Glue.Salu.run cfg sCmpGeU32Sopc [sS 0, sS 1] := by rfl
open Gen.Cdna4.Salu in
theorem cb_selM1 : fSel.callback cfg iSelM1 =
    Glue.Salu.run cfg sCselectB32Sop2 [sS 193, sS 128, sD 0] := by rfl
open Gen.Cdna4.Salu in
theorem cb_sel1 : fSel.callback cfg iSel1 =
    Glue.Salu.run cfg sCselectB32Sop2 [sS 129, sS 128, sD 0] := by rfl
open Gen.Cdna4.Salu in
theorem cb_selS3S2 : fSel.callback cfg iSelS3S2 =
    Glue.Salu.run cfg sCselectB32Sop2 [sS 3, sS 2, sD 0] := by rfl
open Gen.Cdna4.Salu in
theorem cb_selVcc : fSel64.callback cfg iSelVcc =
    Glue.Salu.run cfg sCselectB64Sop2 [sS 193 64, sS 128 64, sD 106 64] := by rfl
open Gen.Cdna4.Salu in
theorem cb_addI : fAddI.callback cfg iAddI =
    Glue.Salu.run cfg sAddI32Sop2 [sS 2, sS 129, sD 3] := by rfl
open Gen.Cdna4.Salu in
theorem cb_addc : fAddc.callback cfg iAddc =
    Glue.Salu.run cfg sAddcU32Sop2 [sS 2, sS 128, sD 0] := by rfl

/-- The first destination of each SALU instruction is no TTMP selector. -/
abbrev NoTtmp (i : Decode.DecodedInst) : Prop :=
  ((dstOperandsMeta i).head?.map fun d =>
    decide (Sel.ttmpFirst ≤ d.ev ∧ d.ev ≤ Sel.ttmpLast)).getD false = false

theorem nt_cmpEq : NoTtmp iCmpEq := by rfl
theorem nt_cmpLg : NoTtmp iCmpLg := by rfl
theorem nt_cmpGe : NoTtmp iCmpGe := by rfl
theorem nt_selM1 : NoTtmp iSelM1 := by rfl
theorem nt_sel1 : NoTtmp iSel1 := by rfl
theorem nt_selS3S2 : NoTtmp iSelS3S2 := by rfl
theorem nt_selVcc : NoTtmp iSelVcc := by rfl
theorem nt_addI : NoTtmp iAddI := by rfl
theorem nt_addc : NoTtmp iAddc := by rfl

theorem wr_sgpr (g : Loc → BitVec 64) (k : Nat) (hk : k ≤ 3) (v : BitVec 32) :
    (writeScalar32P cfg (sD k) v).run g = [.word (.sgpr k) v] := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem wr_vcc (g : Loc → BitVec 64) (v : BitVec 64) :
    (writeScalar64P cfg (sD 106 64) v).run g = setVccRawW cfg v := by rfl

section Salu

variable {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}

theorem step_cmpEq (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iCmpEq, 1)) :
    (aluMachine cfg).step b code s =
      .next (issuePost s (.clearError :: writeSccW (s.readCell (.sgpr 0) == 0)) 1) :=
  step_salu hr hfetch hd forms_cmpEq rfl rfl rfl nt_cmpEq
    (by rw [cb_cmpEq]; exact sCmpEqU32_spec _ _ _ (rd_sgpr s 0 (by decide)) (b := 0) rfl)
    (by simp [failed, writeSccW, Write.isError]) (dataW_scc _)

theorem step_cmpLg (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iCmpLg, 1)) :
    (aluMachine cfg).step b code s =
      .next (issuePost s (.clearError :: writeSccW (s.readCell (.sgpr 0) != 0)) 1) :=
  step_salu hr hfetch hd forms_cmpLg rfl rfl rfl nt_cmpLg
    (by rw [cb_cmpLg]; exact sCmpLgU32_spec _ _ _ (rd_sgpr s 0 (by decide)) (b := 0) rfl)
    (by simp [failed, writeSccW, Write.isError]) (dataW_scc _)

theorem step_cmpGe (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iCmpGe, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      writeSccW !(decide (s.readCell (.sgpr 0) < s.readCell (.sgpr 1)))) 1) :=
  step_salu hr hfetch hd forms_cmpGe rfl rfl rfl nt_cmpGe
    (by rw [cb_cmpGe]
        exact sCmpGeU32_spec _ _ _ (rd_sgpr s 0 (by decide)) (rd_sgpr s 1 (by decide)))
    (by simp [failed, writeSccW, Write.isError]) (dataW_scc _)

theorem step_selM1 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iSelM1, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      [.word (.sgpr 0) (if s.readScc then -1 else 0)]) 1) := by
  refine step_salu hr hfetch hd forms_sel rfl rfl rfl nt_selM1 ?_
    (by simp [failed, Write.word, Write.isError]) (dataW_sgpr 0 _)
  rw [cb_selM1, Salu.sCselectB32_spec cfg _ _ _ _ (a := -1) (b := 0) rfl rfl (by simp [failed])
    prologue_pack]
  simp only [ite_self, List.nil_append, sccP_run, wr_sgpr _ 0 (by decide)]

theorem step_sel1 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iSel1, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      [.word (.sgpr 0) (if s.readScc then 1 else 0)]) 1) := by
  refine step_salu hr hfetch hd forms_sel rfl rfl rfl nt_sel1 ?_
    (by simp [failed, Write.word, Write.isError]) (dataW_sgpr 0 _)
  rw [cb_sel1, Salu.sCselectB32_spec cfg _ _ _ _ (a := 1) (b := 0) rfl rfl (by simp [failed])
    prologue_pack]
  simp only [ite_self, List.nil_append, sccP_run, wr_sgpr _ 0 (by decide)]

theorem step_selS3S2 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iSelS3S2, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      [.word (.sgpr 0) (if s.readScc then s.readCell (.sgpr 3) else s.readCell (.sgpr 2))]) 1) := by
  refine step_salu hr hfetch hd forms_sel rfl rfl rfl nt_selS3S2 ?_
    (by simp [failed, Write.word, Write.isError]) (dataW_sgpr 0 _)
  rw [cb_selS3S2, Salu.sCselectB32_spec cfg _ _ _ _ (rd_sgpr s 3 (by decide))
    (rd_sgpr s 2 (by decide)) (by simp [failed]) prologue_pack]
  simp only [ite_self, List.nil_append, sccP_run, wr_sgpr _ 0 (by decide)]

theorem step_selVcc (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iSelVcc, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      setVccRawW cfg (if s.readScc then -1 else 0)) 1) := by
  refine step_salu hr hfetch hd forms_sel64 rfl rfl rfl nt_selVcc ?_
    (by simp [failed, setVccRawW, Write.word, Write.isError]) (dataW_vcc _)
  rw [cb_selVcc, sCselectB64_spec _ _ _ _ (a := -1) (b := 0) rfl rfl, sccP_run, wr_vcc]

theorem step_addI (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iAddI, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      ([.word (.sgpr 3) (s.readCell (.sgpr 2) + 1)] ++
        writeSccW ((RjArith.Scalar.addCoI32 (s.readCell (.sgpr 2)) 1).2 != 0#32))) 1) :=
  step_salu hr hfetch hd forms_addI rfl rfl rfl nt_addI
    (by rw [cb_addI, sAddI32_spec _ _ _ _ (rd_sgpr s 2 (by decide)) (b := 1) rfl,
          wr_sgpr _ 3 (by decide)])
    (by simp [failed, writeSccW, Write.word, Write.isError])
    (DataW.append (dataW_sgpr 3 _) (dataW_scc _))

theorem step_addc (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iAddc, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      ([.word (.sgpr 0) (s.readCell (.sgpr 2) + 0 + (if s.readScc then 1 else 0))] ++
        writeSccW (decide ((s.readCell (.sgpr 2)).toNat + (0 : BitVec 32).toNat +
          s.readScc.toNat ≥ 2 ^ 32)))) 1) :=
  step_salu hr hfetch hd forms_addc rfl rfl rfl nt_addc
    (by rw [cb_addc, Salu.sAddcU32_spec cfg _ _ _ _ (rd_sgpr s 2 (by decide)) (b := 0) rfl
          (by simp [failed]) prologue_zero, wr_sgpr _ 0 (by decide), sccP_run]
        rfl)
    (by simp [failed, writeSccW, Write.word, Write.isError])
    (DataW.append (dataW_sgpr 0 _) (dataW_scc _))

end Salu

/-! ## VALU instructions -/

/-- `v_or_b32_e32 v0, s0, v0`. -/
def iOrS0 : Decode.DecodedInst := { cls := 570, words := #[0x28000000#32] }
/-- `v_and_b32_e32 v0, s0, v0`. -/
def iAndS0 : Decode.DecodedInst := { cls := 569, words := #[0x26000000#32] }
/-- `v_lshrrev_b32_e32 v0, 31, v0`. -/
def iLshr31 : Decode.DecodedInst := { cls := 566, words := #[0x2000009f#32] }
/-- `v_cndmask_b32_e32 v0, -1, v0, vcc`. -/
def iCndM1 : Decode.DecodedInst := { cls := 550, words := #[0x000000c1#32] }
/-- `v_cndmask_b32_e32 v0, 0, v0, vcc`. -/
def iCnd0 : Decode.DecodedInst := { cls := 550, words := #[0x00000080#32] }
/-- `v_xor_b32_e32 v1, v0, v1`. -/
def iXor101 : Decode.DecodedInst := { cls := 571, words := #[0x2a020300#32] }
/-- `v_xor_b32_e32 v0, v0, v2`. -/
def iXor002 : Decode.DecodedInst := { cls := 571, words := #[0x2a000500#32] }
/-- `v_or_b32_e32 v0, v1, v0`. -/
def iOr010 : Decode.DecodedInst := { cls := 570, words := #[0x28000101#32] }
/-- `v_bitop3_b32 v0, v0, v2, v1 bitop3:0x7e`. -/
def iB3x7e : Decode.DecodedInst := { cls := 924, words := #[0xd2340700#32, 0xcc060500#32] }
/-- `v_bitop3_b32 v0, v0, v1, v0 bitop3:0xc`. -/
def iB3x0c : Decode.DecodedInst := { cls := 924, words := #[0xd2340100#32, 0x84020300#32] }
/-- `v_bfi_b32 v0, v0, 0, v1`. -/
def iBfi : Decode.DecodedInst := { cls := 864, words := #[0xd1ca0000#32, 0x04050100#32] }

open Gen.Cdna4.VintAlu in
theorem forms_570 : Table.forms 570 = some (vint 570 c570) := forms_vint (by decide) rfl
open Gen.Cdna4.VintAlu in
theorem forms_569 : Table.forms 569 = some (vint 569 c569) := forms_vint (by decide) rfl
open Gen.Cdna4.VintAlu in
theorem forms_566 : Table.forms 566 = some (vint 566 c566) := forms_vint (by decide) rfl
open Gen.Cdna4.VintAlu in
theorem forms_550 : Table.forms 550 = some (vint 550 c550) := forms_vint (by decide) rfl
open Gen.Cdna4.VintAlu in
theorem forms_571 : Table.forms 571 = some (vint 571 c571) := forms_vint (by decide) rfl
open Gen.Cdna4.VintAlu in
theorem forms_924 : Table.forms 924 = some (vint 924 c924) := forms_vint (by decide) rfl
open Gen.Cdna4.VintAlu in
theorem forms_864 : Table.forms 864 = some (vint 864 c864) := forms_vint (by decide) rfl

open Gen.Cdna4.VintAlu in
theorem cb_orS0 : (vint 570 c570).callback cfg iOrS0 =
    Glue.executeBinary32 cfg "rj_arith_v_or_b32_w64" RjArith.Api.rj_arith_v_or_b32_w64
      cfg.arithmeticFlags 0 (vD 0) (vS0 0) (vV1 0) := by rfl
open Gen.Cdna4.VintAlu in
theorem cb_andS0 : (vint 569 c569).callback cfg iAndS0 =
    Glue.executeBinary32 cfg "rj_arith_v_and_b32_w64" RjArith.Api.rj_arith_v_and_b32_w64
      cfg.arithmeticFlags 0 (vD 0) (vS0 0) (vV1 0) := by rfl
open Gen.Cdna4.VintAlu in
theorem cb_lshr31 : (vint 566 c566).callback cfg iLshr31 =
    Glue.executeBinary32 cfg "rj_arith_v_lshrrev_b32_w64" RjArith.Api.rj_arith_v_lshrrev_b32_w64
      cfg.arithmeticFlags 0 (vD 0) (vS0 159 .srcNolds) (vV1 0) := by rfl
open Gen.Cdna4.VintAlu in
theorem cb_xor101 : (vint 571 c571).callback cfg iXor101 =
    Glue.executeBinary32 cfg "rj_arith_v_xor_b32_w64" RjArith.Api.rj_arith_v_xor_b32_w64
      cfg.arithmeticFlags 0 (vD 1) (vS0 256) (vV1 1) := by rfl
open Gen.Cdna4.VintAlu in
theorem cb_xor002 : (vint 571 c571).callback cfg iXor002 =
    Glue.executeBinary32 cfg "rj_arith_v_xor_b32_w64" RjArith.Api.rj_arith_v_xor_b32_w64
      cfg.arithmeticFlags 0 (vD 0) (vS0 256) (vV1 2) := by rfl
open Gen.Cdna4.VintAlu in
theorem cb_or010 : (vint 570 c570).callback cfg iOr010 =
    Glue.executeBinary32 cfg "rj_arith_v_or_b32_w64" RjArith.Api.rj_arith_v_or_b32_w64
      cfg.arithmeticFlags 0 (vD 0) (vS0 257) (vV1 0) := by rfl
open Gen.Cdna4.VintAlu in
theorem cb_b3x7e : (vint 924 c924).callback cfg iB3x7e =
    Glue.executeTernary32 cfg "rj_arith_v_bitop3_b32_w64" RjArith.Api.rj_arith_v_bitop3_b32_w64
      cfg.arithmeticFlags 0x7e (vD 0) (v3 .srcNolit 256 .src0) (v3 .srcSimple 258 .src1)
      (v3 .srcSimple 257 .src2) 0xF 0xF 0 := by rfl
open Gen.Cdna4.VintAlu in
theorem cb_b3x0c : (vint 924 c924).callback cfg iB3x0c =
    Glue.executeTernary32 cfg "rj_arith_v_bitop3_b32_w64" RjArith.Api.rj_arith_v_bitop3_b32_w64
      cfg.arithmeticFlags 0x0c (vD 0) (v3 .srcNolit 256 .src0) (v3 .srcSimple 257 .src1)
      (v3 .srcSimple 256 .src2) 0xF 0xF 0 := by rfl
open Gen.Cdna4.VintAlu in
theorem cb_bfi : (vint 864 c864).callback cfg iBfi =
    Glue.executeTernary32 cfg "rj_arith_v_bfi_b32_w64" RjArith.Api.rj_arith_v_bfi_b32_w64
      cfg.arithmeticFlags 0 (vD 0) (v3 .srcNolit 256 .src0) (v3 .srcSimple 128 .src1)
      (v3 .srcSimple 257 .src2) 0xF 0xF 0 := by rfl

/-- The `V_CNDMASK_B32` body on a VCC condition. -/
abbrev cndBody (dst a a' : Opnd) : Body := do
  let exec ← liftRd (execMaskP cfg)
  if exec == 0 then return { writes := [] }
  let (cv, rs) ← liftRd (Hand.Cdna4.Vint.condRead cfg [] [] .vcc)
  Glue.executeConditional cfg "rj_arith_v_cndmask_b32_w64"
    RjArith.Api.rj_arith_v_cndmask_b32_w64 cfg.arithmeticFlags 0 dst a a' cv rs

open Gen.Cdna4.VintAlu in
theorem cb_cndM1 : (vint 550 c550).callback cfg iCndM1 = cndBody (vD 0) (vS0 193) (vV1 0) := by
  rfl
open Gen.Cdna4.VintAlu in
theorem cb_cnd0 : (vint 550 c550).callback cfg iCnd0 = cndBody (vD 0) (vS0 128) (vV1 0) := by
  rfl

theorem ds_orS0 : dstOperandsMeta iOrS0 = [vD 0] := by rfl
theorem ds_andS0 : dstOperandsMeta iAndS0 = [vD 0] := by rfl
theorem ds_lshr31 : dstOperandsMeta iLshr31 = [vD 0] := by rfl
theorem ds_cndM1 : dstOperandsMeta iCndM1 = [vD 0] := by rfl
theorem ds_cnd0 : dstOperandsMeta iCnd0 = [vD 0] := by rfl
theorem ds_xor101 : dstOperandsMeta iXor101 = [vD 1] := by rfl
theorem ds_xor002 : dstOperandsMeta iXor002 = [vD 0] := by rfl
theorem ds_or010 : dstOperandsMeta iOr010 = [vD 0] := by rfl
theorem ds_b3x7e : dstOperandsMeta iB3x7e = [vD 0] := by rfl
theorem ds_b3x0c : dstOperandsMeta iB3x0c = [vD 0] := by rfl
theorem ds_bfi : dstOperandsMeta iBfi = [vD 0] := by rfl

theorem lane_m1 (g : Loc → BitVec 64) (l : Nat) :
    (readLane32P cfg (vS0 193) l).run g = (-1, []) := by
  rfl
theorem lane_0 (g : Loc → BitVec 64) (l : Nat) : (readLane32P cfg (vS0 128) l).run g = (0, []) := by
  rfl
theorem lane_31 (g : Loc → BitVec 64) (l : Nat) :
    (readLane32P cfg (vS0 159 .srcNolds) l).run g = (31, []) := by rfl
theorem lane_v3_0 (g : Loc → BitVec 64) (l : Nat) :
    (readLane32P cfg (v3 .srcSimple 128 .src1) l).run g = (0, []) := by rfl

theorem halfWave_7e (h : Nat) : RjArith.Dpp.halfWaveFlags 0x7e h = 0x7e := by
  unfold RjArith.Dpp.halfWaveFlags; rfl
theorem halfWave_0c (h : Nat) : RjArith.Dpp.halfWaveFlags 0x0c h = 0x0c := by
  unfold RjArith.Dpp.halfWaveFlags; rfl

section Valu

variable {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}

/-- `EXEC & vgpr_write_mask`: the lanes a VALU result is published on. -/
abbrev act (s : WaveState cfg) : BitVec 64 := s.execMask &&& s.vgprWriteMaskView

theorem step_orS0 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iOrS0, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => s.readCell (.sgpr 0) ||| s.readCell (.vgpr 0 l))
        (List.range 64)) 1) :=
  step_binary hr hfetch hd forms_570 rfl rfl _ RjArith.Api.rj_arith_v_or_b32_w64 (vD 0) (vS0 0)
    (vV1 0) cb_orS0 ds_orS0 vD0 _ _ _ (rd_lane_s0 s) (vv1_v0.read hr.2) (or_lanes _ _)

theorem step_andS0 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iAndS0, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => s.readCell (.sgpr 0) &&& s.readCell (.vgpr 0 l))
        (List.range 64)) 1) :=
  step_binary hr hfetch hd forms_569 rfl rfl _ RjArith.Api.rj_arith_v_and_b32_w64 (vD 0) (vS0 0)
    (vV1 0) cb_andS0 ds_andS0 vD0 _ _ _ (rd_lane_s0 s) (vv1_v0.read hr.2) (and_lanes _ _)

theorem step_lshr31 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iLshr31, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => s.readCell (.vgpr 0 l) >>> (31#32 &&& 31))
        (List.range 64)) 1) :=
  step_binary hr hfetch hd forms_566 rfl rfl _ RjArith.Api.rj_arith_v_lshrrev_b32_w64 (vD 0)
    (vS0 159 .srcNolds) (vV1 0) cb_lshr31 ds_lshr31 vD0 (fun _ => 31) _ _ (lane_31 _)
    (vv1_v0.read hr.2) (lshrrev_lanes _ _)

theorem step_cndM1 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iCndM1, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => if s.vccMask.getLsbD l then s.readCell (.vgpr 0 l) else -1)
        (List.range 64)) 1) :=
  step_cndmask hr hfetch hd forms_550 rfl rfl (vD 0) (vS0 193) (vV1 0) cb_cndM1 ds_cndM1 vD0
    (fun _ => -1) _ (lane_m1 _) (vv1_v0.read hr.2)

theorem step_cnd0 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iCnd0, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => if s.vccMask.getLsbD l then s.readCell (.vgpr 0 l) else 0)
        (List.range 64)) 1) :=
  step_cndmask hr hfetch hd forms_550 rfl rfl (vD 0) (vS0 128) (vV1 0) cb_cnd0 ds_cnd0 vD0
    (fun _ => 0) _ (lane_0 _) (vv1_v0.read hr.2)

theorem step_xor101 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iXor101, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 1 (act s) (fun l => s.readCell (.vgpr 0 l) ^^^ s.readCell (.vgpr 1 l))
        (List.range 64)) 1) :=
  step_binary hr hfetch hd forms_571 rfl rfl _ RjArith.Api.rj_arith_v_xor_b32_w64 (vD 1)
    (vS0 256) (vV1 1) cb_xor101 ds_xor101 vD1 _ _ _ (vs0_v0.read hr.2) (vv1_v1.read hr.2)
    (xor_lanes _ _)

theorem step_xor002 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iXor002, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => s.readCell (.vgpr 0 l) ^^^ s.readCell (.vgpr 2 l))
        (List.range 64)) 1) :=
  step_binary hr hfetch hd forms_571 rfl rfl _ RjArith.Api.rj_arith_v_xor_b32_w64 (vD 0)
    (vS0 256) (vV1 2) cb_xor002 ds_xor002 vD0 _ _ _ (vs0_v0.read hr.2) (vv1_v2.read hr.2)
    (xor_lanes _ _)

theorem step_or010 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iOr010, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => s.readCell (.vgpr 1 l) ||| s.readCell (.vgpr 0 l))
        (List.range 64)) 1) :=
  step_binary hr hfetch hd forms_570 rfl rfl _ RjArith.Api.rj_arith_v_or_b32_w64 (vD 0)
    (vS0 257) (vV1 0) cb_or010 ds_or010 vD0 _ _ _ (vs0_v1.read hr.2) (vv1_v0.read hr.2)
    (or_lanes _ _)

theorem step_b3x7e (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iB3x7e, 2)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => RjArith.Int.truthTable (s.readCell (.vgpr 0 l))
        (s.readCell (.vgpr 2 l)) (s.readCell (.vgpr 1 l)) ((0x7e : BitVec 64).setWidth 8))
        (List.range 64)) 2) :=
  step_ternary hr hfetch hd forms_924 rfl rfl _ RjArith.Api.rj_arith_v_bitop3_b32_w64 0x7e (vD 0)
    (v3 .srcNolit 256 .src0) (v3 .srcSimple 258 .src1) (v3 .srcSimple 257 .src2) cb_b3x7e
    ds_b3x7e vD0 _ _ _ _ (v3_a_v0.read hr.2) (v3_b_v2.read hr.2) (v3_c_v1.read hr.2)
    (bitop3_lanes 0x7e (by decide) halfWave_7e (by rfl) _ _ _)

theorem step_b3x0c (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iB3x0c, 2)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => RjArith.Int.truthTable (s.readCell (.vgpr 0 l))
        (s.readCell (.vgpr 1 l)) (s.readCell (.vgpr 0 l)) ((0x0c : BitVec 64).setWidth 8))
        (List.range 64)) 2) :=
  step_ternary hr hfetch hd forms_924 rfl rfl _ RjArith.Api.rj_arith_v_bitop3_b32_w64 0x0c (vD 0)
    (v3 .srcNolit 256 .src0) (v3 .srcSimple 257 .src1) (v3 .srcSimple 256 .src2) cb_b3x0c
    ds_b3x0c vD0 _ _ _ _ (v3_a_v0.read hr.2) (v3_b_v1.read hr.2) (v3_c_v0.read hr.2)
    (bitop3_lanes 0x0c (by decide) halfWave_0c (by rfl) _ _ _)

theorem step_bfi (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iBfi, 2)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => (s.readCell (.vgpr 0 l) &&& 0) |||
        (~~~s.readCell (.vgpr 0 l) &&& s.readCell (.vgpr 1 l))) (List.range 64)) 2) :=
  step_ternary hr hfetch hd forms_864 rfl rfl _ RjArith.Api.rj_arith_v_bfi_b32_w64 0 (vD 0)
    (v3 .srcNolit 256 .src0) (v3 .srcSimple 128 .src1) (v3 .srcSimple 257 .src2) cb_bfi ds_bfi vD0
    _ (fun _ => 0) _ _ (v3_a_v0.read hr.2) (lane_v3_0 _) (v3_c_v1.read hr.2) (bfi_lanes _ _ _)

/-- `v_mov_b32_e32 v0, s0` (the pilot's class 265 form). -/
theorem step_movS0 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (Pilot.iMov, 1)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun _ => s.readCell (.sgpr 0)) (List.range 64)) 1) := by
  rw [Wave.machine_step hfetch]
  obtain ⟨r, hb, hc, hw⟩ := Pilot.body_mov hr.2
  have hw' : r.writes = .clearError :: vWrites 0 (act s) (fun _ => s.readCell (.sgpr 0))
      (List.range 64) := hw
  have hdw := dataW_vWrites 0 (act s) (fun _ => s.readCell (.sgpr 0)) (List.range 64)
  rw [← hw']
  refine issue_alu_step hd (by rfl) Pilot.forms_mov rfl rfl (by simp [hr.1]) hb hc
    ?_ (Pilot.events_mov _ r hb)
    ?_ ?_
  · rw [hw']
    have := failed_vWrites 0 (act s) (fun _ => s.readCell (.sgpr 0)) (List.range 64)
    simpa [failed, Write.isError] using this
  · rw [hw']
    exact noPc hdw
  · rw [hw', post_iss 1 hdw]
    exact hr.3

end Valu

end RjIsa.Logic.Examples.V5
