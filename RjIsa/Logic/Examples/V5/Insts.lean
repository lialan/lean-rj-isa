import RjIsa.Logic.Examples.V5.Common

/-!
# V5 case studies: the instructions

The decoded instructions of the V5 regions (gfx950 encodings, operands as the decoder produces
them) and one issue-step equation each: from a `Ready` state at a window that decodes to the
instruction, the production issue step continues in `issuePost` with the writes given in closed
form. Decoding, the table lookup and the class body's operands are checked by `rfl`; the bodies
by the specs of `RjIsa.Verify.V5` and `RjIsa.Exec.Salu`.

Class ids: `s_cmp_eq_u32` 60, `s_cmp_lg_u32` 61, `s_cmp_ge_u32` 63, `s_add_i32` 129,
`s_addc_u32` 131, `s_cselect_b32` 137, `s_cselect_b64` 138 (SALU); `v_mov_b32_e32` 265 (pilot);
`v_cndmask_b32_e32` 550, `v_lshrrev_b32_e32` 566, `v_and_b32_e32` 569, `v_or_b32_e32` 570,
`v_xor_b32_e32` 571, `v_bfi_b32` 864, `v_bitop3_b32` 924 (VINT).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.V5

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Verify.V5

/-! ## Forms and operands -/

/-- A placeholder form (never selected: every class below has one). -/
def fNone : Cdna4.Form :=
  { name := "", isValu := false, isSalu := false, vskip := false, body := fun _ _ _ _ => done [] }

/-- The SALU family's form of class `k`. -/
def fSalu (k : Nat) : Cdna4.Form := (Families.Salu.table k).getD fNone

/-- The VINT family's form of class `k`. -/
def fVint (k : Nat) : Cdna4.Form := (Families.Vint.table k).getD fNone

theorem forms_salu {k : Nat} (h : Families.Salu.table k = some (fSalu k)) :
    Table.forms k = some (fSalu k) := Salu.forms_of_salu h

theorem forms_vint {k : Nat} (hk : k ∈ Families.Vint.classes)
    (h : Families.Vint.table k = some (fVint k)) : Table.forms k = some (fVint k) := by
  rw [Vint.table_forms_vint hk, h]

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

theorem vs0_v0 : VSrc (vS0 256) 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem vs0_v1 : VSrc (vS0 257) 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem vv1_v0 : VSrc (vV1 0) 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem vv1_v1 : VSrc (vV1 1) 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem vv1_v2 : VSrc (vV1 2) 2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem v3_a_v0 : VSrc (v3 .srcNolit 256 .src0) 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem v3_b_v1 : VSrc (v3 .srcSimple 257 .src1) 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem v3_b_v2 : VSrc (v3 .srcSimple 258 .src1) 2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem v3_c_v0 : VSrc (v3 .srcSimple 256 .src2) 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem v3_c_v1 : VSrc (v3 .srcSimple 257 .src2) 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩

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

section Salu

variable {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}

theorem step_cmpEq (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iCmpEq, 1)) :
    (machine cfg).step b code s =
      .next (issuePost s (.clearError :: writeSccW (s.readCell (.sgpr 0) == 0)) 1) := by
  refine step_salu hfetch hd (forms_salu (k := 60) rfl) rfl rfl rfl rfl ?_
    (by simp [failed, writeSccW, Write.isError])
  have hcb : (fSalu 60).callback cfg iCmpEq =
      Glue.Salu.run cfg Gen.Cdna4.Salu.sCmpEqU32Sopc [sS 0, sS 128] := by rfl
  rw [hcb]
  exact sCmpEqU32_spec _ _ _ (rd_sgpr s 0 (by decide)) (b := 0) rfl

theorem step_cmpLg (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iCmpLg, 1)) :
    (machine cfg).step b code s =
      .next (issuePost s (.clearError :: writeSccW (s.readCell (.sgpr 0) != 0)) 1) := by
  refine step_salu hfetch hd (forms_salu (k := 61) rfl) rfl rfl rfl rfl ?_
    (by simp [failed, writeSccW, Write.isError])
  have hcb : (fSalu 61).callback cfg iCmpLg =
      Glue.Salu.run cfg Gen.Cdna4.Salu.sCmpLgU32Sopc [sS 0, sS 128] := by rfl
  rw [hcb]
  exact sCmpLgU32_spec _ _ _ (rd_sgpr s 0 (by decide)) (b := 0) rfl

theorem step_cmpGe (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iCmpGe, 1)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      writeSccW !(decide (s.readCell (.sgpr 0) < s.readCell (.sgpr 1)))) 1) := by
  refine step_salu hfetch hd (forms_salu (k := 63) rfl) rfl rfl rfl rfl ?_
    (by simp [failed, writeSccW, Write.isError])
  have hcb : (fSalu 63).callback cfg iCmpGe =
      Glue.Salu.run cfg Gen.Cdna4.Salu.sCmpGeU32Sopc [sS 0, sS 1] := by rfl
  rw [hcb]
  exact sCmpGeU32_spec _ _ _ (rd_sgpr s 0 (by decide)) (rd_sgpr s 1 (by decide))

theorem wr_sgpr (g : Loc → BitVec 64) (k : Nat) (hk : k ≤ 3) (v : BitVec 32) :
    (writeScalar32P cfg (sD k) v).run g = [.word (.sgpr k) v] := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl

theorem step_selM1 (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iSelM1, 1)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      [.word (.sgpr 0) (if s.readScc then -1 else 0)]) 1) := by
  refine step_salu hfetch hd (forms_salu (k := 137) rfl) rfl rfl rfl rfl ?_
    (by simp [failed, Write.word, Write.isError])
  have hcb : (fSalu 137).callback cfg iSelM1 =
      Glue.Salu.run cfg Gen.Cdna4.Salu.sCselectB32Sop2 [sS 193, sS 128, sD 0] := by rfl
  rw [hcb, Salu.sCselectB32_spec cfg _ _ _ _ (a := -1) (b := 0) rfl rfl (by simp [failed])
    prologue_pack]
  simp only [ite_self, List.nil_append, sccP_run, wr_sgpr _ 0 (by decide)]

theorem step_sel1 (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iSel1, 1)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      [.word (.sgpr 0) (if s.readScc then 1 else 0)]) 1) := by
  refine step_salu hfetch hd (forms_salu (k := 137) rfl) rfl rfl rfl rfl ?_
    (by simp [failed, Write.word, Write.isError])
  have hcb : (fSalu 137).callback cfg iSel1 =
      Glue.Salu.run cfg Gen.Cdna4.Salu.sCselectB32Sop2 [sS 129, sS 128, sD 0] := by rfl
  rw [hcb, Salu.sCselectB32_spec cfg _ _ _ _ (a := 1) (b := 0) rfl rfl (by simp [failed])
    prologue_pack]
  simp only [ite_self, List.nil_append, sccP_run, wr_sgpr _ 0 (by decide)]

theorem step_selS3S2 (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iSelS3S2, 1)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      [.word (.sgpr 0) (if s.readScc then s.readCell (.sgpr 3) else s.readCell (.sgpr 2))]) 1) := by
  refine step_salu hfetch hd (forms_salu (k := 137) rfl) rfl rfl rfl rfl ?_
    (by simp [failed, Write.word, Write.isError])
  have hcb : (fSalu 137).callback cfg iSelS3S2 =
      Glue.Salu.run cfg Gen.Cdna4.Salu.sCselectB32Sop2 [sS 3, sS 2, sD 0] := by rfl
  rw [hcb, Salu.sCselectB32_spec cfg _ _ _ _ (rd_sgpr s 3 (by decide)) (rd_sgpr s 2 (by decide))
    (by simp [failed]) prologue_pack]
  simp only [ite_self, List.nil_append, sccP_run, wr_sgpr _ 0 (by decide)]

theorem step_selVcc (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iSelVcc, 1)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      setVccRawW cfg (if s.readScc then -1 else 0)) 1) := by
  refine step_salu hfetch hd (forms_salu (k := 138) rfl) rfl rfl rfl rfl ?_
    (by simp [failed, setVccRawW, Write.word, Write.isError])
  have hcb : (fSalu 138).callback cfg iSelVcc =
      Glue.Salu.run cfg Gen.Cdna4.Salu.sCselectB64Sop2 [sS 193 64, sS 128 64, sD 106 64] := by rfl
  rw [hcb, sCselectB64_spec _ _ _ _ (a := -1) (b := 0) rfl rfl, sccP_run]
  rfl

theorem step_addI (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iAddI, 1)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      ([.word (.sgpr 3) (s.readCell (.sgpr 2) + 1)] ++
        writeSccW ((RjArith.Scalar.addCoI32 (s.readCell (.sgpr 2)) 1).2 != 0#32))) 1) := by
  refine step_salu hfetch hd (forms_salu (k := 129) rfl) rfl rfl rfl rfl ?_
    (by simp [failed, writeSccW, Write.word, Write.isError])
  have hcb : (fSalu 129).callback cfg iAddI =
      Glue.Salu.run cfg Gen.Cdna4.Salu.sAddI32Sop2 [sS 2, sS 129, sD 3] := by rfl
  rw [hcb, sAddI32_spec _ _ _ _ (rd_sgpr s 2 (by decide)) (b := 1) rfl, wr_sgpr _ 3 (by decide)]

theorem step_addc (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iAddc, 1)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      ([.word (.sgpr 0) (s.readCell (.sgpr 2) + 0 + (if s.readScc then 1 else 0))] ++
        writeSccW (decide ((s.readCell (.sgpr 2)).toNat + (0 : BitVec 32).toNat +
          s.readScc.toNat ≥ 2 ^ 32)))) 1) := by
  refine step_salu hfetch hd (forms_salu (k := 131) rfl) rfl rfl rfl rfl ?_
    (by simp [failed, writeSccW, Write.word, Write.isError])
  have hcb : (fSalu 131).callback cfg iAddc =
      Glue.Salu.run cfg Gen.Cdna4.Salu.sAddcU32Sop2 [sS 2, sS 128, sD 0] := by rfl
  rw [hcb, Salu.sAddcU32_spec cfg _ _ _ _ (rd_sgpr s 2 (by decide)) (b := 0) rfl
    (by simp [failed]) prologue_zero, wr_sgpr _ 0 (by decide), sccP_run]
  rfl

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

section Valu

variable {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}

/-- `EXEC & vgpr_write_mask`: the lanes a VALU result is published on. -/
abbrev act (s : WaveState cfg) : BitVec 64 := s.execMask &&& s.vgprWriteMaskView

theorem step_orS0 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iOrS0, 1)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => s.readCell (.sgpr 0) ||| s.readCell (.vgpr 0 l))
        (List.range 64)) 1) :=
  step_binary hr hfetch hd (forms_vint (k := 570) (by decide) rfl) rfl rfl _
    RjArith.Api.rj_arith_v_or_b32_w64 (vD 0) (vS0 0) (vV1 0) rfl rfl vD0 _ _ _ (rd_lane_s0 s)
    (vv1_v0.read hr.2) (or_lanes _ _)

theorem step_andS0 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iAndS0, 1)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => s.readCell (.sgpr 0) &&& s.readCell (.vgpr 0 l))
        (List.range 64)) 1) :=
  step_binary hr hfetch hd (forms_vint (k := 569) (by decide) rfl) rfl rfl _
    RjArith.Api.rj_arith_v_and_b32_w64 (vD 0) (vS0 0) (vV1 0) rfl rfl vD0 _ _ _ (rd_lane_s0 s)
    (vv1_v0.read hr.2) (and_lanes _ _)

theorem step_lshr31 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iLshr31, 1)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => s.readCell (.vgpr 0 l) >>> 31) (List.range 64)) 1) := by
  have h := step_binary hr hfetch hd (forms_vint (k := 566) (by decide) rfl) rfl rfl _
    RjArith.Api.rj_arith_v_lshrrev_b32_w64 (vD 0) (vS0 159 .srcNolds) (vV1 0) rfl rfl vD0 _ _ _
    (fun _ => rfl) (vv1_v0.read hr.2) (lshrrev_lanes _ _)
  exact h

theorem step_cndM1 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iCndM1, 1)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => if s.vccMask.getLsbD l then s.readCell (.vgpr 0 l) else -1)
        (List.range 64)) 1) :=
  step_cndmask hr hfetch hd (forms_vint (k := 550) (by decide) rfl) rfl rfl (vD 0) (vS0 193)
    (vV1 0) rfl rfl vD0 _ _ (fun _ => rfl) (vv1_v0.read hr.2)

theorem step_cnd0 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iCnd0, 1)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => if s.vccMask.getLsbD l then s.readCell (.vgpr 0 l) else 0)
        (List.range 64)) 1) :=
  step_cndmask hr hfetch hd (forms_vint (k := 550) (by decide) rfl) rfl rfl (vD 0) (vS0 128)
    (vV1 0) rfl rfl vD0 _ _ (fun _ => rfl) (vv1_v0.read hr.2)

theorem step_xor101 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iXor101, 1)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 1 (act s) (fun l => s.readCell (.vgpr 0 l) ^^^ s.readCell (.vgpr 1 l))
        (List.range 64)) 1) :=
  step_binary hr hfetch hd (forms_vint (k := 571) (by decide) rfl) rfl rfl _
    RjArith.Api.rj_arith_v_xor_b32_w64 (vD 1) (vS0 256) (vV1 1) rfl rfl vD1 _ _ _
    (vs0_v0.read hr.2) (vv1_v1.read hr.2) (xor_lanes _ _)

theorem step_xor002 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iXor002, 1)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => s.readCell (.vgpr 0 l) ^^^ s.readCell (.vgpr 2 l))
        (List.range 64)) 1) :=
  step_binary hr hfetch hd (forms_vint (k := 571) (by decide) rfl) rfl rfl _
    RjArith.Api.rj_arith_v_xor_b32_w64 (vD 0) (vS0 256) (vV1 2) rfl rfl vD0 _ _ _
    (vs0_v0.read hr.2) (vv1_v2.read hr.2) (xor_lanes _ _)

theorem step_or010 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iOr010, 1)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => s.readCell (.vgpr 1 l) ||| s.readCell (.vgpr 0 l))
        (List.range 64)) 1) :=
  step_binary hr hfetch hd (forms_vint (k := 570) (by decide) rfl) rfl rfl _
    RjArith.Api.rj_arith_v_or_b32_w64 (vD 0) (vS0 257) (vV1 0) rfl rfl vD0 _ _ _
    (vs0_v1.read hr.2) (vv1_v0.read hr.2) (or_lanes _ _)

theorem step_b3x7e (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iB3x7e, 2)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => RjArith.Int.truthTable (s.readCell (.vgpr 0 l))
        (s.readCell (.vgpr 2 l)) (s.readCell (.vgpr 1 l)) ((0x7e : BitVec 64).setWidth 8))
        (List.range 64)) 2) :=
  step_ternary hr hfetch hd (forms_vint (k := 924) (by decide) rfl) rfl rfl _
    RjArith.Api.rj_arith_v_bitop3_b32_w64 0x7e (vD 0) (v3 .srcNolit 256 .src0)
    (v3 .srcSimple 258 .src1) (v3 .srcSimple 257 .src2) rfl rfl vD0 _ _ _ _
    (v3_a_v0.read hr.2) (v3_b_v2.read hr.2) (v3_c_v1.read hr.2)
    (bitop3_lanes 0x7e (by decide) (fun _ => rfl) (by rfl) _ _ _)

theorem step_b3x0c (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iB3x0c, 2)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => RjArith.Int.truthTable (s.readCell (.vgpr 0 l))
        (s.readCell (.vgpr 1 l)) (s.readCell (.vgpr 0 l)) ((0x0c : BitVec 64).setWidth 8))
        (List.range 64)) 2) :=
  step_ternary hr hfetch hd (forms_vint (k := 924) (by decide) rfl) rfl rfl _
    RjArith.Api.rj_arith_v_bitop3_b32_w64 0x0c (vD 0) (v3 .srcNolit 256 .src0)
    (v3 .srcSimple 257 .src1) (v3 .srcSimple 256 .src2) rfl rfl vD0 _ _ _ _
    (v3_a_v0.read hr.2) (v3_b_v1.read hr.2) (v3_c_v0.read hr.2)
    (bitop3_lanes 0x0c (by decide) (fun _ => rfl) (by rfl) _ _ _)

theorem step_bfi (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (iBfi, 2)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun l => (s.readCell (.vgpr 0 l) &&& 0) |||
        (~~~s.readCell (.vgpr 0 l) &&& s.readCell (.vgpr 1 l))) (List.range 64)) 2) :=
  step_ternary hr hfetch hd (forms_vint (k := 864) (by decide) rfl) rfl rfl _
    RjArith.Api.rj_arith_v_bfi_b32_w64 0 (vD 0) (v3 .srcNolit 256 .src0)
    (v3 .srcSimple 128 .src1) (v3 .srcSimple 257 .src2) rfl rfl vD0 _ _ _ _
    (v3_a_v0.read hr.2) (fun _ => rfl) (v3_c_v1.read hr.2) (bfi_lanes _ _ _)

/-- `v_mov_b32_e32 v0, s0` (the pilot's class 265 form). -/
theorem step_movS0 (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (Pilot.iMov, 1)) :
    (machine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites 0 (act s) (fun _ => s.readCell (.sgpr 0)) (List.range 64)) 1) := by
  rw [Wave.machine_step hfetch]
  obtain ⟨r, hb, hc, hw⟩ := Pilot.body_mov hr.2
  have hw' : r.writes = .clearError :: vWrites 0 (act s) (fun _ => s.readCell (.sgpr 0))
      (List.range 64) := hw
  rw [← hw']
  refine issue_alu hd Pilot.forms_mov (by simp [hr.1]) hb hc ?_
  rw [hw']
  have := failed_vWrites 0 (act s) (fun _ => s.readCell (.sgpr 0)) (List.range 64)
  simpa [failed, Write.isError] using this

end Valu

end RjIsa.Logic.Examples.V5
