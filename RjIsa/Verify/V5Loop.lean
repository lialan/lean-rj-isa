-- SPDX-License-Identifier: MIT
import RjIsa.Verify.V5Salu

/-!
# V5 glue facts: the counted loop's instructions

Functional specs of the bodies the O2 region `loop_count` runs
(`RjIsa.Logic.Examples.V5.LoopCount`) that the other V5 files do not have, on the CU flags of
`WaveConfig.gfx950Full`:

* `sMovB32_spec`: `s_mov_b32` (class 0) writes its source to `sdst`;
* `sSubU32_spec`: `s_sub_u32` (class 128) writes `a - b` to `sdst` and the borrow to SCC;
* `add_lanes`: `V_ADD_NC_U32` Wave64 without modifiers (the mirror of `v_add_u32_e32`, class 602)
  is the wrapping sum on every active lane. `addLane_u32` is the per-lane fact without CLAMP,
  proved on `toNat` (no `bv_decide`, unlike `RjArith.Int.Add.lane_wrap`).
-/

namespace RjIsa.Verify.V5

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Salu Gen.Cdna4.Salu

/-! ## SALU -/

/-- `s_mov_b32` (class 0) on a source read without reports: `sdst` receives it. -/
theorem sMovB32_spec (ssrc0 sdst : Opnd) (g : Loc → BitVec 64) {a : BitVec 32}
    (ha : (readScalar32P cfg ssrc0).run g = (a, [])) :
    (ExceptT.run (Glue.Salu.run cfg sMovB32Sop1 [ssrc0, sdst])).run g =
      .ok { writes := (writeScalar32P cfg sdst a).run g } := by
  have ha32 : a.toNat % 4294967296 = a.toNat := Nat.mod_eq_of_lt (by simpa using a.isLt)
  have hr : (Glue.Salu.readIns cfg [ssrc0, sdst] sMovB32Sop1.ins).run g =
      ([BitVec.ofNat 64 a.toNat, 0], []) := by
    simp [sMovB32Sop1, Glue.Salu.readIns, Glue.Salu.readIn, Rd.run_bind, opAt, ha, ha32]
  rw [run_ok_out cfg _ _ g (by rfl) hr rfl (out := RjArith.Scalar.out [.mask "d" a])]
  · simp [sMovB32Sop1, Glue.Salu.writeOuts, Glue.Salu.writeOut, Rd.run_bind, opAt, outVal,
      outNat?, RjArith.Scalar.out, RjArith.Output.mask]
  · have hfr : frameOf cfg.arithmeticFlags sMovB32Sop1 [BitVec.ofNat 64 a.toNat, 0] =
        .complete cfg.arithmeticFlags (some 0) none
          [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord a)] := by
      simp [frameOf, sMovB32Sop1, argNat, val, RjArith.Operand.ofWord, ha32]
    rw [hfr]
    simp only [sMovB32Sop1, RjArith.Api.rj_arith_s_mov_b32_eq, prologue_zero]
    rfl

/-- `s_sub_u32` (class 128) on sources read without reports: `sdst` receives `a - b`, SCC the
borrow. -/
theorem sSubU32_spec (ssrc0 ssrc1 sdst : Opnd) (g : Loc → BitVec 64) {a b : BitVec 32}
    (ha : (readScalar32P cfg ssrc0).run g = (a, []))
    (hb : (readScalar32P cfg ssrc1).run g = (b, [])) :
    (ExceptT.run (Glue.Salu.run cfg sSubU32Sop2 [ssrc0, ssrc1, sdst])).run g =
      .ok { writes := (writeScalar32P cfg sdst (a - b)).run g ++
        writeSccW ((RjArith.Scalar.subCoU32 a b).2 != 0#32) } := by
  have ha32 : a.toNat % 4294967296 = a.toNat := Nat.mod_eq_of_lt (by simpa using a.isLt)
  have hb32 : b.toNat % 4294967296 = b.toNat := Nat.mod_eq_of_lt (by simpa using b.isLt)
  have hr : (Glue.Salu.readIns cfg [ssrc0, ssrc1, sdst] sSubU32Sop2.ins).run g =
      ([BitVec.ofNat 64 a.toNat, BitVec.ofNat 64 b.toNat, 0, 0], []) := by
    simp [sSubU32Sop2, Glue.Salu.readIns, Glue.Salu.readIn, Rd.run_bind, opAt, ha, hb, ha32, hb32]
  rw [run_ok_out cfg _ _ g (by rfl) hr rfl (out := RjArith.Scalar.out
      [.mask "d" (RjArith.Scalar.subCoU32 a b).1, .mask "scc" (RjArith.Scalar.subCoU32 a b).2])]
  · simp [sSubU32Sop2, Glue.Salu.writeOuts, Glue.Salu.writeOut, Rd.run_bind, opAt, outVal,
      outNat?, RjArith.Scalar.out, RjArith.Output.mask, setWidth64_ne]
    rfl
  · have hfr : frameOf cfg.arithmeticFlags sSubU32Sop2
        [BitVec.ofNat 64 a.toNat, BitVec.ofNat 64 b.toNat, 0, 0] =
        .complete cfg.arithmeticFlags (some 0) none
          [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord a), ("b", .ofWord b),
           ("scc", .ofWord (0 : BitVec 32))] := by
      simp [frameOf, sSubU32Sop2, argNat, val, RjArith.Operand.ofWord, ha32, hb32]
    rw [hfr]
    simp only [sSubU32Sop2, RjArith.Api.rj_arith_s_sub_u32_eq, prologue_zero]
    rfl

/-! ## `V_ADD_NC_U32` -/

section Add

open RjArith

/-- One lane of the unsigned add without CLAMP: the wrapping sum. -/
theorem addLane_u32 (a b c : BitVec 32) : Int.Add.lane .add false false a b c = a + b := by
  apply BitVec.eq_of_toNat_eq
  have ha := a.isLt
  have hb := b.isLt
  simp only [Int.Add.lane, Int.Add.value, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_setWidth,
    BitVec.toNat_add]
  omega

/-- `arithmetic<add, unsigned>` on one Wave32 without modifiers: the wrapping sum on `exec`. -/
theorem addArith_lift (flags : BitVec 64) (exec : BitVec 32) (d a b c : Vgpr 32)
    (hv : validate flags 0 = .ok ()) :
    Int.Add.arithmetic .add false flags 0 exec d a b c =
      .ok (Vgpr.mapExec exec d fun i => a[i] + b[i]) := by
  unfold Int.Add.arithmetic
  dsimp only
  rw [Dpp.dispatch_noDpp _ _ _ _ (by decide)]
  have h0 : (0 : BitVec 64) &&& ~~~aluClamp = 0 := zero_and64 _
  have hc : ((0 : BitVec 64) &&& aluClamp != 0) = false := by rw [zero_and64]; rfl
  simp only [h0, hv, hc, addLane_u32]
  by_cases he : exec = 0
  · subst he
    rw [Vgpr.mapExec_zero]
    rfl
  · simp only [he, beq_iff_eq]
    rfl

/-- `arithmetic_wave64<add, unsigned>` without modifiers: the EXEC lifting of the wrapping sum. -/
theorem addWave64_lift (flags exec : BitVec 64) (d a b : Vgpr 64)
    (hv : validate flags 0 = .ok ()) :
    Int.Add.binaryWave64 .add false flags 0 exec d a b =
      .ok (Vgpr.mapExec exec d fun i => a.lane i.val + b.lane i.val) := by
  unfold Int.Add.binaryWave64 Int.Add.arithmeticWave64
  exact wave64Halves_lift exec 0 d (fun l => a.lane l + b.lane l) _
    (fun h => Exec.halfWaveFlags_zero h) fun h e _ => by
      rw [addArith_lift _ _ _ _ _ _ hv]
      simp only [half_getElem]

theorem add_frame (flags mods exec : BitVec 64) (a b : Vgpr 64) :
    Api.rj_arith_v_add_nc_u32_w64 (Exec.kernelFrame flags mods exec
      [("d", .ofVgprs (Exec.zeroVgprs 1)), ("a", .ofVgpr a), ("b", .ofVgpr b)]) =
      MirrorOut.vgpr "d" .int <$> (resolveAndValidate flags semStrict >>= fun flags =>
        Int.Add.binaryWave64 .add false flags mods exec (vgprOf fun _ => 0) a b) := by
  frame_simp [Api.rj_arith_v_add_nc_u32_w64, Api.IntegerArith.vop2, Api.IntegerArith.prologue,
    Exec.kernelFrame, zeroVgprs_one]

/-- `V_ADD_NC_U32` Wave64 without modifiers: A plus B on every active lane. -/
theorem add_lanes (fa fb : Nat → BitVec 32) :
    LanesSpec2 Api.rj_arith_v_add_nc_u32_w64 0 fa fb fun k => fa k + fb k := by
  intro e va vb h
  refine ⟨Vgpr.mapExec e (vgprOf fun _ => 0) fun i =>
    (vgprOf va).lane i.val + (vgprOf vb).lane i.val, ?_, fun k hk hek => ?_⟩
  · rw [add_frame, flags_cfg]
    show MirrorOut.vgpr "d" .int <$> Int.Add.binaryWave64 .add false 0x20000#64 0 e _ _ _ = _
    rw [addWave64_lift _ _ _ _ _ validate_zero]
    rfl
  · rw [lane_mapExec _ _ _ hk]
    simp only [hek, ↓reduceIte, lane_vgprOf _ hk, (h k hk hek).1, (h k hk hek).2]

end Add

end RjIsa.Verify.V5
