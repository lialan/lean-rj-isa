-- SPDX-License-Identifier: MIT
import RjIsa.Verify.V5Glue
import RjIsa.Verify.ExecSalu

/-!
# V5 glue facts: SALU specs

Functional specs of the generated SALU bodies the V5 case studies run
(`RjIsa.Logic.Examples.V5`), on the CU flags of `WaveConfig.gfx950Full`: `s_cmp_eq_u32`,
`s_cmp_lg_u32`, `s_cmp_ge_u32` (SCC is the predicate), `s_cselect_b64` (the selected source) and
`s_add_i32` (the sum and the signed-overflow SCC). `s_cselect_b32` and `s_addc_u32` are
`RjIsa.Exec.Salu.sCselectB32_spec` and `sAddcU32_spec`.
-/

namespace RjIsa.Verify.V5

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Salu Gen.Cdna4.Salu

/-! ## Prologues on the CU flags -/

theorem prologue_zero : RjArith.Scalar.prologue cfg.arithmeticFlags 0 = .ok () := by rfl

theorem prologue_pack :
    RjArith.Scalar.prologue cfg.arithmeticFlags 0 RjArith.Scalar.packFpFlags = .ok () := by rfl

theorem prologue_cmp :
    RjArith.Scalar.prologue cfg.arithmeticFlags 0 RjArith.Scalar.FpCompare.compareFpFlags =
      .ok () := by
  rfl

/-! ## Compare mirrors on their frames -/

section Frames

open RjArith

theorem cmp_eq_frame (flags inst : BitVec 64) (x a b : BitVec 32) :
    Api.rj_arith_s_cmp_eq_u32 (.complete flags (some inst) none
      [("scc", .ofWord x), ("a", .ofWord a), ("b", .ofWord b)]) =
    (fun scc => Scalar.out [.mask "scc" scc]) <$>
      Scalar.FpCompare.integerEntry flags inst (Scalar.FpCompare.integerScc false .equal a b) := by
  frame_simp [Api.rj_arith_s_cmp_eq_u32]

theorem cmp_lg_frame (flags inst : BitVec 64) (x a b : BitVec 32) :
    Api.rj_arith_s_cmp_lg_u32 (.complete flags (some inst) none
      [("scc", .ofWord x), ("a", .ofWord a), ("b", .ofWord b)]) =
    (fun scc => Scalar.out [.mask "scc" scc]) <$>
      Scalar.FpCompare.integerEntry flags inst (Scalar.FpCompare.integerScc false .notEqual a b) := by
  frame_simp [Api.rj_arith_s_cmp_lg_u32]

theorem cmp_ge_frame (flags inst : BitVec 64) (x a b : BitVec 32) :
    Api.rj_arith_s_cmp_ge_u32 (.complete flags (some inst) none
      [("scc", .ofWord x), ("a", .ofWord a), ("b", .ofWord b)]) =
    (fun scc => Scalar.out [.mask "scc" scc]) <$>
      Scalar.FpCompare.integerEntry flags inst (Scalar.FpCompare.integerScc false .greaterEqual a b) := by
  frame_simp [Api.rj_arith_s_cmp_ge_u32]

end Frames

/-! ## SCC words -/

theorem setWidth64_ne (x : BitVec 32) : (x.setWidth 64 != 0#64) = (x != 0#32) := by
  have hx : x.toNat < 2 ^ 64 := Nat.lt_trans x.isLt (by decide)
  have e : (x.setWidth 64 = 0#64) ↔ (x = 0#32) := by
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx] at this
      simpa using this
    · rintro rfl; rfl
  rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, e]

theorem scc_eq (a b : BitVec 32) :
    (RjArith.Scalar.FpCompare.integerScc false .equal a b != 0#32) = (a == b) := by
  by_cases h : a = b
  · simp [RjArith.Scalar.FpCompare.integerScc, RjArith.integerCompareResult, h]
  · have hb : (a == b) = false := by simp [h]
    simp [RjArith.Scalar.FpCompare.integerScc, RjArith.integerCompareResult, hb]

theorem scc_lg (a b : BitVec 32) :
    (RjArith.Scalar.FpCompare.integerScc false .notEqual a b != 0#32) = (a != b) := by
  by_cases h : a = b
  · simp [RjArith.Scalar.FpCompare.integerScc, RjArith.integerCompareResult, h]
  · have hb : (a == b) = false := by simp [h]
    simp [RjArith.Scalar.FpCompare.integerScc, RjArith.integerCompareResult, hb, h]

theorem scc_ge (a b : BitVec 32) :
    (RjArith.Scalar.FpCompare.integerScc false .greaterEqual a b != 0#32) = !(decide (a < b)) := by
  by_cases h : a < b <;>
    simp [RjArith.Scalar.FpCompare.integerScc, RjArith.integerCompareResult, h]

/-! ## Specs -/

/-- The shape every `s_cmp_*_u32` spec shares. -/
theorem sCmpU32_run (sp : Exec.Salu.Spec) (p : RjArith.ComparePredicate)
    (hsp : sp.ins = [.read32 0 32, .read32 1 32, .zero] ∧
      sp.args = [("scc", 2, 32), ("a", 0, 32), ("b", 1, 32)] ∧ sp.outs = [.scc "scc"] ∧
      sp.sccGuard = false ∧ sp.execArg = none)
    (hm : ∀ (flags inst : BitVec 64) (x a b : BitVec 32),
      sp.mirror (.complete flags (some inst) none
        [("scc", .ofWord x), ("a", .ofWord a), ("b", .ofWord b)]) =
      (fun scc => RjArith.Scalar.out [.mask "scc" scc]) <$>
        RjArith.Scalar.FpCompare.integerEntry flags inst
          (RjArith.Scalar.FpCompare.integerScc false p a b))
    (o0 o1 : Opnd) (g : Loc → BitVec 64) {a b : BitVec 32}
    (ha : (readScalar32P cfg o0).run g = (a, [])) (hb : (readScalar32P cfg o1).run g = (b, [])) :
    (ExceptT.run (Glue.Salu.run cfg sp [o0, o1])).run g =
      .ok { writes := writeSccW (RjArith.Scalar.FpCompare.integerScc false p a b != 0#32) } := by
  obtain ⟨hi, hargs, ho, hgd, hx⟩ := hsp
  have ha32 : a.toNat % 4294967296 = a.toNat := Nat.mod_eq_of_lt (by simpa using a.isLt)
  have hb32 : b.toNat % 4294967296 = b.toNat := Nat.mod_eq_of_lt (by simpa using b.isLt)
  have hr : (Glue.Salu.readIns cfg [o0, o1] sp.ins).run g =
      ([BitVec.ofNat 64 a.toNat, BitVec.ofNat 64 b.toNat, 0], []) := by
    simp [hi, Glue.Salu.readIns, Glue.Salu.readIn, Rd.run_bind, opAt, ha, hb, ha32, hb32]
  rw [run_ok_out cfg _ _ g (by simp [hgd]) hr rfl (out := RjArith.Scalar.out
      [.mask "scc" (RjArith.Scalar.FpCompare.integerScc false p a b)])]
  · simp [ho, Glue.Salu.writeOuts, Glue.Salu.writeOut, Rd.run_bind, outVal, outNat?,
      RjArith.Scalar.out, RjArith.Output.mask, setWidth64_ne]
  · have hfr : frameOf cfg.arithmeticFlags sp [BitVec.ofNat 64 a.toNat, BitVec.ofNat 64 b.toNat, 0] =
        .complete cfg.arithmeticFlags (some 0) none
          [("scc", .ofWord (0 : BitVec 32)), ("a", .ofWord a), ("b", .ofWord b)] := by
      simp [frameOf, hargs, hx, argNat, val, RjArith.Operand.ofWord, ha32, hb32]
    rw [hfr, hm]
    simp only [RjArith.Scalar.FpCompare.integerEntry, prologue_cmp]
    rfl

theorem sCmpEqU32_spec (o0 o1 : Opnd) (g : Loc → BitVec 64) {a b : BitVec 32}
    (ha : (readScalar32P cfg o0).run g = (a, [])) (hb : (readScalar32P cfg o1).run g = (b, [])) :
    (ExceptT.run (Glue.Salu.run cfg sCmpEqU32Sopc [o0, o1])).run g =
      .ok { writes := writeSccW (a == b) } := by
  rw [sCmpU32_run _ .equal ⟨rfl, rfl, rfl, rfl, rfl⟩ cmp_eq_frame o0 o1 g ha hb, scc_eq]

theorem sCmpLgU32_spec (o0 o1 : Opnd) (g : Loc → BitVec 64) {a b : BitVec 32}
    (ha : (readScalar32P cfg o0).run g = (a, [])) (hb : (readScalar32P cfg o1).run g = (b, [])) :
    (ExceptT.run (Glue.Salu.run cfg sCmpLgU32Sopc [o0, o1])).run g =
      .ok { writes := writeSccW (a != b) } := by
  rw [sCmpU32_run _ .notEqual ⟨rfl, rfl, rfl, rfl, rfl⟩ cmp_lg_frame o0 o1 g ha hb, scc_lg]

theorem sCmpGeU32_spec (o0 o1 : Opnd) (g : Loc → BitVec 64) {a b : BitVec 32}
    (ha : (readScalar32P cfg o0).run g = (a, [])) (hb : (readScalar32P cfg o1).run g = (b, [])) :
    (ExceptT.run (Glue.Salu.run cfg sCmpGeU32Sopc [o0, o1])).run g =
      .ok { writes := writeSccW !(decide (a < b)) } := by
  rw [sCmpU32_run _ .greaterEqual ⟨rfl, rfl, rfl, rfl, rfl⟩ cmp_ge_frame o0 o1 g ha hb, scc_ge]

/-- `s_cselect_b64` (class 138) on sources read without reports: `sdst` receives the source SCC
selects. -/
theorem sCselectB64_spec (ssrc0 ssrc1 sdst : Opnd) (g : Loc → BitVec 64) {a b : BitVec 64}
    (ha : (readScalar64P cfg ssrc0).run g = (a, [])) (hb : (readScalar64P cfg ssrc1).run g = (b, [])) :
    (ExceptT.run (Glue.Salu.run cfg sCselectB64Sop2 [ssrc0, ssrc1, sdst])).run g =
      .ok { writes := (writeScalar64P cfg sdst (if sccP.run g then a else b)).run g } := by
  have ha64 : a.toNat % 18446744073709551616 = a.toNat := Nat.mod_eq_of_lt (by simpa using a.isLt)
  have hb64 : b.toNat % 18446744073709551616 = b.toNat := Nat.mod_eq_of_lt (by simpa using b.isLt)
  cases hs : sccP.run g
  · have hr : (Glue.Salu.readIns cfg [ssrc0, ssrc1, sdst] sCselectB64Sop2.ins).run g =
        ([0, 0, b, 0], []) := by
      simp [sCselectB64Sop2, Glue.Salu.readIns, Glue.Salu.readIn, Rd.run_bind, opAt, hb, hs]
    rw [run_ok_out cfg _ _ g (by rfl) hr rfl (out := RjArith.Scalar.out [.mask "d" b])]
    · simp [sCselectB64Sop2, Glue.Salu.writeOuts, Glue.Salu.writeOut, Rd.run_bind, opAt,
        outVal, outNat?, RjArith.Scalar.out, RjArith.Output.mask]
    · have hfr : frameOf cfg.arithmeticFlags sCselectB64Sop2 [0, 0, b, 0] =
          .complete cfg.arithmeticFlags (some 0) none
            [("d", .ofWord (0 : BitVec 64)), ("a", .ofWord (0 : BitVec 64)), ("b", .ofWord b),
             ("input_scc", .ofWord (0 : BitVec 32))] := by
        simp [frameOf, sCselectB64Sop2, argNat, val, RjArith.Operand.ofWord, hb64]
      rw [hfr]
      simp only [sCselectB64Sop2, RjArith.Api.rj_arith_s_cselect_b64_eq, prologue_pack]
      rfl
  · have hr : (Glue.Salu.readIns cfg [ssrc0, ssrc1, sdst] sCselectB64Sop2.ins).run g =
        ([1, a, 0, 0], []) := by
      simp [sCselectB64Sop2, Glue.Salu.readIns, Glue.Salu.readIn, Rd.run_bind, opAt, ha, hs]
    rw [run_ok_out cfg _ _ g (by rfl) hr rfl (out := RjArith.Scalar.out [.mask "d" a])]
    · simp [sCselectB64Sop2, Glue.Salu.writeOuts, Glue.Salu.writeOut, Rd.run_bind, opAt,
        outVal, outNat?, RjArith.Scalar.out, RjArith.Output.mask]
    · have hfr : frameOf cfg.arithmeticFlags sCselectB64Sop2 [1, a, 0, 0] =
          .complete cfg.arithmeticFlags (some 0) none
            [("d", .ofWord (0 : BitVec 64)), ("a", .ofWord a), ("b", .ofWord (0 : BitVec 64)),
             ("input_scc", .ofWord (1 : BitVec 32))] := by
        simp [frameOf, sCselectB64Sop2, argNat, val, RjArith.Operand.ofWord, ha64]
      rw [hfr]
      simp only [sCselectB64Sop2, RjArith.Api.rj_arith_s_cselect_b64_eq, prologue_pack]
      rfl

/-- `s_add_i32` (class 129) on sources read without reports: `sdst` receives `a + b`, SCC the
signed overflow. -/
theorem sAddI32_spec (ssrc0 ssrc1 sdst : Opnd) (g : Loc → BitVec 64) {a b : BitVec 32}
    (ha : (readScalar32P cfg ssrc0).run g = (a, [])) (hb : (readScalar32P cfg ssrc1).run g = (b, [])) :
    (ExceptT.run (Glue.Salu.run cfg sAddI32Sop2 [ssrc0, ssrc1, sdst])).run g =
      .ok { writes := (writeScalar32P cfg sdst (a + b)).run g ++
        writeSccW ((RjArith.Scalar.addCoI32 a b).2 != 0#32) } := by
  have ha32 : a.toNat % 4294967296 = a.toNat := Nat.mod_eq_of_lt (by simpa using a.isLt)
  have hb32 : b.toNat % 4294967296 = b.toNat := Nat.mod_eq_of_lt (by simpa using b.isLt)
  have hr : (Glue.Salu.readIns cfg [ssrc0, ssrc1, sdst] sAddI32Sop2.ins).run g =
      ([BitVec.ofNat 64 a.toNat, BitVec.ofNat 64 b.toNat, 0, 0], []) := by
    simp [sAddI32Sop2, Glue.Salu.readIns, Glue.Salu.readIn, Rd.run_bind, opAt, ha, hb, ha32, hb32]
  rw [run_ok_out cfg _ _ g (by rfl) hr rfl (out := RjArith.Scalar.out
      [.mask "d" (RjArith.Scalar.addCoI32 a b).1, .mask "scc" (RjArith.Scalar.addCoI32 a b).2])]
  · simp [sAddI32Sop2, Glue.Salu.writeOuts, Glue.Salu.writeOut, Rd.run_bind, opAt, outVal,
      outNat?, RjArith.Scalar.out, RjArith.Output.mask, setWidth64_ne]
    rfl
  · have hfr : frameOf cfg.arithmeticFlags sAddI32Sop2
        [BitVec.ofNat 64 a.toNat, BitVec.ofNat 64 b.toNat, 0, 0] =
        .complete cfg.arithmeticFlags (some 0) none
          [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord a), ("b", .ofWord b),
           ("scc", .ofWord (0 : BitVec 32))] := by
      simp [frameOf, sAddI32Sop2, argNat, val, RjArith.Operand.ofWord, ha32, hb32]
    rw [hfr]
    simp only [sAddI32Sop2, RjArith.Api.rj_arith_s_add_i32_eq, prologue_zero]
    rfl

end RjIsa.Verify.V5
