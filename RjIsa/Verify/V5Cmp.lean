-- SPDX-License-Identifier: MIT
import RjIsa.Verify.V5Glue
import RjIsa.Machine.Compare

/-!
# V5: integer compares and the VOP3 condition

The glue of the VOPC unsigned 32-bit compares (`execute_compare` with a `set_vcc_mask` commit,
`RjIsa.Glue.executeCompare`) in closed form, for the divergent V5 variants
(`RjIsa.Logic.Examples.V5.Pr230701Div`, `Pr243196Div`):

* `compareWave64_b32`: the Wave64 kernel `Int.compareWave64 .b32 false p` without modifiers is
  the lane mask `cmpMask p exec a b` (bit `l`: EXEC lane `l` and the predicate on the lane words);
* `executeCompare_b32`: the glue with lane-uniform sources writes that mask to VCC;
* `condRead_vcc`: the VOP3 `V_CNDMASK` condition read of VCC (`read_wave_mask_scalar`) is the raw
  VCC pair, without writes.
-/

namespace RjIsa.Verify.V5

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjArith

/-! ## The kernel -/

/-- Lane result of an unsigned 32-bit compare under predicate `p`
(`integer_compare_result` on one lane). -/
def cmpBit (p : ComparePredicate) (x y : BitVec 32) : Bool :=
  (integerCompareResult p (BitVec.ofBool (x.ult y)) (BitVec.ofBool (x == y))).getLsbD 0

/-- The mask of an unsigned 32-bit compare of `fa` with `fb` on EXEC `e`. -/
def cmpMask (p : ComparePredicate) (e : BitVec 64) (fa fb : Nat → BitVec 32) : BitVec 64 :=
  RjIsa.Machine.Compare.lanes e fun i => cmpBit p (fa i) (fb i)

theorem getLsbD_cmpMask (p : ComparePredicate) (e : BitVec 64) (fa fb : Nat → BitVec 32)
    {l : Nat} (hl : l < 64) :
    (cmpMask p e fa fb).getLsbD l = (e.getLsbD l && cmpBit p (fa l) (fb l)) := by
  rw [cmpMask, RjIsa.Machine.Compare.lanes, getLsbD_laneMask, dite_eq_left hl]

theorem cmpMask_congr (p : ComparePredicate) (e : BitVec 64) {fa fb fa' fb' : Nat → BitVec 32}
    (h : ∀ l < 64, e.getLsbD l = true → fa l = fa' l ∧ fb l = fb' l) :
    cmpMask p e fa fb = cmpMask p e fa' fb' := by
  apply BitVec.eq_of_getLsbD_eq
  intro l hl
  rw [getLsbD_cmpMask _ _ _ _ hl, getLsbD_cmpMask _ _ _ _ hl]
  by_cases he : e.getLsbD l = true
  · rw [(h l hl he).1, (h l hl he).2]
  · simp [he]

theorem cmpMask_zero (p : ComparePredicate) (fa fb : Nat → BitVec 32) : cmpMask p 0 fa fb = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro l hl
  rw [getLsbD_cmpMask _ _ _ _ hl]
  simp

theorem cmpBit_equal (x y : BitVec 32) : cmpBit .equal x y = (x == y) := by
  simp [cmpBit, integerCompareResult]

theorem cmpBit_notEqual (x y : BitVec 32) : cmpBit .notEqual x y = !(x == y) := by
  simp [cmpBit, integerCompareResult]

/-- `integer_compare_result` is bitwise. -/
theorem integerCompareResult_getLsbD (p : ComparePredicate) (L E : BitVec 32) {i : Nat}
    (hi : i < 32) :
    (integerCompareResult p L E).getLsbD i =
      (integerCompareResult p (BitVec.ofBool (L.getLsbD i)) (BitVec.ofBool (E.getLsbD i))).getLsbD
        0 := by
  cases p <;> simp [integerCompareResult, hi]

theorem compareWave32Body_b32 (p : ComparePredicate) (ex : BitVec 32)
    (a b : Vector (Vgpr 32) Int.Width.b32.words) :
    Int.compareWave32Body .b32 false p 0x20000#64 0 ex a b =
      .ok (Int.compareLanes .b32 false p 0 ex a b) := by
  unfold Int.compareWave32Body
  have hv : validate 0x20000#64 ((0 &&& 0xffffffff) &&& ~~~Int.Width.b32.known) = .ok () := by
    rfl
  rw [hv]
  simp only [bind, Except.bind, pure, Except.pure]
  split
  · rename_i h
    have he : ex = 0 := by simpa using h
    subst he
    simp [Int.compareLanes]
  · rfl

theorem compareWave32_b32 (p : ComparePredicate) (ex : BitVec 32)
    (a b : Vector (Vgpr 32) Int.Width.b32.words) :
    Int.compareWave32 .b32 false p 0x20000#64 0 ex a b =
      .ok (Int.compareLanes .b32 false p 0 ex a b) := by
  unfold Int.compareWave32
  simp only
  exact compareWave32Body_b32 p ex a b

/-- One unsigned 32-bit lane of the baseline loop (`Int.laneCompare_b32` without `bv_decide`). -/
theorem laneCompare_u32 (mode : BitVec 64) (a0 a1 b0 b1 : BitVec 32) :
    Int.laneCompare .b32 false mode a0 a1 b0 b1 = (a0.ult b0, a0 == b0) := by
  have w : ∀ x : BitVec 32, (x.setWidth 64).toNat = x.toNat := fun x => by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (by decide))
  simp only [Int.laneCompare, Int.laneValue, Int.laneOperand, Bool.false_eq_true, ↓reduceIte,
    Prod.mk.injEq]
  constructor
  · unfold BitVec.ult
    rw [w, w]
  · rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [← w a0, ← w b0, h]
    · rintro rfl
      rfl

theorem laneWord_half {k : Nat} (v : Vector (Vgpr 64) k) (hk : 0 < k) (h : Nat) {i : Nat}
    (hi : i < 32) : Int.laneWord (v.map fun v => v.half h) 0 i = v[0].lane (32 * h + i) := by
  unfold Int.laneWord
  rw [dite_eq_left hk, Vector.getElem_map]
  show (if h' : i < 32 then (v[0].half h)[i] else 0) = _
  rw [dite_eq_left hi]
  exact half_getElem v[0] h ⟨i, hi⟩

/-- Bit `i < 32` of the baseline loop on half `h` of Wave64 sources. -/
theorem compareLanes_half' (p : ComparePredicate) (e : BitVec 64)
    (va vb : Vector (Vgpr 64) Int.Width.b32.words) (h : Nat) {i : Nat} (hi : i < 32) :
    (Int.compareLanes .b32 false p 0 (execHalf e h) (va.map fun v => v.half h)
      (vb.map fun v => v.half h)).getLsbD i =
      (e.getLsbD (32 * h + i) && cmpBit p ((va[0]'(by decide)).lane (32 * h + i))
        ((vb[0]'(by decide)).lane (32 * h + i))) := by
  simp only [Int.compareLanes, BitVec.getLsbD_and]
  rw [integerCompareResult_getLsbD p _ _ hi]
  have hx := execHalf_getLsbD e h ⟨i, hi⟩
  simp only at hx
  rw [hx, getLsbD_laneMask, getLsbD_laneMask, dite_eq_left hi, dite_eq_left hi,
    laneCompare_u32]
  have h1 : (0 : Nat) < Int.Width.b32.words := by decide
  rw [laneWord_half va h1 h hi, laneWord_half vb h1 h hi, Bool.and_comm]
  rfl

theorem compareLanes_half (p : ComparePredicate) (e : BitVec 64) (a b : Vgpr 64) (h : Nat)
    {i : Nat} (hi : i < 32) :
    (Int.compareLanes .b32 false p 0 (execHalf e h) (#v[a].map fun v => v.half h)
      (#v[b].map fun v => v.half h)).getLsbD i =
      (e.getLsbD (32 * h + i) && cmpBit p (a.lane (32 * h + i)) (b.lane (32 * h + i))) :=
  compareLanes_half' p e #v[a] #v[b] h hi

/-- The Wave64 unsigned 32-bit compare kernel without modifiers: the lane mask. -/
theorem compareWave64_b32 (p : ComparePredicate) (e : BitVec 64) (a b : Vgpr 64) :
    Int.compareWave64 .b32 false p 0x20000#64 0 e #v[a] #v[b] =
      .ok (cmpMask p e a.lane b.lane) := by
  unfold Int.compareWave64 Dpp.wave64Halves
  simp only [show (Int.Width.b32 == Int.Width.b64) = false from rfl, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, compareWave32_b32]
  by_cases he : e = 0
  · subst he
    simp only [bind, Except.bind, beq_self_eq_true, ↓reduceIte, pure, Except.pure]
    exact congrArg Except.ok (cmpMask_zero p _ _).symm
  · have he' : (e == 0) = false := by simpa using he
    simp only [bind, Except.bind, he', Bool.false_eq_true, ↓reduceIte, Exec.halfWaveFlags_zero,
      compareWave32_b32, pure, Except.pure, Except.ok.injEq]
    apply BitVec.eq_of_getLsbD_eq
    intro l hl
    rw [getLsbD_cmpMask _ _ _ _ hl, BitVec.getLsbD_append]
    by_cases h : l < 32
    · simp only [h, ↓reduceIte]
      have := compareLanes_half p e a b 0 h
      simpa using this
    · simp only [h, ↓reduceIte]
      have h1 : l - 32 < 32 := by omega
      have h2 : 32 * 1 + (l - 32) = l := by omega
      have := compareLanes_half p e a b 1 h1
      rw [h2] at this
      exact this

/-! ## The glue -/

theorem cmp_frame (p : ComparePredicate) (flags mods exec : BitVec 64) (a b : Vgpr 64) :
    Glue.cmpMirror (.int .b32 false p) (Exec.kernelFrame flags mods exec
      [("a", .ofVgpr a), ("b", .ofVgpr b)]) =
      Api.CompareInt.maskOut 64 <$> (resolveAndValidate flags semStrict >>= fun flags =>
        Int.compareWave64 .b32 false p flags mods exec #v[a] #v[b]) := by
  frame_simp [Glue.cmpMirror, Api.CompareInt.mirrorWave64, Exec.kernelFrame, Int.Width.words]

theorem outMask_maskOut (d : BitVec 64) : Exec.outMask (Api.CompareInt.maskOut 64 d) "d" = d := by
  simp [Exec.outMask, Api.CompareInt.maskOut, MirrorOut.single, Output.mask]

theorem zeroInput_32 : Glue.zeroInput 32 = .ofVgpr (vgprOf fun _ => 0) := rfl

theorem highA_zero : ((0 : BitVec 64) &&& aluHighA != 0) = false := by decide
theorem highB_zero : ((0 : BitVec 64) &&& aluHighB != 0) = false := by decide

/-- `execute_compare` of an unsigned 32-bit predicate without modifiers, sources read
lane-uniformly, committed with `set_vcc_mask`: VCC becomes the compare mask on EXEC. -/
theorem executeCompare_b32 {s : WaveState cfg} (name : String) (p : ComparePredicate)
    (a b sd : Opnd) (fa fb : Nat → BitVec 32)
    (ha : ∀ l, (readLane32P cfg a l).run (readLoc s) = (fa l, []))
    (hb : ∀ l, (readLane32P cfg b l).run (readLoc s) = (fb l, [])) :
    (ExceptT.run (Glue.executeCompare cfg name (.int .b32 false p) 32 32 0 a b false
      (Glue.runMaskCommit cfg sd .vcc))).run (readLoc s) =
      .ok { writes := setVccRawW cfg (cmpMask p s.execMask fa fb) } := by
  have hm : ∀ (va vb : Nat → BitVec 32), Glue.cmpMirror (.int .b32 false p)
      (Exec.kernelFrame cfg.arithmeticFlags 0 s.execMask
        [("a", .ofVgpr (vgprOf va)), ("b", .ofVgpr (vgprOf vb))]) =
      .ok (Api.CompareInt.maskOut 64 (cmpMask p s.execMask (vgprOf va).lane (vgprOf vb).lane)) := by
    intro va vb
    rw [cmp_frame, flags_cfg]
    show Api.CompareInt.maskOut 64 <$> Int.compareWave64 .b32 false p 0x20000#64 0 _ _ _ = _
    rw [compareWave64_b32]
    rfl
  by_cases he : s.execMask = 0
  · have hz := hm (fun _ => 0) (fun _ => 0)
    rw [he] at hz
    simp only [Glue.executeCompare, run_bindX, run_liftRd, Examples.Pilot.execMaskP_run_state, he,
      Glue.compareInputsP, beq_self_eq_true, Bool.or_true, ↓reduceIte, Rd.run_pure', failed,
      List.any_nil, Bool.false_eq_true, Exec.callMirror, zeroInput_32, hz, run_pureX,
      outMask_maskOut, Glue.runMaskCommit, List.nil_append]
    rw [cmpMask_zero, cmpMask_zero]
    rfl
  · have he' : (s.execMask == 0) = false := by simpa using he
    obtain ⟨va, hva, hva'⟩ := vectorInput32P_uniform a (readLoc s) fa ha s.execMask
    obtain ⟨vb, hvb, hvb'⟩ := vectorInput32P_uniform b (readLoc s) fb hb s.execMask
    have hia : (Glue.compareInputP cfg a s.execMask 32 false).run (readLoc s) =
        (.ofVgpr (vgprOf va), []) := by
      simp [Glue.compareInputP, Glue.vectorInput32BytesP, Rd.run_bind, hva]
    have hib : (Glue.compareInputP cfg b s.execMask 32 false).run (readLoc s) =
        (.ofVgpr (vgprOf vb), []) := by
      simp [Glue.compareInputP, Glue.vectorInput32BytesP, Rd.run_bind, hvb]
    have hcm :
        cmpMask p s.execMask (vgprOf va).lane (vgprOf vb).lane = cmpMask p s.execMask fa fb :=
      cmpMask_congr _ _ fun l hl hel => by
        rw [lane_vgprOf _ hl, lane_vgprOf _ hl]
        exact ⟨hva' l hl hel, hvb' l hl hel⟩
    simp only [Glue.executeCompare, run_bindX, run_liftRd, Examples.Pilot.execMaskP_run_state,
      Glue.compareInputsP, he', Bool.or_false, Bool.false_eq_true, ↓reduceIte, Rd.run_bind,
      highA_zero, highB_zero, hia, hib, Rd.run_pure', failed, List.any_nil,
      Exec.callMirror, hm, run_pureX, outMask_maskOut, hcm, Glue.runMaskCommit,
      List.nil_append]
    rfl

/-! ## The VOP3 condition -/

/-- The VCC operand of a VOP3 `V_CNDMASK` (`src2`, a 64-bit scalar register pair). -/
def vccSrc2 : Opnd := { type := .sreg, size := 64, ev := 106 }

/-- `read_wave_mask_scalar(src2)` of VCC in Wave64: the raw VCC pair, no writes. -/
theorem condRead_vcc (s : WaveState cfg) :
    (readWaveMaskScalarP cfg vccSrc2).run (readLoc s) = (s.vccRaw, []) := by
  have h1 : readWaveMaskScalarP cfg vccSrc2 = readScalar64P cfg vccSrc2 := rfl
  have h2 : simdVgprBaseP cfg vccSrc2 false = pure none := by
    have ho : resolvedVgprOffset OprType.sreg 106 = none := rfl
    simp [simdVgprBaseP, vccSrc2, ho]
  have h3 : readScalar64ExecP cfg vccSrc2 = resolveSrcScalar64P cfg 106 := by
    have ho : OprType.sreg.isImmediate = false := rfl
    simp [readScalar64ExecP, vccSrc2, ho]
  have h4 : resolveSrcScalar64P cfg 106 = noW (vccRawP cfg) := by
    have hc : scalarPairCrossesRegion cfg 106 = false := rfl
    have hp : isSrcScalarRegisterPair 106 = true := rfl
    simp [resolveSrcScalar64P, hc, hp, Sel.flatScratchLo, Sel.sgprLast, Sel.vccLo]
  rw [h1, readScalar64P, h2]
  simp only [Rd.run_bind, Rd.run_pure', h3, h4, noW, Rd.run_map, vccRawP_run]

end RjIsa.Verify.V5
