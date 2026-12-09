-- SPDX-License-Identifier: MIT
import RjIsa.Perf.Fp32Core
import RjArith.Amdgpu.Fp.Fma

/-!
# Machine-word binary32 FMA lanes (plan Phase 6, P108)

`fmaValueU` is `RjArith.Amdgpu.Fp.fmaValueF32` on `UInt32` words: the invalid product, the NaN
operands in order A, B, C (quieted per the target's NaN rule), infinities, then `fmaFiniteU`
(`fmaValueU_eq`).
-/

namespace RjIsa.Perf.Fp32

open RjArith RjArith.Float RjArith.Amdgpu RjArith.Amdgpu.Fp

/-- The quiet bit of a NaN, when `quiet`. -/
@[inline] def quietU (quiet : Bool) (x : UInt32) : UInt32 := if quiet then x ||| 0x400000 else x

/-- Binary32 bits are a NaN. -/
@[inline] def isNaNU (x : UInt32) : Bool := x &&& 0x7fffffff > 0x7f800000

/-- `fmaValueF32` on words: `rm` the guest rounding, `flush` output flushing, `quiet` the NaN
rule's quieting. -/
def fmaValueU (a b c : UInt32) (rm : RoundingMode) (flush quiet : Bool) : UInt32 :=
  let ma := a &&& 0x7fffffff
  let mb := b &&& 0x7fffffff
  let mc := c &&& 0x7fffffff
  if (ma == 0 && mb == 0x7f800000) || (mb == 0 && ma == 0x7f800000) then 0xffc00000
  else if isNaNU a then quietU quiet a
  else if isNaNU b then quietU quiet b
  else if isNaNU c then quietU quiet c
  else if ma == 0x7f800000 || mb == 0x7f800000 then
    let r := ((a ^^^ b) &&& 0x80000000) ||| 0x7f800000
    if mc == 0x7f800000 && (r ^^^ c) &&& 0x80000000 != 0 then 0xffc00000 else r
  else if mc == 0x7f800000 then c
  else (fmaFiniteU a b c rm flush).toUInt32

theorem fmaFiniteU_lt (a b c : UInt32) (rm : RoundingMode) (flush : Bool) :
    (fmaFiniteU a b c rm flush).toNat < 2 ^ 32 := by
  rw [fmaFiniteU_eq]; exact BitVec.isLt _

theorem isNaN_bv (x : BitVec 32) :
    Format.f32.isNaN x = decide (x &&& 0x7fffffff > 0x7f800000) :=
  (Format.isNaN_f32 x).trans (decide_eq_decide.2 (by
    rw [gt_iff_lt, gt_iff_lt, BitVec.lt_def, BitVec.toNat_and]; rfl))

theorem fmaNaN_canonical (t : Fp32Target) (g : GuestFp) : (fmaNaN t g).canonical = none := rfl

/-- `fmaValueF32` with the NaN selection written out as conditions. -/
def fmaValueFlat (a b c : BitVec 32) (rm : RoundingMode) (flush quiet : Bool) : BitVec 32 :=
  let ma := a &&& 0x7fffffff
  let mb := b &&& 0x7fffffff
  let mc := c &&& 0x7fffffff
  if (ma == 0 && mb == 0x7f800000) || (mb == 0 && ma == 0x7f800000) then defaultNaNF32
  else if Format.f32.isNaN a then (if quiet then Format.f32.quiet a else a)
  else if Format.f32.isNaN b then (if quiet then Format.f32.quiet b else b)
  else if Format.f32.isNaN c then (if quiet then Format.f32.quiet c else c)
  else if ma == 0x7f800000 || mb == 0x7f800000 then
    let r := ((a ^^^ b) &&& 0x80000000) ||| 0x7f800000
    if mc == 0x7f800000 && (r ^^^ c) &&& 0x80000000 != 0 then defaultNaNF32 else r
  else if mc == 0x7f800000 then c
  else
    let x := Exact.fma rm (Format.f32.finiteValue a) (Format.f32.finiteValue b)
      (Format.f32.finiteValue c)
    (round .f32 { mode := rm, tininess := .unboundedExponent, flushOutput := flush } x).bits

theorem fmaValueF32_flat (a b c : BitVec 32) (g : GuestFp) (t : Fp32Target) :
    fmaValueF32 a b c g t = fmaValueFlat a b c g.rounding g.flushOut (fmaNaN t g).quiet := by
  unfold fmaValueF32 fmaValueFlat NaNRule.select
  simp only [List.find?, fmaNaN_canonical]
  split
  · rfl
  by_cases ha : Format.f32.isNaN a = true
  · simp only [ha, ↓reduceIte]; rfl
  by_cases hb : Format.f32.isNaN b = true
  · simp only [ha, hb, Bool.false_eq_true, ↓reduceIte]; rfl
  by_cases hc : Format.f32.isNaN c = true
  · simp only [ha, hb, hc, Bool.false_eq_true, ↓reduceIte]; rfl
  simp only [ha, hb, hc, Bool.false_eq_true, ↓reduceIte]

theorem ite_toBitVec {c c' : Prop} [Decidable c] [Decidable c'] (hc : c ↔ c') {x y : UInt32}
    {x' y' : BitVec 32} (hx : c' → x.toBitVec = x') (hy : ¬ c' → y.toBitVec = y') :
    (if c then x else y).toBitVec = if c' then x' else y' := by
  by_cases h : c'
  · rw [ite_pos (hc.2 h), ite_pos h]; exact hx h
  · rw [ite_neg (fun h' => h (hc.1 h')), ite_neg h]; exact hy h

theorem quietU_eq (q : Bool) (x : UInt32) (h : Format.f32.isNaN x.toBitVec = true) :
    (quietU q x).toBitVec = if q then Format.f32.quiet x.toBitVec else x.toBitVec := by
  unfold quietU
  have hq := Host.quiet_f32 x.toBitVec
  rw [h] at hq
  simp only [↓reduceIte] at hq
  rw [hq]
  cases q <;> rfl

theorem fmaValueU_eq (a b c : UInt32) (g : GuestFp) (t : Fp32Target) :
    (fmaValueU a b c g.rounding g.flushOut (fmaNaN t g).quiet).toBitVec =
      fmaValueF32 a.toBitVec b.toBitVec c.toBitVec g t := by
  rw [fmaValueF32_flat]
  unfold fmaValueU fmaValueFlat
  have hn : ∀ x : UInt32, (isNaNU x = true) ↔ (Format.f32.isNaN x.toBitVec = true) := by
    intro x; rw [isNaN_bv]; exact Iff.rfl
  refine ite_toBitVec Iff.rfl (fun _ => rfl) (fun _ => ?_)
  refine ite_toBitVec (hn a) (fun h => quietU_eq _ _ h) (fun _ => ?_)
  refine ite_toBitVec (hn b) (fun h => quietU_eq _ _ h) (fun _ => ?_)
  refine ite_toBitVec (hn c) (fun h => quietU_eq _ _ h) (fun _ => ?_)
  refine ite_toBitVec Iff.rfl (fun _ => ?_) (fun _ => ?_)
  · exact ite_toBitVec Iff.rfl (fun _ => rfl) (fun _ => rfl)
  refine ite_toBitVec Iff.rfl (fun _ => rfl) (fun _ => ?_)
  apply BitVec.eq_of_toNat_eq
  rw [UInt32.toNat_toBitVec, UInt64.toNat_toUInt32, Nat.mod_eq_of_lt (fmaFiniteU_lt _ _ _ _ _),
    fmaFiniteU_eq]
  rfl

/-! ## Instruction lanes -/

/-- `aluInputBits` on words with the operand's ABS and NEG decoded. -/
@[inline] def inputU (abs neg flush : Bool) (x : UInt32) : UInt32 :=
  let x := if abs then x &&& 0x7fffffff else x
  let x := if neg then x ^^^ 0x80000000 else x
  if flush && x &&& 0x7f800000 == 0 then x &&& 0x80000000 else x

theorem inputU_eq (x : UInt32) (m : BitVec 64) (flush : Bool) :
    (inputU (m &&& aluAbsA != 0) (m &&& aluNegA != 0) flush x).toBitVec =
      aluInputBits x.toBitVec m flush := by
  unfold inputU aluInputBits
  cases (m &&& aluAbsA != 0) <;> cases (m &&& aluNegA != 0) <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ite_toBitVec Iff.rfl (fun _ => rfl) (fun _ => rfl)

/-- The controls of one exact FP32 FMA instruction lane (`fmaInstructionValue` without DX9),
decoded once per call. `plain` is no OMOD and no CLAMP; otherwise `g` and `inst` finish the lane
through the specification's output modifiers. -/
structure FmaCtl where
  absA : Bool
  negA : Bool
  absB : Bool
  negB : Bool
  absC : Bool
  negC : Bool
  flushIn : Bool
  rm : RoundingMode
  flushOut : Bool
  quiet : Bool
  plain : Bool
  g : GuestFp
  inst : BitVec 64

/-- The controls of `fmaInstructionValue · · · g inst t false`. -/
def FmaCtl.of (g : GuestFp) (inst : BitVec 64) (t : Fp32Target) : FmaCtl :=
  { absA := inst &&& aluAbsA != 0, negA := inst &&& aluNegA != 0,
    absB := (inst >>> 1) &&& aluAbsA != 0, negB := (inst >>> 1) &&& aluNegA != 0,
    absC := (inst >>> 2) &&& aluAbsA != 0, negC := (inst >>> 2) &&& aluNegA != 0,
    flushIn := g.flushIn, rm := g.rounding,
    flushOut := g.flushOut || decide (omodField inst ≠ 0),
    quiet := (fmaNaN t g).quiet,
    plain := omodField inst == 0 && inst &&& aluClamp == 0,
    g := g, inst := inst }

/-- OMOD and CLAMP of `fmaInstructionValue`. -/
def fmaPost (value : BitVec 32) (g : GuestFp) (inst : BitVec 64) : BitVec 32 :=
  let value := scaleOmodF32Bits value (omodField inst) g.rounding
  if inst &&& aluClamp != 0 then fmaClampF32 value g else value

/-- One exact FP32 FMA instruction lane on words. -/
@[inline] def fmaLaneU (k : FmaCtl) (a b c : UInt32) : UInt32 :=
  let v := fmaValueU (inputU k.absA k.negA k.flushIn a) (inputU k.absB k.negB k.flushIn b)
    (inputU k.absC k.negC k.flushIn c) k.rm k.flushOut k.quiet
  if k.plain then v else UInt32.ofBitVec (fmaPost v.toBitVec k.g k.inst)

theorem fmaLaneU_eq (g : GuestFp) (inst : BitVec 64) (t : Fp32Target) (a b c : UInt32) :
    (fmaLaneU (FmaCtl.of g inst t) a b c).toBitVec =
      fmaInstructionValue a.toBitVec b.toBitVec c.toBitVec g inst t false := by
  have hv := fmaValueU_eq
    (inputU (inst &&& aluAbsA != 0) (inst &&& aluNegA != 0) g.flushIn a)
    (inputU ((inst >>> 1) &&& aluAbsA != 0) ((inst >>> 1) &&& aluNegA != 0) g.flushIn b)
    (inputU ((inst >>> 2) &&& aluAbsA != 0) ((inst >>> 2) &&& aluNegA != 0) g.flushIn c)
    { g with flushOut := g.flushOut || decide (omodField inst ≠ 0) } t
  rw [inputU_eq, inputU_eq, inputU_eq] at hv
  unfold fmaLaneU fmaInstructionValue FmaCtl.of
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hq : (fmaNaN t { g with flushOut := g.flushOut || decide (omodField inst ≠ 0) }).quiet =
      (fmaNaN t g).quiet := rfl
  rw [hq] at hv
  by_cases hp : (omodField inst == 0 && inst &&& aluClamp == 0) = true
  · rw [ite_pos hp]
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rw [hv, hp.1]
    have hc : (inst &&& aluClamp != 0) = false := by simp [hp.2]
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    unfold scaleOmodF32Bits
    simp
  · rw [ite_neg hp]
    show (fmaPost _ g inst) = _
    rw [hv]
    rfl

end RjIsa.Perf.Fp32
