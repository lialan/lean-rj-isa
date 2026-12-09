-- SPDX-License-Identifier: MIT
import RjArith.Float.FmaInteger

/-!
# Machine-word binary32 rounding (plan Phase 6, P108)

The rounding step of the binary32 kernels on `UInt64`: `narrowU` rounds a value `S * 2^(eB - 1024)`
whose significand has its leading bit at bit 62 to binary32 in a guest rounding mode, with
output flushing (unbounded-exponent tininess), and `narrowU_eq` states that it is `RjArith.Float.round`
of that exact value. The proof goes through `roundSigned_f32_norm`, the specification's rounding
of such a value written out by case (overflow, normal, flushed, subnormal).
-/

namespace RjIsa.Perf.Fp32

open RjArith RjArith.Float

/-! ## Rounding increments -/

/-- `roundsUp` on machine words. -/
@[inline] def roundsUpU (mode : RoundingMode) (neg : Bool) (kept rest half : UInt64) : Bool :=
  match mode with
  | .nearestEven => rest > half || (rest == half && kept &&& 1 == 1)
  | .nearestUp => rest > half || (rest == half && rest != 0 && !neg)
  | .towardPos => rest != 0 && !neg
  | .towardNeg => rest != 0 && neg
  | .towardZero => false

theorem beq_toNat (x y : UInt64) : (x == y) = (x.toNat == y.toNat) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact UInt64.toNat_inj.symm

theorem roundsUpU_eq (mode : RoundingMode) (neg : Bool) (kept rest half : UInt64) :
    roundsUpU mode neg kept rest half = roundsUp mode neg kept.toNat rest.toNat half.toNat := by
  have h1 : (kept &&& 1 == 1) = (kept.toNat % 2 == 1) := by
    rw [beq_toNat, UInt64.toNat_and]
    show (kept.toNat &&& 1 == 1) = _
    rw [Nat.and_one_is_mod]
  have h0 : (rest != 0) = (rest.toNat != 0) := by
    simp only [bne, beq_toNat]; rfl
  cases mode <;>
    simp only [roundsUpU, roundsUp, h1, h0, beq_toNat, gt_iff_lt, UInt64.lt_iff_toNat_lt]

/-- With a half unit above the whole value, nothing below the unit rounds to nearest. -/
theorem roundsUp_zero_of_lt (mode : RoundingMode) (neg : Bool) {S h h' : Nat}
    (h1 : S < h) (h2 : S < h') : roundsUp mode neg 0 S h = roundsUp mode neg 0 S h' := by
  have a1 : ¬ h < S := by omega
  have a2 : ¬ h' < S := by omega
  have a3 : S ≠ h := by omega
  have a4 : S ≠ h' := by omega
  have b3 : (S == h) = false := by simp [a3]
  have b4 : (S == h') = false := by simp [a4]
  cases mode <;> simp [roundsUp, a1, a2, b3, b4]

/-! ## The specification's rounding of a normalized value -/

theorem f32_manBits : Format.f32.manBits = 23 := rfl
theorem f32_subnormals : Format.f32.subnormals = true := rfl
theorem f32_emin : Format.f32.emin = -126 := by decide
theorem f32_bias : Format.f32.bias = 127 := rfl
theorem f32_hidden : Format.f32.hidden = 2 ^ 23 := rfl
theorem f32_maxFinite : Format.f32.maxFinite = ⟨false, 2 ^ 24 - 1, 104⟩ := by
  rw [Format.isIeee_f32.maxFinite_eq]
  simp only [Exact.mk.injEq, true_and]
  exact ⟨by decide, by decide⟩

theorem f32_zeroBits (neg : Bool) : Format.f32.zeroBits neg = Format.f32.encode neg 0 := by
  cases neg <;> rfl

theorem f32_overflowBits (o : RoundOpts) (ho : o.overflow = .ieee) (neg : Bool) :
    Format.f32.overflowBits o neg =
      Format.f32.encode neg (if o.mode.overflowsToInf neg then 0x7f800000 else 0x7f7fffff) := by
  unfold Format.overflowBits
  rw [ho]
  cases o.mode.overflowsToInf neg <;> rfl

theorem cmpAbs_gt_of_top_lt {x y : Exact} (hx : x.sig ≠ 0) (hy : y.sig ≠ 0) (h : y.top < x.top) :
    x.cmpAbs y = .gt := by
  unfold Exact.cmpAbs; simp [hx, hy, h, show ¬ x.top < y.top by omega]

/-- The overflow test of `roundSigned` for a significand of 24 bits, or `2^24` after a carry. -/
theorem cmpAbs_maxFinite (neg : Bool) {m : Nat} (e : Int) (h1 : 2 ^ 23 ≤ m) (h2 : m ≤ 2 ^ 24) :
    ((⟨neg, m, e⟩ : Exact).cmpAbs Format.f32.maxFinite == .gt) =
      decide (104 < e ∨ (e = 104 ∧ m = 2 ^ 24)) := by
  rw [f32_maxFinite]
  have hm0 : m ≠ 0 := by omega
  have hM0 : (2 : Nat) ^ 24 - 1 ≠ 0 := by decide
  have hbM : bitLen (2 ^ 24 - 1) = 24 := bitLen_eq_of (b := 23) (by decide) (by decide)
  have htM : (⟨false, 2 ^ 24 - 1, 104⟩ : Exact).top = 128 := by simp [Exact.top, hbM]
  have hF : ∀ c : Ordering, c ≠ .gt → (c == .gt) = false := by
    intro c hc; cases c <;> simp_all
  by_cases hm : m = 2 ^ 24
  · subst hm
    have hb : bitLen (2 ^ 24) = 25 := bitLen_eq_of (b := 24) (by omega) (by omega)
    have ht : (⟨neg, 2 ^ 24, e⟩ : Exact).top = e + 25 := by simp [Exact.top, hb]
    by_cases hlt : e < 103
    · rw [Format.cmpAbs_of_top_lt hm0 hM0 (by rw [ht, htM]; omega), hF _ (by decide)]
      symm; rw [decide_eq_false_iff_not]; omega
    by_cases hgt : 103 < e
    · rw [cmpAbs_gt_of_top_lt hm0 hM0 (by rw [ht, htM]; omega)]
      symm; rw [show (Ordering.gt == Ordering.gt) = true from rfl, decide_eq_true_iff]; omega
    have he : e = 103 := by omega
    subst he
    cases neg <;> decide +kernel
  · have hb : bitLen m = 24 := bitLen_eq_of (b := 23) h1 (by omega)
    have ht : (⟨neg, m, e⟩ : Exact).top = e + 24 := by simp [Exact.top, hb]
    by_cases hlt : e < 104
    · rw [Format.cmpAbs_of_top_lt hm0 hM0 (by rw [ht, htM]; omega), hF _ (by decide)]
      symm; rw [decide_eq_false_iff_not]; omega
    by_cases hgt : 104 < e
    · rw [cmpAbs_gt_of_top_lt hm0 hM0 (by rw [ht, htM]; omega)]
      symm; rw [show (Ordering.gt == Ordering.gt) = true from rfl, decide_eq_true_iff]; omega
    have he : e = 104 := by omega
    subst he
    have hc := Format.cmpAbs_ne_gt_of_exp_eq (x := ⟨neg, m, 104⟩) (y := ⟨false, 2 ^ 24 - 1, 104⟩)
      hm0 hM0 rfl (show m ≤ 2 ^ 24 - 1 by omega)
    rw [hF _ hc]
    symm; rw [decide_eq_false_iff_not]; omega

/-- The specification's binary32 rounding of `S * 2^E` with `2^62 ≤ S < 2^63`, case by case:
overflow, normal, flushed (tiny), subnormal. -/
theorem roundSigned_f32_norm (o : RoundOpts) (ho : o.overflow = .ieee)
    (ht : o.tininess = .unboundedExponent) (neg : Bool) {S : Nat} (E : Int)
    (hlo : 2 ^ 62 ≤ S) (hhi : S < 2 ^ 63) :
    (roundSigned .f32 o ⟨neg, S, E⟩).bits =
      let K := S / 2 ^ 39
      let MU := K + (if roundsUp o.mode neg K (S % 2 ^ 39) (2 ^ 38) then 1 else 0)
      if 104 < E + 39 ∨ (E + 39 = 104 ∧ MU = 2 ^ 24) then
        Format.f32.encode neg (if o.mode.overflowsToInf neg then 0x7f800000 else 0x7f7fffff)
      else if -149 ≤ E + 39 then Format.f32.encode neg ((E + 188).toNat * 2 ^ 23 + MU)
      else if o.flushOutput && (E < -189 ∨ MU < 2 ^ 24) then Format.f32.encode neg 0
      else
        let s := (-149 - E).toNat
        Format.f32.encode neg
          (S / 2 ^ s + (if roundsUp o.mode neg (S / 2 ^ s) (S % 2 ^ s) (2 ^ (s - 1)) then 1 else 0)) := by
  have hS0 : S ≠ 0 := by omega
  have hlen : bitLen S = 63 := bitLen_eq_of (b := 62) hlo hhi
  have hK1 : 2 ^ 23 ≤ S / 2 ^ 39 := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).2 (by omega)
  have hK2 : S / 2 ^ 39 < 2 ^ 24 := Nat.div_lt_of_lt_mul (by omega)
  generalize hMU : S / 2 ^ 39 + (if roundsUp o.mode neg (S / 2 ^ 39) (S % 2 ^ 39) (2 ^ 38) then 1
    else 0) = MU
  have hMU1 : 2 ^ 23 ≤ MU := by rw [← hMU]; split <;> omega
  have hMU2 : MU ≤ 2 ^ 24 := by rw [← hMU]; split <;> omega
  have hrU : roundMag o.mode neg S E (E + (63 : Nat) - 1 - (23 : Nat)) = (MU, S % 2 ^ 39 != 0) := by
    rw [roundMag_of_lt _ _ _ (by omega), show (E + (63 : Nat) - 1 - (23 : Nat) - E).toNat = 39 by
      omega]
    simp only [roundShift, hMU, Nat.add_one_sub_one]
  have hbMU : (bitLen MU = 24 ∧ MU < 2 ^ 24) ∨ (bitLen MU = 25 ∧ MU = 2 ^ 24) := by
    by_cases hm : MU = 2 ^ 24
    · right; subst hm; exact ⟨bitLen_eq_of (b := 24) (by omega) (by omega), rfl⟩
    · left; exact ⟨bitLen_eq_of (b := 23) hMU1 (by omega), by omega⟩
  unfold roundSigned
  simp only [hS0, ↓reduceIte, Exact.top, hlen, f32_manBits, hrU, f32_subnormals, f32_emin,
    f32_bias, f32_hidden, cmpAbs_maxFinite neg _ hMU1 hMU2, ht, Bool.not_true,
    Bool.false_and, Bool.false_eq_true, hMU]
  by_cases hov : 104 < E + 39 ∨ (E + 39 = 104 ∧ MU = 2 ^ 24)
  · have hov' : 104 < E + (63 : Nat) - 1 - (23 : Nat) ∨
        (E + (63 : Nat) - 1 - (23 : Nat) = 104 ∧ MU = 2 ^ 24) := by omega
    simp only [hov, hov', decide_true, ↓reduceIte, f32_overflowBits o ho]
  have hov' : ¬ (104 < E + (63 : Nat) - 1 - (23 : Nat) ∨
      (E + (63 : Nat) - 1 - (23 : Nat) = 104 ∧ MU = 2 ^ 24)) := by omega
  simp only [hov, hov', decide_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hn : -149 ≤ E + 39
  · -- normal: the delivered quantum is the unbounded one
    have hq : max (E + (63 : Nat) - 1 - (23 : Nat)) (-126 - (23 : Nat)) =
        E + (63 : Nat) - 1 - (23 : Nat) := by omega
    have htiny : ¬ (E + (63 : Nat) - 1 - (23 : Nat) + (bitLen MU : Int) - 1 < -126) := by
      rcases hbMU with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> omega
    have hm0 : MU ≠ 0 := by omega
    simp only [hn, ↓reduceIte, hq, hrU, htiny, decide_false, Bool.and_false, Bool.false_eq_true,
      hm0]
    congr 1
    have : 0 ≤ E + 188 := by omega
    omega
  · -- subnormal
    have hq : max (E + (63 : Nat) - 1 - (23 : Nat)) (-126 - (23 : Nat)) = -149 := by omega
    have hlt : E < -149 := by omega
    have htiny : (E + (63 : Nat) - 1 - (23 : Nat) + (bitLen MU : Int) - 1 < -126) ↔
        (E < -189 ∨ MU < 2 ^ 24) := by
      rcases hbMU with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> omega
    simp only [hn, ↓reduceIte, hq, roundMag_of_lt o.mode neg S hlt, roundShift, htiny]
    generalize (S / 2 ^ (-149 - E).toNat + if roundsUp o.mode neg (S / 2 ^ (-149 - E).toNat)
      (S % 2 ^ (-149 - E).toNat) (2 ^ ((-149 - E).toNat - 1)) then 1 else 0) = m
    by_cases hf : (o.flushOutput && decide (E < -189 ∨ MU < 2 ^ 24)) = true
    · simp only [hf, ↓reduceIte, f32_zeroBits]
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte, f32_zeroBits]
    simp only [hm, ↓reduceIte]
    refine congrArg (Format.f32.encode neg) ?_
    omega

/-! ## Narrowing on machine words -/

theorem ite_pos {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_neg {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

theorem round_f32 (o : RoundOpts) (x : Exact) : round .f32 o x = roundSigned .f32 o x := by
  unfold round; rfl

/-- The sign bit of a binary32 encoding in a 64-bit word. -/
@[inline] def signW (neg : Bool) : UInt64 := if neg then 0x80000000 else 0

theorem signW_add_toNat (neg : Bool) {X : UInt64} (h : X.toNat < 2 ^ 31) :
    (signW neg + X).toNat = (if neg then 2 ^ 31 else 0) + X.toNat := by
  rw [UInt64.toNat_add]
  cases neg
  · show (0 + X.toNat) % 2 ^ 64 = 0 + X.toNat; omega
  · show (2 ^ 31 + X.toNat) % 2 ^ 64 = 2 ^ 31 + X.toNat; omega

theorem signW_toNat (neg : Bool) : (signW neg).toNat = (if neg then 2 ^ 31 else 0) := by
  cases neg <;> rfl

theorem encode_f32_toNat (neg : Bool) {m : Nat} (hm : m < 2 ^ 31) :
    (Format.f32.encode neg m).toNat = (if neg then 2 ^ 31 else 0) + m := by
  unfold Format.encode
  rw [BitVec.toNat_ofNat]
  show ((if neg then 2 ^ 31 else 0) + m % 2 ^ 31) % 2 ^ 32 = _
  rw [Nat.mod_eq_of_lt hm]
  cases neg
  · show (0 + m) % 2 ^ 32 = 0 + m; omega
  · show (2 ^ 31 + m) % 2 ^ 32 = 2 ^ 31 + m; omega

/-- Round `S * 2^(eB - 1024)`, `2^62 ≤ S < 2^63`, to binary32 in mode `rm` with output flushing
`flush` (unbounded-exponent tininess); the encoding in the low 32 bits. -/
def narrowU (neg : Bool) (S eB : UInt64) (rm : RoundingMode) (flush : Bool) : UInt64 :=
  let kept := S >>> 39
  let mU := kept + (if roundsUpU rm neg kept (S &&& 0x7fffffffff) 0x4000000000 then 1 else 0)
  if 1090 ≤ eB ∨ (eB = 1089 ∧ mU = 0x1000000) then
    signW neg + (if rm.overflowsToInf neg then 0x7f800000 else 0x7f7fffff)
  else if 836 ≤ eB then signW neg + (((eB - 836) <<< 23) + mU)
  else if flush = true ∧ (eB < 835 ∨ mU < 0x1000000) then signW neg
  else
    let s := 875 - eB
    signW neg + (if 64 ≤ s then (if roundsUpU rm neg 0 S 0x8000000000000000 then 1 else 0 : UInt64)
      else
        let k := S >>> s
        k + (if roundsUpU rm neg k (S &&& ((1 <<< s) - 1)) (1 <<< (s - 1)) then 1 else 0 : UInt64))

theorem narrowU_eq (neg : Bool) (S eB : UInt64) (rm : RoundingMode) (flush : Bool)
    (hlo : 2 ^ 62 ≤ S.toNat) (hhi : S.toNat < 2 ^ 63) :
    (narrowU neg S eB rm flush).toNat =
      (round .f32 { mode := rm, flushOutput := flush }
        ⟨neg, S.toNat, (eB.toNat : Int) - 1024⟩).bits.toNat := by
  rw [round_f32, roundSigned_f32_norm _ rfl rfl neg _ hlo hhi]
  dsimp only
  have hk : (S >>> 39).toNat = S.toNat / 2 ^ 39 := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have hr : (S &&& 0x7fffffffff).toNat = S.toNat % 2 ^ 39 := by
    rw [UInt64.toNat_and, show (0x7fffffffff : UInt64).toNat = 2 ^ 39 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hK2 : S.toNat / 2 ^ 39 < 2 ^ 24 := Nat.div_lt_of_lt_mul (by omega)
  generalize hMU : S.toNat / 2 ^ 39 + (if roundsUp rm neg (S.toNat / 2 ^ 39) (S.toNat % 2 ^ 39)
    (2 ^ 38) then 1 else 0) = MU
  have hMU2 : MU ≤ 2 ^ 24 := by rw [← hMU]; split <;> omega
  have hmU : ((S >>> 39) + (if roundsUpU rm neg (S >>> 39) (S &&& 0x7fffffffff) 0x4000000000
      then 1 else 0)).toNat = MU := by
    rw [← hMU, roundsUpU_eq, hk, hr, UInt64.toNat_add,
      show (0x4000000000 : UInt64).toNat = 2 ^ 38 from rfl]
    split <;> simp only [UInt64.toNat_one, UInt64.toNat_zero, hk] <;> omega
  unfold narrowU
  dsimp only
  generalize ((S >>> 39) + (if roundsUpU rm neg (S >>> 39) (S &&& 0x7fffffffff) 0x4000000000
      then 1 else 0)) = mU at hmU
  have e1090 : (1090 ≤ eB) ↔ 1090 ≤ eB.toNat := UInt64.le_iff_toNat_le
  have e1089 : (eB = 1089) ↔ eB.toNat = 1089 := UInt64.toNat_inj.symm
  have emU : (mU = 0x1000000) ↔ MU = 2 ^ 24 := by rw [← UInt64.toNat_inj, hmU]; rfl
  have e836 : (836 ≤ eB) ↔ 836 ≤ eB.toNat := UInt64.le_iff_toNat_le
  have e835 : (eB < 835) ↔ eB.toNat < 835 := UInt64.lt_iff_toNat_lt
  have emU' : (mU < 0x1000000) ↔ MU < 2 ^ 24 := by rw [UInt64.lt_iff_toNat_lt, hmU]; rfl
  by_cases hov : 1090 ≤ eB.toNat ∨ (eB.toNat = 1089 ∧ MU = 2 ^ 24)
  · rw [ite_pos (by rw [e1090, e1089, emU]; exact hov),
      ite_pos (by omega : 104 < (eB.toNat : Int) - 1024 + 39 ∨
        ((eB.toNat : Int) - 1024 + 39 = 104 ∧ MU = 2 ^ 24))]
    cases rm.overflowsToInf neg <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [signW_add_toNat neg (by decide), encode_f32_toNat neg (by decide)] <;> rfl
  rw [ite_neg (by rw [e1090, e1089, emU]; exact hov),
    ite_neg (by omega : ¬ (104 < (eB.toNat : Int) - 1024 + 39 ∨
      ((eB.toNat : Int) - 1024 + 39 = 104 ∧ MU = 2 ^ 24)))]
  by_cases hn : 836 ≤ eB.toNat
  · rw [ite_pos (e836.2 hn), ite_pos (by omega : -149 ≤ (eB.toNat : Int) - 1024 + 39)]
    have hsub : (eB - 836).toNat = eB.toNat - 836 := UInt64.toNat_sub_of_le _ _ (e836.2 hn)
    have hsh : ((eB - 836) <<< 23).toNat = (eB.toNat - 836) * 2 ^ 23 := by
      rw [UInt64.toNat_shiftLeft, hsub, Nat.shiftLeft_eq]
      show (eB.toNat - 836) * 2 ^ 23 % 2 ^ 64 = _
      apply Nat.mod_eq_of_lt; omega
    have hX : (((eB - 836) <<< 23) + mU).toNat = (eB.toNat - 836) * 2 ^ 23 + MU := by
      rw [UInt64.toNat_add, hsh, hmU]; apply Nat.mod_eq_of_lt; omega
    rw [signW_add_toNat neg (by rw [hX]; omega), hX,
      encode_f32_toNat neg (by omega)]
    have : ((eB.toNat : Int) - 1024 + 188).toNat = eB.toNat - 836 := by omega
    rw [this]
  rw [ite_neg (by rw [e836]; exact hn), ite_neg (by omega : ¬ (-149 ≤ (eB.toNat : Int) - 1024 + 39))]
  by_cases hf : flush = true ∧ (eB.toNat < 835 ∨ MU < 2 ^ 24)
  · rw [ite_pos (show flush = true ∧ (eB < 835 ∨ mU < 0x1000000) by rw [e835, emU']; exact hf),
      ite_pos (show (flush && decide ((eB.toNat : Int) - 1024 < -189 ∨ MU < 2 ^ 24)) = true by
        simp only [hf.1, Bool.true_and, decide_eq_true_eq]; omega)]
    rw [signW_toNat, encode_f32_toNat neg (by decide)]
    rfl
  rw [ite_neg (show ¬ (flush = true ∧ (eB < 835 ∨ mU < 0x1000000)) by rw [e835, emU']; exact hf),
    ite_neg (show ¬ ((flush && decide ((eB.toNat : Int) - 1024 < -189 ∨ MU < 2 ^ 24)) = true) by
      cases hfl : flush
      · simp
      · simp only [Bool.true_and, decide_eq_true_eq]; rw [hfl] at hf; simp at hf; omega)]
  have hs : (875 - eB).toNat = 875 - eB.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by show eB.toNat ≤ 875; omega))
  have hs' : (-149 - ((eB.toNat : Int) - 1024)).toNat = 875 - eB.toNat := by omega
  rw [hs']
  generalize hsv : 875 - eB = s at hs
  have hs40 : 40 ≤ s.toNat := by omega
  have e64 : (64 ≤ s) ↔ 64 ≤ s.toNat := UInt64.le_iff_toNat_le
  by_cases h64 : 64 ≤ s.toNat
  · rw [ite_pos (show 64 ≤ s from e64.2 h64)]
    have hlt : S.toNat < 2 ^ (875 - eB.toNat) :=
      Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega))
    have hlt' : S.toNat < 2 ^ (875 - eB.toNat - 1) :=
      Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, roundsUpU_eq,
      roundsUp_zero_of_lt rm neg (h' := 2 ^ 63) hlt' hhi,
      show (0 : UInt64).toNat = 0 from rfl,
      show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl]
    have hX : ((if roundsUp rm neg 0 S.toNat (2 ^ 63) then 1 else 0 : UInt64)).toNat =
        (if roundsUp rm neg 0 S.toNat (2 ^ 63) then 1 else 0) := by
      cases roundsUp rm neg 0 S.toNat (2 ^ 63) <;> rfl
    rw [signW_add_toNat neg (by rw [hX]; split <;> decide), hX,
      encode_f32_toNat neg (by split <;> omega), Nat.zero_add]
  rw [ite_neg (show ¬ (64 ≤ s) from by rw [e64]; exact h64)]
  have hsN : s.toNat = 875 - eB.toNat := hs
  have hk' : (S >>> s).toNat = S.toNat / 2 ^ (875 - eB.toNat) := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), hsN]
  have hone : ((1 : UInt64) <<< s).toNat = 2 ^ (875 - eB.toNat) := by
    rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (show s.toNat < 64 by omega), hsN,
      Nat.shiftLeft_eq, UInt64.toNat_one, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hmask : (S &&& ((1 <<< s) - 1)).toNat = S.toNat % 2 ^ (875 - eB.toNat) := by
    rw [UInt64.toNat_and, UInt64.toNat_sub_of_le _ _
      (UInt64.le_iff_toNat_le.2 (by rw [hone, UInt64.toNat_one]; exact Nat.two_pow_pos _)),
      hone, UInt64.toNat_one, Nat.and_two_pow_sub_one_eq_mod]
  have hhalf : ((1 : UInt64) <<< (s - 1)).toNat = 2 ^ (875 - eB.toNat - 1) := by
    have : (s - 1).toNat = 875 - eB.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
        rw [UInt64.toNat_one]; omega)), UInt64.toNat_one, hsN]
    rw [UInt64.toNat_shiftLeft, this, Nat.mod_eq_of_lt (show 875 - eB.toNat - 1 < 64 by omega),
      Nat.shiftLeft_eq, UInt64.toNat_one, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hq : S.toNat / 2 ^ (875 - eB.toNat) < 2 ^ 23 :=
    Nat.div_lt_of_lt_mul (by
      rw [← Nat.pow_add]
      exact Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega)))
  have hX : ((S >>> s) + (if roundsUpU rm neg (S >>> s) (S &&& ((1 <<< s) - 1)) (1 <<< (s - 1))
      then 1 else 0)).toNat = S.toNat / 2 ^ (875 - eB.toNat) + (if roundsUp rm neg
        (S.toNat / 2 ^ (875 - eB.toNat)) (S.toNat % 2 ^ (875 - eB.toNat))
        (2 ^ (875 - eB.toNat - 1)) then 1 else 0) := by
    rw [roundsUpU_eq, hk', hmask, hhalf, UInt64.toNat_add]
    split
    · show (_ + 1) % 2 ^ 64 = _ + 1; omega
    · show (_ + 0) % 2 ^ 64 = _ + 0; omega
  rw [signW_add_toNat neg (by rw [hX]; split <;> omega), hX,
    encode_f32_toNat neg (by split <;> omega)]

end RjIsa.Perf.Fp32
