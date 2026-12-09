-- SPDX-License-Identifier: MIT
import RjIsa.Perf.Fp32Round

/-!
# Machine-word binary32 FMA core (plan Phase 6, P108)

`fmaFiniteU` computes the binary32 rounding of `a * b + c` for three binary32 encodings on
`UInt64` words: the integer algorithm of `RjArith.Float.fmaFiniteRoundOdd` (decode, normalize the
product and the addend to bit 61, align with a sticky bit, add), then `narrowU` in place of the
round-to-odd packing. `fmaFiniteU_eq` states that it is the specification's rounding of
`Exact.fma` of the encodings' values (all encodings: exponent field 255 decodes like a normal one).
Scales are biased by 1024 (`value = sig * 2^(eB - 1024)`); every scale stays in `[603, 1235]`.
-/

namespace RjIsa.Perf.Fp32

open RjArith RjArith.Float

/-! ## Decoding -/

theorem toNat_eq_zero_iff (v : UInt64) : v = 0 ↔ v.toNat = 0 := by
  rw [← UInt64.toNat_inj]; rfl


/-- Significand and biased scale of binary32 bits (`fmaDecode` with the scale biased by 1024). -/
@[inline] def decodeU (x : UInt32) : UInt64 × UInt64 :=
  let x := x.toUInt64
  let e := (x >>> (23 : UInt64)) &&& (0xff : UInt64)
  let f := x &&& (0x7fffff : UInt64)
  if e ≠ 0 then (f ||| 0x800000, e + 874) else (f, 875)

theorem decodeU_eq (x : UInt32) :
    (decodeU x).1.toNat = (fmaDecode x.toNat).1 ∧
      ((decodeU x).2.toNat : Int) = (fmaDecode x.toNat).2 + 1024 ∧
      875 ≤ (decodeU x).2.toNat ∧ (decodeU x).2.toNat ≤ 1129 := by
  have he : ((x.toUInt64 >>> (23 : UInt64)) &&& (0xff : UInt64)).toNat =
      (x.toNat >>> 23) &&& 255 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt32.toNat_toUInt64]; rfl
  have hf : (x.toUInt64 &&& (0x7fffff : UInt64)).toNat = x.toNat &&& 0x7fffff := by
    rw [UInt64.toNat_and, UInt32.toNat_toUInt64]; rfl
  have hle : (x.toNat >>> 23) &&& 255 ≤ 255 := Nat.and_le_right
  have e0 : ((x.toUInt64 >>> (23 : UInt64)) &&& (0xff : UInt64) ≠ 0) ↔
      (x.toNat >>> 23) &&& 255 ≠ 0 := by
    rw [ne_eq, ne_eq, toNat_eq_zero_iff, he]
  unfold decodeU fmaDecode
  dsimp only
  by_cases h : (x.toNat >>> 23) &&& 255 ≠ 0
  · rw [ite_pos (e0.2 h), ite_pos h]
    have hE : (((x.toUInt64 >>> (23 : UInt64)) &&& (0xff : UInt64)) + 874).toNat =
        ((x.toNat >>> 23) &&& 255) + 874 := by
      rw [UInt64.toNat_add, he, show (874 : UInt64).toNat = 874 from rfl]
      omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [UInt64.toNat_or, hf]; rfl
    · rw [hE]; dsimp only; omega
    · rw [hE]; omega
    · rw [hE]; omega
  · rw [ite_neg (fun h' => h (e0.1 h')), ite_neg h]
    refine ⟨hf, ?_, ?_, ?_⟩ <;> dsimp only <;> decide

theorem decodeU_fv (x : UInt32) :
    (decodeU x).1.toNat = (Format.f32.finiteValue x.toBitVec).sig ∧
      ((decodeU x).2.toNat : Int) = (Format.f32.finiteValue x.toBitVec).exp + 1024 ∧
      (decodeU x).1.toNat < 2 ^ 24 ∧ 875 ≤ (decodeU x).2.toNat ∧ (decodeU x).2.toNat ≤ 1129 := by
  obtain ⟨h1, h2, h3, h4⟩ := decodeU_eq x
  have hd := fmaDecode_eq x.toBitVec
  have hx : x.toNat = x.toBitVec.toNat := rfl
  rw [hx, hd] at h1 h2
  exact ⟨h1, h2, h1 ▸ Format.finiteValue_sig_lt .f32 x.toBitVec, h3, h4⟩

/-- The sign bit of binary32 bits. -/
@[inline] def signU (x : UInt32) : Bool := x >>> 31 ≠ 0

theorem signU_eq (x : UInt32) : signU x = x.toBitVec.msb := by
  unfold signU
  rw [BitVec.msb_eq_decide]
  have : (x >>> 31 ≠ 0) ↔ 2 ^ 31 ≤ x.toNat := by
    rw [ne_eq, ← UInt32.toNat_inj, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    show ¬ x.toNat / 2 ^ 31 = 0 ↔ _
    have := x.toNat_lt
    rw [Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)]
    omega
  exact decide_eq_decide.2 this

theorem signU_fv (x : UInt32) : signU x = (Format.f32.finiteValue x.toBitVec).neg := by
  rw [signU_eq, msb_eq_neg]; exact (Format.finiteValue_neg .f32 x.toBitVec).symm

/-! ## Normalization, alignment, sum -/

/-- `bitLenU64` without the final conversion. -/
@[inline] def bitLenW (x : UInt64) : UInt64 :=
  let s1 := bitLenShift 32 x
  let x1 := x >>> s1
  let s2 := bitLenShift 16 x1
  let x2 := x1 >>> s2
  let s3 := bitLenShift 8 x2
  let x3 := x2 >>> s3
  let s4 := bitLenShift 4 x3
  let x4 := x3 >>> s4
  let s5 := bitLenShift 2 x4
  let x5 := x4 >>> s5
  let s6 := bitLenShift 1 x5
  s1 + s2 + s3 + s4 + s5 + s6 + (x5 >>> s6)

theorem bitLenW_toNat (x : UInt64) : (bitLenW x).toNat = bitLen x.toNat := by
  rw [← bitLenU64_eq]; rfl

/-- `fmaNormalize` on words: shift a nonzero value below `2^62` left until its leading bit is
bit 61. -/
@[inline] def normU (v e : UInt64) : UInt64 × UInt64 :=
  if v = 0 then (v, e)
  else
    let s := 62 - bitLenW v
    (v <<< s, e - s)

theorem normU_eq (v e : UInt64) (E : Int) (hv : v.toNat < 2 ^ 62)
    (he : (e.toNat : Int) = E + 1024) (h62 : 62 ≤ e.toNat) :
    (normU v e).1.toNat = (fmaNormalize v.toNat E).1 ∧
      ((normU v e).2.toNat : Int) = (fmaNormalize v.toNat E).2 + 1024 ∧
      e.toNat - 62 ≤ (normU v e).2.toNat := by
  unfold normU fmaNormalize
  by_cases h0 : v.toNat = 0
  · rw [ite_pos ((toNat_eq_zero_iff v).2 h0), ite_pos h0]
    exact ⟨rfl, he, by dsimp only; omega⟩
  rw [ite_neg (fun h => h0 ((toNat_eq_zero_iff v).1 h)), ite_neg h0]
  dsimp only
  have hb := bitLenW_toNat v
  have hbl : bitLen v.toNat ≤ 62 := (bitLen_le_iff _ _).2 hv
  have hs : (62 - bitLenW v).toNat = 62 - bitLen v.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hb]; exact hbl)), hb]; rfl
  have hlt : v.toNat * 2 ^ (62 - bitLen v.toNat) < 2 ^ 62 := by
    have h1 := lt_two_pow_bitLen v.toNat
    calc v.toNat * 2 ^ (62 - bitLen v.toNat)
        < 2 ^ bitLen v.toNat * 2 ^ (62 - bitLen v.toNat) :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
      _ = 2 ^ 62 := by rw [← Nat.pow_add]; congr 1; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [UInt64.toNat_shiftLeft, hs, Nat.mod_eq_of_lt (by omega : 62 - bitLen v.toNat < 64),
      show 64 - bitLen v.toNat - 2 = 62 - bitLen v.toNat by omega, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hs]; omega)), hs]
    omega
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hs]; omega)), hs]
    omega

/-- `fmaShiftJam` on words. -/
@[inline] def shiftJamU (v t : UInt64) : UInt64 :=
  if t = 0 then v
  else if 64 ≤ t then (if v ≠ 0 then 1 else 0)
  else v >>> t ||| (if v <<< (64 - t) ≠ 0 then 1 else 0)

theorem shiftJamU_eq (v t : UInt64) : (shiftJamU v t).toNat = fmaShiftJam v.toNat t.toNat := by
  unfold shiftJamU fmaShiftJam
  by_cases h0 : t.toNat = 0
  · rw [ite_pos ((toNat_eq_zero_iff t).2 h0), ite_pos h0]
  rw [ite_neg (fun h => h0 ((toNat_eq_zero_iff t).1 h)), ite_neg h0]
  have e64 : (64 ≤ t) ↔ 64 ≤ t.toNat := UInt64.le_iff_toNat_le
  by_cases h64 : 64 ≤ t.toNat
  · rw [ite_pos (e64.2 h64), ite_pos h64]
    by_cases hv : v.toNat = 0
    · rw [ite_neg (show ¬ (v ≠ 0) from fun h => h ((toNat_eq_zero_iff v).2 hv))]
      simp [hv]
    · rw [ite_pos (show v ≠ 0 from fun h => hv ((toNat_eq_zero_iff v).1 h))]
      simp [hv]
  rw [ite_neg (fun h => h64 (e64.1 h)), ite_neg h64]
  have hsub : (64 - t).toNat = 64 - t.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by show t.toNat ≤ 64; omega))
  have hsh : (v <<< (64 - t)).toNat = v.toNat <<< (64 - t.toNat) % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft, hsub, Nat.mod_eq_of_lt (by omega : 64 - t.toNat < 64)]
  have hc : (v <<< (64 - t) ≠ 0) ↔ (v.toNat <<< (64 - t.toNat) % 2 ^ 64 ≠ 0) := by
    rw [ne_eq, toNat_eq_zero_iff, hsh]
  rw [UInt64.toNat_or, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt (by omega : t.toNat < 64)]
  by_cases hz : v.toNat <<< (64 - t.toNat) % 2 ^ 64 ≠ 0
  · rw [ite_pos (hc.2 hz)]
    simp [hz]
  · rw [ite_neg (fun h => hz (hc.1 h))]
    simp only [ne_eq, Decidable.not_not] at hz
    simp [hz]

/-- `fmaSignedSum` on words. -/
@[inline] def signedSumU (np nc : Bool) (P C : UInt64) : UInt64 × Bool :=
  if np == nc then (P + C, np)
  else if P > C then (P - C, np)
  else (C - P, if C > P then nc else false)

theorem signedSumU_eq (np nc : Bool) (P C : UInt64) (hP : P.toNat < 2 ^ 63) (hC : C.toNat < 2 ^ 63) :
    (signedSumU np nc P C).1.toNat = (fmaSignedSum np nc P.toNat C.toNat).1 ∧
      (signedSumU np nc P C).2 = (fmaSignedSum np nc P.toNat C.toNat).2 := by
  unfold signedSumU fmaSignedSum
  have egt : (P > C) ↔ C.toNat < P.toNat := UInt64.lt_iff_toNat_lt
  have egt' : (C > P) ↔ P.toNat < C.toNat := UInt64.lt_iff_toNat_lt
  by_cases hs : (np == nc) = true
  · rw [ite_pos hs, ite_pos hs]
    exact ⟨by rw [UInt64.toNat_add]; omega, rfl⟩
  rw [ite_neg hs, ite_neg hs]
  by_cases hg : C.toNat < P.toNat
  · rw [ite_pos (egt.2 hg), ite_pos (show P.toNat > C.toNat from hg)]
    exact ⟨UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), rfl⟩
  · rw [ite_neg (fun h => hg (egt.1 h)), ite_neg (show ¬ P.toNat > C.toNat from hg)]
    refine ⟨UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), ?_⟩
    by_cases hg' : P.toNat < C.toNat
    · rw [ite_pos (egt'.2 hg'), ite_pos (show C.toNat > P.toNat from hg')]
    · rw [ite_neg (fun h => hg' (egt'.1 h)), ite_neg (show ¬ C.toNat > P.toNat from hg')]

/-- `fmaAlignedSum` on words, scales biased by 1024. -/
@[inline] def alignedSumU (np nc : Bool) (P eP C eC : UInt64) : UInt64 × Bool × UInt64 :=
  let e := if P = 0 then eC else if C = 0 then eP else if eP > eC then eP else eC
  let P := if P ≠ 0 then shiftJamU P (e - eP) else P
  let C := if C ≠ 0 then shiftJamU C (e - eC) else C
  let s := signedSumU np nc P C
  (s.1, s.2, e)

theorem alignedSumU_eq (np nc : Bool) (P eP C eC : UInt64) (EP EC : Int)
    (hP : P.toNat < 2 ^ 62) (hC : C.toNat < 2 ^ 62)
    (heP : (eP.toNat : Int) = EP + 1024) (heC : (eC.toNat : Int) = EC + 1024) :
    (alignedSumU np nc P eP C eC).1.toNat = (fmaAlignedSum np nc P.toNat EP C.toNat EC).1 ∧
      (alignedSumU np nc P eP C eC).2.1 = (fmaAlignedSum np nc P.toNat EP C.toNat EC).2.1 ∧
      ((alignedSumU np nc P eP C eC).2.2.toNat : Int) =
        (fmaAlignedSum np nc P.toNat EP C.toNat EC).2.2 + 1024 ∧
      min eP.toNat eC.toNat ≤ (alignedSumU np nc P eP C eC).2.2.toNat := by
  have eP0 := toNat_eq_zero_iff P
  have eC0 := toNat_eq_zero_iff C
  have egt : (eP > eC) ↔ eC.toNat < eP.toNat := UInt64.lt_iff_toNat_lt
  -- the common scale
  obtain ⟨e, E, hee, hE, hle, hEe, hmin⟩ : ∃ (e : UInt64) (E : Int),
      (if P = 0 then eC else if C = 0 then eP else if eP > eC then eP else eC) = e ∧
      (if P.toNat = 0 then EC else if C.toNat = 0 then EP else if EP > EC then EP else EC) = E ∧
      ((P.toNat ≠ 0 → EP ≤ E) ∧ (C.toNat ≠ 0 → EC ≤ E)) ∧ (e.toNat : Int) = E + 1024 ∧
      min eP.toNat eC.toNat ≤ e.toNat := by
    by_cases hp : P.toNat = 0
    · refine ⟨eC, EC, by rw [ite_pos (eP0.2 hp)], by rw [ite_pos hp], ⟨fun h => absurd hp h,
        fun _ => Int.le_refl _⟩, heC, Nat.min_le_right _ _⟩
    by_cases hc : C.toNat = 0
    · refine ⟨eP, EP, by rw [ite_neg (fun h => hp (eP0.1 h)), ite_pos (eC0.2 hc)],
        by rw [ite_neg hp, ite_pos hc], ⟨fun _ => Int.le_refl _, fun h => absurd hc h⟩, heP,
        Nat.min_le_left _ _⟩
    by_cases hg : EC < EP
    · refine ⟨eP, EP, by rw [ite_neg (fun h => hp (eP0.1 h)), ite_neg (fun h => hc (eC0.1 h)),
        ite_pos (egt.2 (by omega))], by rw [ite_neg hp, ite_neg hc, ite_pos (show EP > EC from hg)],
        ⟨fun _ => Int.le_refl _, fun _ => Int.le_of_lt hg⟩, heP, Nat.min_le_left _ _⟩
    · refine ⟨eC, EC, by rw [ite_neg (fun h => hp (eP0.1 h)), ite_neg (fun h => hc (eC0.1 h)),
        ite_neg (fun h => hg (by have := egt.1 h; omega))],
        by rw [ite_neg hp, ite_neg hc, ite_neg (show ¬ EP > EC from hg)],
        ⟨fun _ => by omega, fun _ => Int.le_refl _⟩, heC, Nat.min_le_right _ _⟩
  -- the shifted terms
  have hjam : ∀ (X eX : UInt64) (EX : Int), X.toNat < 2 ^ 62 → (eX.toNat : Int) = EX + 1024 →
      (X.toNat ≠ 0 → EX ≤ E) →
      (if X ≠ 0 then shiftJamU X (e - eX) else X).toNat =
        (if X.toNat ≠ 0 then fmaShiftJam X.toNat (E - EX).toNat else X.toNat) ∧
      (if X ≠ 0 then shiftJamU X (e - eX) else X).toNat < 2 ^ 62 := by
    intro X eX EX hX heX hEX
    by_cases hx : X.toNat = 0
    · rw [ite_neg (show ¬ (X ≠ 0) from fun h => h ((toNat_eq_zero_iff X).2 hx)),
        ite_neg (show ¬ (X.toNat ≠ 0) from fun h => h hx)]
      exact ⟨rfl, hX⟩
    rw [ite_pos (show X ≠ 0 from fun h => hx ((toNat_eq_zero_iff X).1 h)),
      ite_pos (show X.toNat ≠ 0 from hx), shiftJamU_eq]
    have hle' := hEX hx
    have hsub : (e - eX).toNat = (E - EX).toNat :=
      by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]; omega
    rw [hsub]
    refine ⟨rfl, ?_⟩
    rw [fmaShiftJam_eq (by omega)]
    exact Nat.lt_of_le_of_lt (jam_le _ _) hX
  obtain ⟨hP1, hP2⟩ := hjam P eP EP hP heP hle.1
  obtain ⟨hC1, hC2⟩ := hjam C eC EC hC heC hle.2
  have hs := signedSumU_eq np nc (if P ≠ 0 then shiftJamU P (e - eP) else P)
    (if C ≠ 0 then shiftJamU C (e - eC) else C) (by omega) (by omega)
  rw [hP1, hC1] at hs
  unfold alignedSumU fmaAlignedSum
  dsimp only
  rw [hee, hE]
  exact ⟨hs.1, hs.2, hEe, hmin⟩

/-! ## The finite FMA -/

/-- Signed zero or narrowing of an aligned sum: the leading bit moved to bit 62. -/
@[inline] def finishU (r : UInt64 × Bool × UInt64) (zneg : Bool) (rm : RoundingMode)
    (flush : Bool) : UInt64 :=
  if r.1 = 0 then signW zneg
  else
    let k := 63 - bitLenW r.1
    narrowU r.2.1 (r.1 <<< k) (r.2.2 - k) rm flush

theorem finishU_eq (r : UInt64 × Bool × UInt64) (zneg : Bool) (rm : RoundingMode) (flush : Bool)
    (h0 : r.1.toNat ≠ 0) (h63 : r.1.toNat < 2 ^ 63) (he : 63 ≤ r.2.2.toNat) :
    (finishU r zneg rm flush).toNat =
      (round .f32 { mode := rm, flushOutput := flush }
        ⟨r.2.1, r.1.toNat, (r.2.2.toNat : Int) - 1024⟩).bits.toNat := by
  unfold finishU
  rw [ite_neg (fun h => h0 ((toNat_eq_zero_iff _).1 h))]
  dsimp only
  have hb := bitLenW_toNat r.1
  have hbl : bitLen r.1.toNat ≤ 63 := (bitLen_le_iff _ _).2 h63
  have hbp : 1 ≤ bitLen r.1.toNat := bitLen_pos h0
  have hk : (63 - bitLenW r.1).toNat = 63 - bitLen r.1.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hb]; exact hbl)), hb]; rfl
  have hlen := bitLen_mul_two_pow h0 (63 - bitLen r.1.toNat)
  have hSv : (r.1 <<< (63 - bitLenW r.1)).toNat = r.1.toNat * 2 ^ (63 - bitLen r.1.toNat) := by
    rw [UInt64.toNat_shiftLeft, hk, Nat.mod_eq_of_lt (by omega : 63 - bitLen r.1.toNat < 64),
      Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    exact Nat.lt_of_lt_of_le ((bitLen_le_iff _ _).1 (Nat.le_of_eq hlen))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hS1 : 2 ^ 62 ≤ (r.1 <<< (63 - bitLenW r.1)).toNat := by
    rw [hSv]; exact lt_bitLen_iff.1 (by omega)
  have hS2 : (r.1 <<< (63 - bitLenW r.1)).toNat < 2 ^ 63 := by
    rw [hSv]; exact (bitLen_le_iff _ _).1 (by omega)
  rw [narrowU_eq _ _ _ rm flush hS1 hS2, hSv]
  have heB : (r.2.2 - (63 - bitLenW r.1)).toNat = r.2.2.toNat - (63 - bitLen r.1.toNat) := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hk]; omega)), hk]
  rw [heB]
  have hres : (⟨r.2.1, r.1.toNat * 2 ^ (63 - bitLen r.1.toNat),
      ((r.2.2.toNat - (63 - bitLen r.1.toNat) : Nat) : Int) - 1024⟩ : Exact) =
      (⟨r.2.1, r.1.toNat, (r.2.2.toNat : Int) - 1024⟩ : Exact).rescale
        (((r.2.2.toNat - (63 - bitLen r.1.toNat) : Nat) : Int) - 1024) := by
    unfold Exact.rescale
    dsimp only
    congr 3
    omega
  rw [hres, round_rescale _ _ (by dsimp only; omega)]

/-- The zero sign of an exact sum (`Exact.add`): a same-sign sum keeps the sign, a cancellation
is `-0` only toward −∞. -/
@[inline] def zeroSign (np nc : Bool) (rm : RoundingMode) : Bool :=
  if np == nc then np else rm == .towardNeg

theorem add_neg_of_sig_zero (rm : RoundingMode) (x y : Exact) (h : (Exact.add rm x y).sig = 0) :
    (Exact.add rm x y).neg = zeroSign x.neg y.neg rm := by
  unfold Exact.add zeroSign at *
  generalize x.align y = r at *
  obtain ⟨a, b, e⟩ := r
  dsimp only at *
  by_cases hs : (x.neg == y.neg) = true
  · rw [ite_pos hs, ite_pos hs]
  rw [ite_neg hs] at h
  rw [ite_neg hs, ite_neg hs]
  by_cases h1 : b < a
  · rw [ite_pos h1] at h; dsimp only at h; omega
  rw [ite_neg h1] at h
  rw [ite_neg h1]
  by_cases h2 : a < b
  · rw [ite_pos h2] at h; dsimp only at h; omega
  rw [ite_neg h2]

theorem fmaSignedSum_self_fst (np nc : Bool) (h : np ≠ nc) (X : Nat) :
    (fmaSignedSum np nc X X).1 = 0 := by
  unfold fmaSignedSum
  have hs : (np == nc) = false := by cases np <;> cases nc <;> simp_all
  simp [hs]

theorem fmaSignedSum_zero_fst (np nc : Bool) : (fmaSignedSum np nc 0 0).1 = 0 := by
  unfold fmaSignedSum
  split
  · rfl
  · split <;> rfl

/-- An exact zero sum of normalized terms is a zero aligned sum. -/
theorem fmaAlignedSum_zero (rm : RoundingMode) (np nc : Bool) {Xp Xc : Nat} (ep ec : Int)
    (hp62 : Xp < 2 ^ 62) (hc62 : Xc < 2 ^ 62)
    (hp61 : Xp ≠ 0 → 2 ^ 61 ≤ Xp) (hc61 : Xc ≠ 0 → 2 ^ 61 ≤ Xc)
    (hx : (Exact.add rm ⟨np, Xp, ep⟩ ⟨nc, Xc, ec⟩).sig = 0) :
    (fmaAlignedSum np nc Xp ep Xc ec).1 = 0 := by
  unfold Exact.add Exact.align at hx
  dsimp only at hx
  simp only [Nat.shiftLeft_eq] at hx
  have hA := Nat.two_pow_pos (ep - min ep ec).toNat
  have hB := Nat.two_pow_pos (ec - min ep ec).toNat
  -- both terms vanish or cancel exactly
  have key : (Xp = 0 ∧ Xc = 0) ∨ (np ≠ nc ∧ Xp = Xc ∧ ep = ec) := by
    by_cases hs : (np == nc) = true
    · rw [ite_pos hs] at hx
      dsimp only at hx
      left
      constructor
      · rcases Nat.eq_zero_of_add_eq_zero hx with ⟨h1, _⟩
        exact (Nat.mul_eq_zero.1 h1).resolve_right (by omega)
      · rcases Nat.eq_zero_of_add_eq_zero hx with ⟨_, h2⟩
        exact (Nat.mul_eq_zero.1 h2).resolve_right (by omega)
    · rw [ite_neg hs] at hx
      have hne : np ≠ nc := by intro h; exact hs (by simp [h])
      generalize ha : Xp * 2 ^ (ep - min ep ec).toNat = a at hx
      generalize hb : Xc * 2 ^ (ec - min ep ec).toNat = b at hx
      have hab : a = b := by
        by_cases h1 : b < a
        · rw [ite_pos h1] at hx; dsimp only at hx; omega
        · rw [ite_neg h1] at hx
          by_cases h2 : a < b
          · rw [ite_pos h2] at hx; dsimp only at hx; omega
          · omega
      by_cases hz : Xp = 0
      · left; refine ⟨hz, ?_⟩
        subst hz
        rw [Nat.zero_mul] at ha
        have h0 : Xc * 2 ^ (ec - min ep ec).toNat = 0 := by omega
        exact (Nat.mul_eq_zero.1 h0).resolve_right (Nat.pos_iff_ne_zero.1 hB)
      · right
        have hxc : Xc ≠ 0 := by
          intro hc; subst hc; rw [Nat.zero_mul] at hb
          have h0 : Xp * 2 ^ (ep - min ep ec).toNat = 0 := by omega
          exact hz ((Nat.mul_eq_zero.1 h0).resolve_right (Nat.pos_iff_ne_zero.1 hA))
        have h1 := hp61 hz
        have h2 := hc61 hxc
        have hee : ep = ec := by
          by_cases hlt : ep < ec
          · have e1 : (ep - min ep ec).toNat = 0 := by omega
            have e2 : 1 ≤ (ec - min ep ec).toNat := by omega
            rw [e1, Nat.pow_zero, Nat.mul_one] at ha
            have : 2 ^ 62 ≤ b := by
              rw [← hb]
              calc 2 ^ 62 = 2 ^ 61 * 2 ^ 1 := by rw [← Nat.pow_add]
                _ ≤ Xc * 2 ^ (ec - min ep ec).toNat :=
                  Nat.mul_le_mul h2 (Nat.pow_le_pow_right (by decide) e2)
            omega
          by_cases hgt : ec < ep
          · have e1 : (ec - min ep ec).toNat = 0 := by omega
            have e2 : 1 ≤ (ep - min ep ec).toNat := by omega
            rw [e1, Nat.pow_zero, Nat.mul_one] at hb
            have : 2 ^ 62 ≤ a := by
              rw [← ha]
              calc 2 ^ 62 = 2 ^ 61 * 2 ^ 1 := by rw [← Nat.pow_add]
                _ ≤ Xp * 2 ^ (ep - min ep ec).toNat :=
                  Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by decide) e2)
            omega
          omega
        subst hee
        have e1 : (ep - min ep ep).toNat = 0 := by omega
        rw [e1, Nat.pow_zero, Nat.mul_one] at ha hb
        exact ⟨hne, by omega, rfl⟩
  unfold fmaAlignedSum
  dsimp only
  rcases key with ⟨h1, h2⟩ | ⟨hne, h1, h2⟩
  · subst h1; subst h2
    (try rw [ite_neg (show ¬ ((0 : Nat) ≠ 0) by simp)])
    (try rw [ite_neg (show ¬ ((0 : Nat) ≠ 0) by simp)])
    exact fmaSignedSum_zero_fst np nc
  · subst h1; subst h2
    by_cases hz : Xp = 0
    · subst hz
      (try rw [ite_neg (show ¬ ((0 : Nat) ≠ 0) by simp)])
      (try rw [ite_neg (show ¬ ((0 : Nat) ≠ 0) by simp)])
      exact fmaSignedSum_zero_fst np nc
    have hj : fmaShiftJam Xp (ep - ep).toNat = Xp := by simp [fmaShiftJam]
    rw [ite_neg hz, ite_neg hz, ite_neg (Int.lt_irrefl ep), ite_pos hz, hj]
    exact fmaSignedSum_self_fst np nc hne Xp

/-- The finite binary32 FMA on words. -/
def fmaFiniteU (a b c : UInt32) (rm : RoundingMode) (flush : Bool) : UInt64 :=
  let A := decodeU a
  let B := decodeU b
  let C := decodeU c
  let P := normU (A.1 * B.1) (A.2 + B.2 - 1024)
  let Q := normU C.1 C.2
  let np := signU (a ^^^ b)
  let nc := signU c
  finishU (alignedSumU np nc P.1 P.2 Q.1 Q.2) (zeroSign np nc rm) rm flush

theorem fmaFiniteU_eq (a b c : UInt32) (rm : RoundingMode) (flush : Bool) :
    (fmaFiniteU a b c rm flush).toNat =
      (round .f32 { mode := rm, flushOutput := flush } (Exact.fma rm
        (Format.f32.finiteValue a.toBitVec) (Format.f32.finiteValue b.toBitVec)
        (Format.f32.finiteValue c.toBitVec))).bits.toNat := by
  obtain ⟨da1, da2, da3, da4, da5⟩ := decodeU_fv a
  obtain ⟨db1, db2, db3, db4, db5⟩ := decodeU_fv b
  obtain ⟨dc1, dc2, dc3, dc4, dc5⟩ := decodeU_fv c
  have hnp : signU (a ^^^ b) = ((Format.f32.finiteValue a.toBitVec).neg !=
      (Format.f32.finiteValue b.toBitVec).neg) := by
    rw [signU_eq, show (a ^^^ b).toBitVec = a.toBitVec ^^^ b.toBitVec from rfl, BitVec.msb_xor,
      msb_eq_neg, msb_eq_neg, ← Format.finiteValue_neg .f32 a.toBitVec,
      ← Format.finiteValue_neg .f32 b.toBitVec]
  have hnc := signU_fv c
  unfold fmaFiniteU
  dsimp only
  rw [hnp, hnc]
  generalize decodeU a = A at *
  generalize decodeU b = B at *
  generalize decodeU c = C at *
  generalize Format.f32.finiteValue a.toBitVec = XA at *
  generalize Format.f32.finiteValue b.toBitVec = XB at *
  generalize Format.f32.finiteValue c.toBitVec = XC at *
  obtain ⟨na, sa, ea⟩ := XA
  obtain ⟨nb, sb, eb⟩ := XB
  obtain ⟨nc, sc, ec⟩ := XC
  dsimp only at *
  -- the product term
  have hprod : sa * sb < 2 ^ 48 := by
    rw [← da1, ← db1]
    have h1 : A.1.toNat * B.1.toNat ≤ A.1.toNat * (2 ^ 24 - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : A.1.toNat * (2 ^ 24 - 1) ≤ (2 ^ 24 - 1) * (2 ^ 24 - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : (2 ^ 24 - 1) * (2 ^ 24 - 1) < 2 ^ 48 := by decide
    exact Nat.lt_of_le_of_lt (Nat.le_trans h1 h2) h3
  have hm : (A.1 * B.1).toNat = sa * sb := by
    rw [UInt64.toNat_mul, da1, db1]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hprod (by decide))
  have hpe : (A.2 + B.2 - 1024).toNat = A.2.toNat + B.2.toNat - 1024 := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
      rw [UInt64.toNat_add]; show 1024 ≤ _; omega)), UInt64.toNat_add]
    show (A.2.toNat + B.2.toNat) % 2 ^ 64 - 1024 = _
    omega
  obtain ⟨hP1, hP2, hP3⟩ := normU_eq (A.1 * B.1) (A.2 + B.2 - 1024) (ea + eb)
    (by rw [hm]; exact Nat.lt_of_lt_of_le hprod (by decide))
    (by rw [hpe]; omega) (by rw [hpe]; omega)
  obtain ⟨hQ1, hQ2, hQ3⟩ := normU_eq C.1 C.2 ec (by omega) dc2 (by omega)
  rw [hm] at hP1 hP2
  rw [hpe] at hP3
  rw [dc1] at hQ1 hQ2
  have hprod61 : sa * sb < 2 ^ 61 := Nat.lt_of_lt_of_le hprod (by decide)
  obtain ⟨hp62, hpe', hp61, hpeq⟩ := fmaNormalize_spec (na != nb) (ea + eb) hprod61
  obtain ⟨hc62, hce, hc61, hceq⟩ := fmaNormalize_spec nc ec (show sc < 2 ^ 61 by omega)
  generalize normU (A.1 * B.1) (A.2 + B.2 - 1024) = P at *
  generalize normU C.1 C.2 = Q at *
  generalize fmaNormalize (sa * sb) (ea + eb) = P' at *
  generalize fmaNormalize sc ec = Q' at *
  rw [← hP1] at hp62 hpe' hp61 hpeq
  rw [← hQ1] at hc62 hce hc61 hceq
  have hequiv : (Exact.add rm ⟨na != nb, P.1.toNat, P'.2⟩ ⟨nc, Q.1.toNat, Q'.2⟩).Equiv
      (Exact.fma rm ⟨na, sa, ea⟩ ⟨nb, sb, eb⟩ ⟨nc, sc, ec⟩) := Exact.add_equiv rm hpeq hceq
  obtain ⟨hr1, hr2, hr3, hr4⟩ := alignedSumU_eq (na != nb) nc P.1 P.2 Q.1 Q.2 P'.2 Q'.2
    hp62 hc62 hP2 hQ2
  generalize alignedSumU (na != nb) nc P.1 P.2 Q.1 Q.2 = r at *
  by_cases hx : (Exact.fma rm ⟨na, sa, ea⟩ ⟨nb, sb, eb⟩ ⟨nc, sc, ec⟩).sig = 0
  · -- an exact zero: the zero of `Exact.add`'s sign
    have hx' : (Exact.add rm ⟨na != nb, P.1.toNat, P'.2⟩ ⟨nc, Q.1.toNat, Q'.2⟩).sig = 0 :=
      hequiv.sig_eq_zero.2 hx
    have hz := fmaAlignedSum_zero rm (na != nb) nc P'.2 Q'.2 hp62 hc62 hp61 hc61 hx'
    rw [← hr1] at hz
    unfold finishU
    rw [ite_pos ((toNat_eq_zero_iff _).2 hz), round_f32]
    have hneg : (Exact.fma rm ⟨na, sa, ea⟩ ⟨nb, sb, eb⟩ ⟨nc, sc, ec⟩).neg =
        zeroSign (na != nb) nc rm := add_neg_of_sig_zero rm _ _ hx
    unfold roundSigned
    rw [ite_pos hx]
    show (signW _).toNat = (Format.f32.zeroBits _).toNat
    rw [hneg, signW_toNat, f32_zeroBits, encode_f32_toNat _ (by decide), Nat.add_zero]
  · have hx' : (Exact.add rm ⟨na != nb, P.1.toNat, P'.2⟩ ⟨nc, Q.1.toNat, Q'.2⟩).sig ≠ 0 :=
      fun h => hx (hequiv.sig_eq_zero.1 h)
    obtain ⟨h0, h63, hro⟩ := fmaAlignedSum_spec rm (na != nb) nc P'.2 Q'.2 hp62 hc62 hpe' hce
      hp61 hc61 hx'
    have hr3' : (fmaAlignedSum (na != nb) nc P.1.toNat P'.2 Q.1.toNat Q'.2).2.2 =
        (r.2.2.toNat : Int) - 1024 := by omega
    rw [← hr1, ← hr2, hr3'] at hro
    rw [← hr1] at h0 h63
    rw [finishU_eq r _ rm flush h0 h63 (by omega)]
    rw [← round_congr_equiv _ _ hequiv,
      ← round_roundOdd .f32 _ (p := 53) (by decide) ⟨r.2.1, r.1.toNat, (r.2.2.toNat : Int) - 1024⟩,
      hro, round_roundOdd .f32 _ (p := 53) (by decide)]


/-! ## The compiled finite FMA

`fmaFiniteU` with its pairs and triples split into word-valued projections, so the compiled code
keeps every intermediate in registers (`@[csimp]` `fmaFiniteU_csimp`). -/

/-- `(decodeU x).1`. -/
@[inline] def decSig (x : UInt32) : UInt64 :=
  let e := (x.toUInt64 >>> (23 : UInt64)) &&& (0xff : UInt64)
  let f := x.toUInt64 &&& (0x7fffff : UInt64)
  if e ≠ 0 then f ||| 0x800000 else f

/-- `(decodeU x).2`. -/
@[inline] def decExp (x : UInt32) : UInt64 :=
  let e := (x.toUInt64 >>> (23 : UInt64)) &&& (0xff : UInt64)
  if e ≠ 0 then e + 874 else 875

theorem decodeU_fst (x : UInt32) : (decodeU x).1 = decSig x := by
  unfold decodeU decSig
  dsimp only
  split <;> rfl

theorem decodeU_snd (x : UInt32) : (decodeU x).2 = decExp x := by
  unfold decodeU decExp
  dsimp only
  split <;> rfl

/-- `(normU v e).1`. -/
@[inline] def normV (v : UInt64) : UInt64 := if v = 0 then v else v <<< (62 - bitLenW v)

/-- `(normU v e).2`. -/
@[inline] def normE (v e : UInt64) : UInt64 := if v = 0 then e else e - (62 - bitLenW v)

theorem normU_fst (v e : UInt64) : (normU v e).1 = normV v := by
  unfold normU normV
  split <;> rfl

theorem normU_snd (v e : UInt64) : (normU v e).2 = normE v e := by
  unfold normU normE
  split <;> rfl

/-- `(signedSumU np nc P C).1`. -/
@[inline] def ssV (np nc : Bool) (P C : UInt64) : UInt64 :=
  if np == nc then P + C else if P > C then P - C else C - P

/-- `(signedSumU np nc P C).2`. -/
@[inline] def ssN (np nc : Bool) (P C : UInt64) : Bool :=
  if np == nc then np else if P > C then np else if C > P then nc else false

theorem signedSumU_fst (np nc : Bool) (P C : UInt64) : (signedSumU np nc P C).1 = ssV np nc P C := by
  unfold signedSumU ssV
  split
  · rfl
  · split <;> rfl

theorem signedSumU_snd (np nc : Bool) (P C : UInt64) : (signedSumU np nc P C).2 = ssN np nc P C := by
  unfold signedSumU ssN
  split
  · rfl
  · split <;> rfl

/-- `finishU (v, n, e)`. -/
@[inline] def finishW (v : UInt64) (n : Bool) (e : UInt64) (zneg : Bool) (rm : RoundingMode)
    (flush : Bool) : UInt64 :=
  if v = 0 then signW zneg
  else
    let k := 63 - bitLenW v
    narrowU n (v <<< k) (e - k) rm flush

/-- `fmaFiniteU` without pairs. -/
def fmaFiniteW (a b c : UInt32) (rm : RoundingMode) (flush : Bool) : UInt64 :=
  let pv0 := decSig a * decSig b
  let pe0 := decExp a + decExp b - 1024
  let pv := normV pv0
  let pe := normE pv0 pe0
  let qv := normV (decSig c)
  let qe := normE (decSig c) (decExp c)
  let np := signU (a ^^^ b)
  let nc := signU c
  let e := if pv = 0 then qe else if qv = 0 then pe else if pe > qe then pe else qe
  let P := if pv ≠ 0 then shiftJamU pv (e - pe) else pv
  let C := if qv ≠ 0 then shiftJamU qv (e - qe) else qv
  finishW (ssV np nc P C) (ssN np nc P C) e (zeroSign np nc rm) rm flush

@[csimp] theorem fmaFiniteU_csimp : @fmaFiniteU = @fmaFiniteW := by
  funext a b c rm flush
  unfold fmaFiniteU fmaFiniteW alignedSumU finishU finishW
  simp only [decodeU_fst, decodeU_snd, normU_fst, normU_snd, signedSumU_fst, signedSumU_snd]

end RjIsa.Perf.Fp32
