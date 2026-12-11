-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Lanes

/-!
# Automated region proofs on gfx1250: closed forms and symmetries of the lane functions

The rewrite facts `lane_equiv` (RjIsa.Logic.Cdna5.Auto.Tactic) uses on the lane functions of
`RjIsa.Logic.Cdna5.Auto.Lanes`, all proved by rewriting (no bit-blasting):

* closed forms in BitVec arithmetic: the 32-bit sum and differences of `V_ADD/SUB/SUBREV_NC`,
  `V_ADD3_U32`, `V_MUL_LO_U32`, the shifts (count masked to 5 bits), the bitfield and boolean
  ternaries (`V_BFE_U32`, `V_BFI_B32`, `V_OR3`, `V_XOR3`, `V_AND_OR`, `V_LSHL_OR`, `V_LSHL_ADD`,
  `V_ADD_LSHL`, `V_XAD`, `V_MAD_U32`), `V_NOT_B32`, `V_XNOR_B32`, `V_BFM_B32`;
* symmetries of the lane functions without a closed form: the operands of `V_MIN/MAX_{I,U}32`
  and of the 24- and 32-bit multiplies commute;
* BitVec facts the closed forms meet: `x + -x = 0`, and the all-ones literal the simprocs leave
  (`4294967295#32`) as the unit of `&&&` and the absorbing word of `|||`.
-/

namespace RjIsa.Logic.Cdna5.Auto

/-! ## BitVec facts -/

theorem setWidth_signExtend64 (x : BitVec 32) : (x.signExtend 64).setWidth 32 = x := by
  ext i hi
  simp [BitVec.getLsbD_signExtend, hi, BitVec.getLsbD_eq_getElem]
  omega

theorem setWidth_addValue (s : Bool) (x : BitVec 32) :
    (RjArith.Int.Add.value s x).setWidth 32 = x := by
  cases s <;> simp [RjArith.Int.Add.value, setWidth_signExtend64]

theorem add_neg_self' {n : Nat} (x : BitVec n) : x + -x = 0 := by
  rw [← BitVec.sub_eq_add_neg, BitVec.sub_self]
  rfl

theorem neg_add_self' {n : Nat} (x : BitVec n) : -x + x = 0 := by
  rw [BitVec.add_comm, add_neg_self']

/-- The all-ones word as the literal the BitVec simprocs leave (`~~~0#32`, `-1`). -/
theorem ones32_eq : (4294967295#32 : BitVec 32) = BitVec.allOnes 32 := by decide

theorem ones32_and (x : BitVec 32) : 4294967295#32 &&& x = x := by
  rw [ones32_eq, BitVec.allOnes_and]

theorem and_ones32 (x : BitVec 32) : x &&& 4294967295#32 = x := by
  rw [ones32_eq, BitVec.and_allOnes]

theorem ones32_or (x : BitVec 32) : 4294967295#32 ||| x = 4294967295#32 := by
  rw [ones32_eq, BitVec.allOnes_or]

theorem or_ones32 (x : BitVec 32) : x ||| 4294967295#32 = 4294967295#32 := by
  rw [ones32_eq, BitVec.or_allOnes]

theorem uminimum_comm {w : Nat} (a b : BitVec w) :
    RjArith.Int.ArithBits.uminimum a b = RjArith.Int.ArithBits.uminimum b a := by
  unfold RjArith.Int.ArithBits.uminimum
  rcases Nat.lt_trichotomy a.toNat b.toNat with h | h | h
  · simp [BitVec.ult, h, Nat.not_lt.2 (Nat.le_of_lt h)]
  · have : a = b := BitVec.eq_of_toNat_eq h
    subst this
    rfl
  · simp [BitVec.ult, h, Nat.not_lt.2 (Nat.le_of_lt h)]

theorem umaximum_comm {w : Nat} (a b : BitVec w) :
    RjArith.Int.ArithBits.umaximum a b = RjArith.Int.ArithBits.umaximum b a := by
  unfold RjArith.Int.ArithBits.umaximum
  rcases Nat.lt_trichotomy a.toNat b.toNat with h | h | h
  · simp [BitVec.ult, h, Nat.not_lt.2 (Nat.le_of_lt h)]
  · have : a = b := BitVec.eq_of_toNat_eq h
    subst this
    rfl
  · simp [BitVec.ult, h, Nat.not_lt.2 (Nat.le_of_lt h)]

/-! ## Kernels -/

theorem addLane_add (s : Bool) (x y c : BitVec 32) :
    RjArith.Int.Add.lane .add s false x y c = x + y := by
  simp only [RjArith.Int.Add.lane, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.setWidth_add _ _ (by omega), setWidth_addValue, setWidth_addValue]

theorem addLane_sub (s : Bool) (x y c : BitVec 32) :
    RjArith.Int.Add.lane .sub s false x y c = x - y := by
  simp only [RjArith.Int.Add.lane, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ (by omega),
    BitVec.setWidth_neg_of_le (by omega), setWidth_addValue, setWidth_addValue,
    ← BitVec.sub_eq_add_neg]

theorem addLane_subrev (s : Bool) (x y c : BitVec 32) :
    RjArith.Int.Add.lane .subrev s false x y c = y - x := by
  simp only [RjArith.Int.Add.lane, Bool.false_eq_true, ↓reduceIte]
  rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ (by omega),
    BitVec.setWidth_neg_of_le (by omega), setWidth_addValue, setWidth_addValue,
    ← BitVec.sub_eq_add_neg]

theorem addLane_add3 (x y z : BitVec 32) :
    RjArith.Int.Add.lane .add3 false false x y z = x + y + z := by
  simp only [RjArith.Int.Add.lane]
  rw [BitVec.setWidth_add _ _ (by omega), BitVec.setWidth_add _ _ (by omega),
    setWidth_addValue, setWidth_addValue, BitVec.setWidth_setWidth_of_le _ (by omega),
    BitVec.setWidth_eq]

theorem mulLane_lo32 (x y : BitVec 32) :
    RjArith.Int.integerMulLane 32 false false false x y = x * y := by
  have hm : (4294967295 : BitVec 32) = BitVec.allOnes 32 := by decide
  simp only [RjArith.Int.integerMulLane, Bool.false_eq_true, ↓reduceIte]
  simp only [show ((32 : Nat) == 24) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [hm, BitVec.and_allOnes, BitVec.and_allOnes]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, Nat.mod_mod_of_dvd]

theorem mulLane_comm (bits : Nat) (s h c : Bool) (x y : BitVec 32) :
    RjArith.Int.integerMulLane bits s h c x y = RjArith.Int.integerMulLane bits s h c y x := by
  unfold RjArith.Int.integerMulLane
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, BitVec.mul_comm]

theorem minMaxLane_min_comm (s : Bool) (x y c c' : BitVec 32) :
    RjArith.Int.MinMax.lane .min s false x y c = RjArith.Int.MinMax.lane .min s false y x c' := by
  simp only [RjArith.Int.MinMax.lane, RjArith.Int.MinMax.select,
    Bool.false_eq_true, ↓reduceIte, Bool.and_false]
  rw [uminimum_comm]

theorem minMaxLane_max_comm (s : Bool) (x y c c' : BitVec 32) :
    RjArith.Int.MinMax.lane .max s false x y c = RjArith.Int.MinMax.lane .max s false y x c' := by
  simp only [RjArith.Int.MinMax.lane, RjArith.Int.MinMax.select,
    Bool.false_eq_true, ↓reduceIte, Bool.and_false]
  rw [umaximum_comm]

/-! ## Lane functions: closed forms -/

theorem lane_not_b32_eq (x : BitVec 32) : lane_not_b32 x = ~~~x := rfl
theorem lane_xnor_b32_eq (x y : BitVec 32) : lane_xnor_b32 x y = ~~~(x ^^^ y) := rfl
theorem lane_sub_nc_u32_eq (x y : BitVec 32) : lane_sub_nc_u32 x y = x - y := addLane_sub _ _ _ _
theorem lane_subrev_nc_u32_eq (x y : BitVec 32) : lane_subrev_nc_u32 x y = y - x :=
  addLane_subrev _ _ _ _
theorem lane_sub_nc_i32_eq (x y : BitVec 32) : lane_sub_nc_i32 x y = x - y := addLane_sub _ _ _ _
theorem lane_add_nc_i32_eq (x y : BitVec 32) : lane_add_nc_i32 x y = x + y := addLane_add _ _ _ _
theorem lane_add3_u32_eq (x y z : BitVec 32) : lane_add3_u32 x y z = x + y + z := addLane_add3 _ _ _
theorem lane_mul_lo_u32_eq (x y : BitVec 32) : lane_mul_lo_u32 x y = x * y := mulLane_lo32 _ _
theorem lane_lshlrev_b32_eq (x y : BitVec 32) : lane_lshlrev_b32 x y = y <<< (x &&& 31) := rfl
theorem lane_lshrrev_b32_eq (x y : BitVec 32) : lane_lshrrev_b32 x y = y >>> (x &&& 31) := rfl
theorem lane_bfm_b32_eq (x y : BitVec 32) :
    lane_bfm_b32 x y = ((1 : BitVec 32) <<< (x &&& 31) - 1) <<< (y &&& 31) := rfl
theorem lane_bfe_u32_eq (x y z : BitVec 32) :
    lane_bfe_u32 x y z = (x >>> (y &&& 31)) &&& ((1 : BitVec 32) <<< (z &&& 31) - 1) := rfl
theorem lane_bfi_b32_eq (x y z : BitVec 32) : lane_bfi_b32 x y z = (x &&& y) ||| (~~~x &&& z) :=
  rfl
theorem lane_or3_b32_eq (x y z : BitVec 32) : lane_or3_b32 x y z = x ||| y ||| z := rfl
theorem lane_xor3_b32_eq (x y z : BitVec 32) : lane_xor3_b32 x y z = x ^^^ y ^^^ z := rfl
theorem lane_and_or_b32_eq (x y z : BitVec 32) : lane_and_or_b32 x y z = (x &&& y) ||| z := rfl
theorem lane_lshl_or_b32_eq (x y z : BitVec 32) :
    lane_lshl_or_b32 x y z = (x <<< (y &&& 31)) ||| z := rfl
theorem lane_lshl_add_u32_eq (x y z : BitVec 32) :
    lane_lshl_add_u32 x y z = (x <<< (y &&& 31)) + z := rfl
theorem lane_add_lshl_u32_eq (x y z : BitVec 32) :
    lane_add_lshl_u32 x y z = (x + y) <<< (z &&& 31) := rfl
theorem lane_xad_u32_eq (x y z : BitVec 32) : lane_xad_u32 x y z = (x ^^^ y) + z := rfl
theorem lane_mad_u32_eq (x y z : BitVec 32) : lane_mad_u32 x y z = x * y + z := rfl

/-! ## Lane functions: symmetries -/

theorem lane_min_i32_comm (x y : BitVec 32) : lane_min_i32 x y = lane_min_i32 y x :=
  minMaxLane_min_comm _ _ _ _ _
theorem lane_min_u32_comm (x y : BitVec 32) : lane_min_u32 x y = lane_min_u32 y x :=
  minMaxLane_min_comm _ _ _ _ _
theorem lane_max_i32_comm (x y : BitVec 32) : lane_max_i32 x y = lane_max_i32 y x :=
  minMaxLane_max_comm _ _ _ _ _
theorem lane_max_u32_comm (x y : BitVec 32) : lane_max_u32 x y = lane_max_u32 y x :=
  minMaxLane_max_comm _ _ _ _ _
theorem lane_mul_hi_u32_comm (x y : BitVec 32) : lane_mul_hi_u32 x y = lane_mul_hi_u32 y x :=
  mulLane_comm _ _ _ _ _ _
theorem lane_mul_hi_i32_comm (x y : BitVec 32) : lane_mul_hi_i32 x y = lane_mul_hi_i32 y x :=
  mulLane_comm _ _ _ _ _ _
theorem lane_mul_i32_i24_comm (x y : BitVec 32) : lane_mul_i32_i24 x y = lane_mul_i32_i24 y x :=
  mulLane_comm _ _ _ _ _ _
theorem lane_mul_hi_i32_i24_comm (x y : BitVec 32) :
    lane_mul_hi_i32_i24 x y = lane_mul_hi_i32_i24 y x := mulLane_comm _ _ _ _ _ _
theorem lane_mul_u32_u24_comm (x y : BitVec 32) : lane_mul_u32_u24 x y = lane_mul_u32_u24 y x :=
  mulLane_comm _ _ _ _ _ _
theorem lane_mul_hi_u32_u24_comm (x y : BitVec 32) :
    lane_mul_hi_u32_u24 x y = lane_mul_hi_u32_u24 y x := mulLane_comm _ _ _ _ _ _

end RjIsa.Logic.Cdna5.Auto
