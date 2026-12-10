-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.Cdna5.Insts
import RjIsa.Verify.Cdna5VintFrame

/-!
# V5 case studies on gfx1250: PERMLANE16 routing

`Glue.Cdna5.permLanes` on a row-16 permutation without FI and BOUND_CTRL writes a lane only when
the lane and its source are active and the source is staged (`permLanes_spec`), and its source lane
(`Glue.Cdna5.permSource` of the selector nibble) is the mirror's (`RjArith.Lane.permlaneLane` of
`permlaneSelector`) on every lane of a wave32 (`permSource_agree`).
-/

namespace RjIsa.Logic.Examples.Cdna5

open RjIsa.Exec.Cdna5.Vint (PermKind)

/-- The glue's selector of lane `l` from the `lo`/`hi` words. -/
def selOf (lo hi : BitVec 32) (l : Nat) : Nat :=
  ((if l &&& 8 != 0 then hi else lo) >>> ((l % 8) * 4)).toNat

/-- The permutation kind of PERMLANE16 (`cross` false) or PERMLANEX16. -/
def permKind (cross : Bool) : PermKind := if cross then .x16 else .perm16

theorem and8_bv : ∀ l < 32, (BitVec.ofNat 5 l &&& 8 != 0) = (l &&& 8 != 0) := by decide

theorem shift_bv : ∀ l < 32,
    ((BitVec.ofNat 5 l &&& 7).setWidth 32 * 4 : BitVec 32) = BitVec.ofNat 32 ((l % 8) * 4) := by
  decide

theorem row_bv : ∀ l < 32, ∀ y < 32,
    ((BitVec.ofNat 5 l &&& 16 ^^^ 0) ||| (BitVec.ofNat 5 y &&& 15)).toNat =
        l - l % 16 + (BitVec.ofNat 5 y &&& 15).toNat ∧
      ((BitVec.ofNat 5 l &&& 16 ^^^ 16) ||| (BitVec.ofNat 5 y &&& 15)).toNat =
        ((l - l % 16) ^^^ 16) + (BitVec.ofNat 5 y &&& 15).toNat := by
  decide

/-- On every lane of a wave32 the glue's source lane is the mirror's. -/
theorem permSource_agree (cross : Bool) (lo hi : BitVec 32) {l : Nat} (hl : l < 32) :
    mSrc cross lo hi l = Glue.Cdna5.permSource (permKind cross) l (selOf lo hi l) 16 32 := by
  generalize hWd : (if l &&& 8 != 0 then hi else lo) = W
  have hsel : selOf lo hi l = W.toNat >>> ((l % 8) * 4) := by
    rw [selOf, hWd, BitVec.toNat_ushiftRight]
  rw [hsel]
  unfold mSrc RjArith.Lane.permlaneLane RjArith.Lane.permlaneSelector
  rw [and8_bv l hl, hWd, shift_bv l hl, BitVec.ushiftRight_eq', BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : l % 8 * 4 < 2 ^ 32)]
  generalize hv : BitVec.setWidth 5 (W >>> (l % 8 * 4)) = v
  have hvn : (v &&& 15).toNat = (W.toNat >>> (l % 8 * 4)) % 16 := by
    rw [← hv, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      show (15 : BitVec 5).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  obtain ⟨y, hy, rfl⟩ : ∃ y < 32, v = BitVec.ofNat 5 y := ⟨v.toNat, v.isLt, by simp⟩
  obtain ⟨r1, r2⟩ := row_bv l hl y hy
  cases cross
  · simp only [permKind, Bool.false_eq_true, ↓reduceIte]
    rw [r1, hvn]
    rfl
  · simp only [permKind, ↓reduceIte]
    rw [r2, hvn]
    rfl

end RjIsa.Logic.Examples.Cdna5
