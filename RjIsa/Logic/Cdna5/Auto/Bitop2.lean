-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Lanes

/-!
# Automated region proofs on gfx1250: BITOP3 with a zero third source

`V_BITOP3_B32` with `c = 0`, and so `v_dual_bitop2_b32` (`bitop2L`), reads only the table bits
0, 2, 4 and 6: bit `i` of the table is the result on `(a, b, c)` with `i = a·4 + b·2 + c`
(`RjArith.Int.truthTableWords`: `a` selects bits 7-4, then `b`, then `c`; `tableWords` widens bit
`i` of the table to a word). `lane_bitop3_b32_c0` (and `lane_bitop3_b32_c0'`, for the zero as
`simp` writes it) rewrites the lane function to `bop2` of those four bits, and `bop2` of four
literal bits is one of the sixteen two-input functions in the BitVec operations `lane_equiv`
already normalizes (`&&&`, `|||`, `^^^`, `~~~`, `0` and the all-ones literal `4294967295#32`).
Proved by rewriting, bit by bit (no bit-blasting).
-/

namespace RjIsa.Logic.Cdna5.Auto

/-- The two-input function with the values `v11`, `v10`, `v01`, `v00` on `(a, b)` = (1, 1),
(1, 0), (0, 1), (0, 0), applied bitwise, in the BitVec operations `lane_equiv` normalizes. -/
def bop2 : Bool → Bool → Bool → Bool → BitVec 32 → BitVec 32 → BitVec 32
  | false, false, false, false, _, _ => 0
  | false, false, false, true, a, b => ~~~(a ||| b)
  | false, false, true, false, a, b => ~~~a &&& b
  | false, false, true, true, a, _ => ~~~a
  | false, true, false, false, a, b => a &&& ~~~b
  | false, true, false, true, _, b => ~~~b
  | false, true, true, false, a, b => a ^^^ b
  | false, true, true, true, a, b => ~~~(a &&& b)
  | true, false, false, false, a, b => a &&& b
  | true, false, false, true, a, b => ~~~(a ^^^ b)
  | true, false, true, false, _, b => b
  | true, false, true, true, a, b => ~~~a ||| b
  | true, true, false, false, a, _ => a
  | true, true, false, true, a, b => a ||| ~~~b
  | true, true, true, false, a, b => a ||| b
  | true, true, true, true, _, _ => 4294967295#32

theorem bop2_getLsbD (v11 v10 v01 v00 : Bool) (a b : BitVec 32) {j : Nat} (hj : j < 32) :
    (bop2 v11 v10 v01 v00 a b).getLsbD j =
      if a.getLsbD j then (if b.getLsbD j then v11 else v10)
      else (if b.getLsbD j then v01 else v00) := by
  have h1 : (4294967295#32).getLsbD j = true := by
    rw [show (4294967295#32) = BitVec.allOnes 32 by decide, BitVec.getLsbD_allOnes]
    exact decide_eq_true hj
  have h0 : (0 : BitVec 32).getLsbD j = false := BitVec.getLsbD_zero
  cases v11 <;> cases v10 <;> cases v01 <;> cases v00 <;>
    simp only [bop2, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor,
      BitVec.getLsbD_not, h0, h1, hj, decide_true, Bool.true_and] <;>
    cases a.getLsbD j <;> cases b.getLsbD j <;> rfl

/-- Bit `k` of the table widened to a word (`RjArith.Int.tableWords`). -/
theorem tableWord_getLsbD (T : BitVec 8) {k j : Nat} (hk : k < 8) (hj : j < 32) :
    ((0 : BitVec 32) - ((T.setWidth 32 >>> k) &&& 1)).getLsbD j = T.getLsbD k := by
  have h : (T.setWidth 32 >>> k) &&& 1 = if T.getLsbD k then 1 else 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      cases hT : T.getLsbD k <;> simp [hT, show k < 32 by omega]
    · cases hT : T.getLsbD k <;> simp [hi0]
  rw [h]
  cases T.getLsbD k
  · simp
  · simp only [↓reduceIte, show (0 : BitVec 32) - 1 = BitVec.allOnes 32 by decide,
      BitVec.getLsbD_allOnes, hj, decide_true]

/-- **`V_BITOP3_B32` with a zero third source** is `bop2` of the table bits 6, 4, 2, 0. -/
theorem lane_bitop3_b32_c0 (t : BitVec 64) (a b : BitVec 32) :
    lane_bitop3_b32 t a b 0 =
      bop2 (t.getLsbD 6) (t.getLsbD 4) (t.getLsbD 2) (t.getLsbD 0) a b := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [bop2_getLsbD _ _ _ _ _ _ hj]
  have hw : ∀ k (hk : k < 8),
      ((RjArith.Int.tableWords (t.setWidth 8))[k]'hk).getLsbD j = t.getLsbD k := by
    intro k hk
    simp only [RjArith.Int.tableWords, Vector.getElem_ofFn]
    rw [tableWord_getLsbD _ hk hj, BitVec.getLsbD_setWidth]
    simp [hk]
  simp only [lane_bitop3_b32, RjArith.Int.truthTableWords, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, hj, decide_true, Bool.true_and, hw 6 (by decide), hw 4 (by decide),
    hw 2 (by decide), hw 0 (by decide)]
  cases a.getLsbD j <;> cases b.getLsbD j <;> simp

/-- `lane_bitop3_b32_c0` with the zero written `BitVec.ofNat 32 0`, the form `simp` leaves
(`BitVec.ofNat_eq_ofNat`). -/
theorem lane_bitop3_b32_c0' (t : BitVec 64) (a b : BitVec 32) :
    lane_bitop3_b32 t a b (BitVec.ofNat 32 0) =
      bop2 (t.getLsbD 6) (t.getLsbD 4) (t.getLsbD 2) (t.getLsbD 0) a b :=
  lane_bitop3_b32_c0 t a b

/-! The two-input tables of `v_dual_bitop2_b32`/`V_BITOP3_B32` with `c = 0` (bit `a·4 + b·2`). -/

example (a b : BitVec 32) : lane_bitop3_b32 0x40 a b 0 = a &&& b := by
  simp only [lane_bitop3_b32_c0, BitVec.reduceGetLsb, bop2]
example (a b : BitVec 32) : lane_bitop3_b32 0x54 a b 0 = a ||| b := by
  simp only [lane_bitop3_b32_c0, BitVec.reduceGetLsb, bop2]
example (a b : BitVec 32) : lane_bitop3_b32 0x14 a b 0 = a ^^^ b := by
  simp only [lane_bitop3_b32_c0, BitVec.reduceGetLsb, bop2]
example (a b : BitVec 32) : lane_bitop3_b32 0x10 a b 0 = a &&& ~~~b := by
  simp only [lane_bitop3_b32_c0, BitVec.reduceGetLsb, bop2]
example (a b : BitVec 32) : lane_bitop3_b32 0x05 a b 0 = ~~~a := by
  simp only [lane_bitop3_b32_c0, BitVec.reduceGetLsb, bop2]
example (a b : BitVec 32) : lane_bitop3_b32 0xc0 a b 0 = a &&& b := by
  simp only [lane_bitop3_b32_c0, BitVec.reduceGetLsb, bop2]

end RjIsa.Logic.Cdna5.Auto
