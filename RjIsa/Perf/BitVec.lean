-- SPDX-License-Identifier: MIT

/-!
# Fast bit tests on narrow bit vectors (plan Phase 6)

`BitVec.getLsbD x i` is `x.toNat.testBit i`. A 64-bit mask with its top bit set (a full EXEC) is
a big natural number at run time, so every test of one of its bits shifts a GMP integer into a
fresh allocation; the lane loops of the glue test EXEC once per lane. `getLsbDFast` tests the bit
on the machine word for widths up to 64 (an all-ones word, the usual EXEC and VGPR write mask, by
one comparison, since converting a big number to a word allocates too) and is `BitVec.getLsbD`
(`getLsbD_csimp`), so the compiled code of every module importing this one runs it. Proofs still
see `BitVec.getLsbD`.
-/

namespace RjIsa.Perf

/-- `BitVec.getLsbD` on the machine word for widths up to 64. -/
def getLsbDFast {w : Nat} (x : BitVec w) (i : Nat) : Bool :=
  if w ≤ 64 then
    if i < 64 then
      if x.toNat == 18446744073709551615 then true
      else (x.toNat.toUInt64 >>> i.toUInt64) &&& 1 != 0
    else false
  else x.toNat.testBit i

theorem bne_zero_u64 (a : UInt64) : (a != 0) = (a.toNat != 0) := by
  have e : (a = 0) ↔ (a.toNat = 0) :=
    ⟨fun h => by simp [h], fun h => UInt64.toNat_inj.1 (by simpa using h)⟩
  by_cases h : a = 0
  · simp_all
  · rw [bne_iff_ne.2 h, bne_iff_ne.2 (fun h' => h (e.2 h'))]

theorem toNat_shiftRight_and_one (n i : Nat) (hn : n < 2 ^ 64) (hi : i < 64) :
    ((n.toUInt64 >>> i.toUInt64) &&& 1).toNat = (n >>> i) &&& 1 := by
  simp [UInt64.toNat_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hi]

@[csimp] theorem getLsbD_csimp : @BitVec.getLsbD = @getLsbDFast := by
  funext w x i
  unfold getLsbDFast
  split
  · rename_i hw
    split
    · rename_i hi
      split
      · rename_i he
        have he' : x.toNat = 2 ^ 64 - 1 := by simpa using he
        rw [BitVec.getLsbD, he', Nat.testBit_two_pow_sub_one]
        simp [hi]
      · have hx : x.toNat < 2 ^ 64 :=
          Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hw)
        rw [BitVec.getLsbD, Nat.testBit, bne_zero_u64, toNat_shiftRight_and_one _ _ hx hi,
          Nat.and_comm]
    · rename_i hi
      exact BitVec.getLsbD_of_ge x i (by omega)
  · rfl

end RjIsa.Perf
