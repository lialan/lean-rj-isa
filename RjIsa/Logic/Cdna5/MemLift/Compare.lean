-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.MemLift.Inst
import RjIsa.Logic.Cdna5.Auto.Tactic

/-!
# Comparing the exit states of two machine-level programs

The rewrites a generated memory proof adds to `lane_simp`: reads through an issue that may install
a wait target (`readCell_postW_eq`, `execOf_postW`), a scalar load's writes (`loadW_one` ..
`loadW_four`, `cellAfter_word`), and the congruence of the stores' bytes (`storeMem_eq`,
`storeMem_eq'`, `laneByte_eq1`, `laneByte_eq2`): two stores write the same bytes when their EXEC
masks and addresses are equal and their data VGPRs agree on every EXEC lane. `mem_equiv` closes
one such fact or fails with the residual goal. (No rewrite with a structure instance on its
left: up to structure eta it matches every state and loops.) `smemAddr_toNat_shift` relates two
scalar loads of one base at different offsets when the lower one's access does not wrap (the
goal's in-bounds facts), so the two sides read the same bytes through different offsets.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Cdna5.MemLift

open RjIsa RjIsa.Machine RjIsa.Exec RjIsa.Operand RjIsa.Mem
open RjIsa.Logic.Examples.Cdna5 (execOf)
open RjIsa.Logic.Cdna5.Auto (cellAfter)

theorem readCell_postW_eq (s : WaveState cfg) (ws : List Write) (n : Nat)
    (g : Option WaitTarget) {x : Cell} (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (Auto.postW s ws n g).readCell x = cellAfter x ws (s.readCell x) := by
  cases g with
  | none => exact Auto.readCell_issuePost_eq s ws n h1 h2
  | some t =>
    show ({ issuePost s ws n with waitTarget := t } : WaveState cfg).readCell x = _
    rw [Auto.readCell_waitTarget]
    exact Auto.readCell_issuePost_eq s ws n h1 h2

theorem execOf_postW (s : WaveState cfg) {ws : List Write} (n : Nat) (g : Option WaitTarget)
    (hv : Auto.PlainW ws) : execOf (Auto.postW s ws n g) = execOf s := by
  cases g with
  | none => exact Auto.execOf_post' n hv
  | some t =>
    show execOf ({ issuePost s ws n with waitTarget := t } : WaveState cfg) = _
    rw [Auto.execOf_waitTarget]
    exact Auto.execOf_post' n hv

theorem cellAfter_word (x y : Cell) (w : BitVec 32) (ws : List Write) (v : BitVec 32) :
    cellAfter x (Write.word y w :: ws) v =
      cellAfter x ws (if y = x ∧ x.InBounds cfg then w else v) := by
  simp only [Write.word, Auto.cellAfter_cons_bits, BitVec.not_allOnes, BitVec.and_zero,
    BitVec.zero_or, BitVec.and_allOnes]

theorem loadW_one (f : Bytes) (D : Nat) (A : BitVec 64) :
    loadW f D 1 A = [Write.word (.sgpr D) (wordOf f A.toNat)] := by
  simp [loadW]

theorem loadW_two (f : Bytes) (D : Nat) (A : BitVec 64) :
    loadW f D 2 A = [Write.word (.sgpr D) (wordOf f A.toNat),
      Write.word (.sgpr (D + 1)) (wordOf f (A.toNat + 4))] := by
  simp [loadW, List.range_succ]

theorem loadW_three (f : Bytes) (D : Nat) (A : BitVec 64) :
    loadW f D 3 A = [Write.word (.sgpr D) (wordOf f A.toNat),
      Write.word (.sgpr (D + 1)) (wordOf f (A.toNat + 4)),
      Write.word (.sgpr (D + 2)) (wordOf f (A.toNat + 8))] := by
  simp [loadW, List.range_succ]

theorem loadW_four (f : Bytes) (D : Nat) (A : BitVec 64) :
    loadW f D 4 A = [Write.word (.sgpr D) (wordOf f A.toNat),
      Write.word (.sgpr (D + 1)) (wordOf f (A.toNat + 4)),
      Write.word (.sgpr (D + 2)) (wordOf f (A.toNat + 8)),
      Write.word (.sgpr (D + 3)) (wordOf f (A.toNat + 12))] := by
  simp [loadW, List.range_succ]

/-- Two stores write the same bytes when their EXEC masks and addresses are equal and their bytes
agree on every EXEC lane. -/
theorem storeMem_eq {M : Bytes} {E₁ E₂ : BitVec 64} {A₁ A₂ n : Nat}
    {b₁ b₂ : Nat → Nat → BitVec 8} (hE : E₁ = E₂) (hA : A₁ = A₂)
    (hb : ∀ l < 32, E₁.getLsbD l = true → ∀ j < n, b₁ l j = b₂ l j) :
    storeMem M E₁ A₁ n b₁ = storeMem M E₂ A₂ n b₂ := by
  subst hE hA
  exact storeMem_congr hb

/-- `storeMem_eq` over equal bytes before the stores (the stores before the last one). -/
theorem storeMem_eq' {M₁ M₂ : Bytes} {E₁ E₂ : BitVec 64} {A₁ A₂ n : Nat}
    {b₁ b₂ : Nat → Nat → BitVec 8} (hM : M₁ = M₂) (hE : E₁ = E₂) (hA : A₁ = A₂)
    (hb : ∀ l < 32, E₁.getLsbD l = true → ∀ j < n, b₁ l j = b₂ l j) :
    storeMem M₁ E₁ A₁ n b₁ = storeMem M₂ E₂ A₂ n b₂ := by
  subst hM
  exact storeMem_eq hE hA hb

/-- One data VGPR: the lane's bytes agree when its dwords agree. -/
theorem laneByte_eq1 {s₁ s₂ : WaveState cfg} {R₁ R₂ l : Nat}
    (h : s₁.readCell (.vgpr R₁ l) = s₂.readCell (.vgpr R₂ l)) :
    ∀ j < 4 * 1, laneByte s₁ R₁ l j = laneByte s₂ R₂ l j := by
  intro j hj
  have : j / 4 = 0 := by omega
  simp only [laneByte, this, Nat.add_zero, h]

/-- Two data VGPRs: the lane's bytes agree when its dwords agree. -/
theorem laneByte_eq2 {s₁ s₂ : WaveState cfg} {R₁ R₂ l : Nat}
    (h0 : s₁.readCell (.vgpr R₁ l) = s₂.readCell (.vgpr R₂ l))
    (h1 : s₁.readCell (.vgpr (R₁ + 1) l) = s₂.readCell (.vgpr (R₂ + 1) l)) :
    ∀ j < 4 * 2, laneByte s₁ R₁ l j = laneByte s₂ R₂ l j := by
  intro j hj
  rcases (by omega : j / 4 = 0 ∨ j / 4 = 1) with h | h <;>
    simp only [laneByte, h, Nat.add_zero, h0, h1]

/-- Two scalar addresses of one base `hi:lo`: the offset `o` lies `d` bytes past the offset `m`
(`ho`, closed by evaluation for numeral offsets) and the access at `m` does not wrap past `d`, so
the byte index of `o` is the one of `m` plus `d`. -/
theorem smemAddr_toNat_shift {lo hi : BitVec 32} {o m : Int} {d : Nat}
    (ho : BitVec.ofInt 64 o &&& ~~~(BitVec.ofNat 64 3) =
      (BitVec.ofInt 64 m &&& ~~~(BitVec.ofNat 64 3)) + BitVec.ofNat 64 d)
    (hw : (smemAddr lo hi m).toNat + d < 2 ^ 64) :
    (smemAddr lo hi o).toNat = (smemAddr lo hi m).toNat + d := by
  have h : smemAddr lo hi o = smemAddr lo hi m + BitVec.ofNat 64 d := by
    simp only [smemAddr, ho, BitVec.add_assoc]
  rw [h, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := d) (by omega),
    Nat.mod_eq_of_lt hw]

end RjIsa.Logic.Cdna5.MemLift

/-- Close one fact of the comparison of two runs' stores (equal EXEC masks, addresses or data
dwords; `lane_simp`), or fail with the residual goal. -/
macro "mem_equiv" : tactic => `(tactic| first
  | (lane_simp; done)
  | (try lane_simp
     fail "mem_equiv: the stores may write different bytes; residual goal:"))

/-- Close a mixed case of two runs' branches (one taken, the other not: their EXEC masks at the
branches differ, `ite_snd_eq`), or fail with the residual goal. -/
macro "branch_equiv" : tactic => `(tactic| first
  | (lane_simp; done)
  | (try lane_simp
     fail "branch_equiv: the two sides may take their branches on different lanes; residual goal:"))
