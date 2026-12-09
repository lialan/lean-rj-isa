-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.Machine.V5

/-!
# V5 on the wave machine, with wait-counter completions

`RjIsa.Logic.Examples.Machine.V5` lifts the V5 equivalences for inputs that complete no wait
counter. `liftR` drops that condition: it lifts by `MachineLift.Equiv.liftRel`, so the inputs may
complete wait counters at any step (memory operations outside the machine finishing; issue log
P112). The price is `WaitBlind` for both codes: their issue-level steps must not depend on the
wait counters. `waitBlind_ready` gives it for a code whose steps, from the `Ready` states at a
set of PCs `P`, are plain ALU issues (`issuePost`) with data writes (`DataW`), stated so that the
step from the same state with other counters is the same issue.

`equiv237629Rel` is #237629 (`Pr237629.equiv`) on the wave machine for any inputs. The before
code (two `v_mov_b32`) is `WaitBlind` on every `Ready` state. The after code (one two-word
`v_pk_mov_b32`) is `WaitBlind` on the `Ready` states at its entry and exit. Its second word read as
an instruction is not one of the region's steps.

`equiv243196Rel`, `equiv230701Rel` and `equiv241946Rel` are #243196, #230701 and #241946 the
same way. All their instructions are one word, so both codes are `WaitBlind` on every `Ready`
state (`NextW` with `P = True`, one `next1` per instruction).
-/

namespace RjIsa.Logic.Examples.Machine.V5

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Logic.WaveAlu
open RjIsa.Logic.MachineLift RjIsa.Verify.V5 RjIsa.Logic.Examples.V5

theorem ready_wait {s : WaveState cfg} (h : Ready s) (x : WaitCounters) :
    Ready { s with wait := x } := ⟨h.1, h.2, h.3⟩

/-- A code whose issue-level steps from the `Ready` states at the PCs `P` are plain ALU issues with
data writes, the same from the state with any wait counters, and land on `P`, is `WaitBlind` on
those states. -/
theorem waitBlind_ready {b : BitVec 64} {code : Array (BitVec 32)} (P : BitVec 64 → Prop)
    (h : ∀ s t, Ready s → P s.pc → (aluMachine cfg).step b code s = .next t →
      ∃ ws n, DataW ws ∧ P (s.pc + BitVec.ofNat 64 (4 * n)) ∧
        t = issuePost s (.clearError :: ws) n ∧
        ∀ x, (aluMachine cfg).step b code { s with wait := x } =
          .next (issuePost { s with wait := x } (.clearError :: ws) n)) :
    WaitBlind Table.forms b code (fun s => Ready s ∧ P s.pc) where
  wait s x hs := ⟨ready_wait hs.1 x, hs.2⟩
  step s t hs hst := by
    obtain ⟨ws, n, hdw, hp, rfl, -⟩ := h s t hs.1 hs.2 hst
    exact ⟨post_ready n hdw hs.1, hp⟩
  comm s t x hs hst := by
    obtain ⟨ws, n, -, -, rfl, hx⟩ := h s t hs.1 hs.2 hst
    rw [hx x, issuePost_wait]

/-- **The V5 lift, with completions.** An issue-level V5 equivalence at bases `b₁`, `b₂` whose
codes are `WaitBlind` on the `Ready` states at the PCs `P₁`, `P₂` (holding at the entries) holds
on the wave machine for any inputs and placements that fit and do not overlap. -/
theorem liftR {inp : RjIsa.Machine.Inputs} {cs : List Cell} {b₁ b₂ : BitVec 64}
    {c₁ c₂ : Array (BitVec 32)} {P₁ P₂ : BitVec 64 → Prop} (hp : Placed b₁ c₁.size b₂ c₂.size)
    (hw₁ : WaitBlind Table.forms b₁ c₁ (fun s => Ready s ∧ P₁ s.pc))
    (hw₂ : WaitBlind Table.forms b₂ c₂ (fun s => Ready s ∧ P₂ s.pc)) (he₁ : P₁ b₁) (he₂ : P₂ b₂)
    (h : Equiv (aluMachine cfg) Ready (obs cs) (region b₁ c₁) (region b₂ c₂)) :
    MEquiv inp cs b₁ c₁ b₂ c₂ := by
  obtain ⟨s, hs, hsl⟩ := ready_idle_sat
  exact Equiv.liftRel (pre := Ready) (obs := obs cs) hw₁ hw₂ (fun _ h => ⟨⟨h.1, h.2, h.3⟩, he₁⟩)
    (fun _ h => ⟨⟨h.1, h.2, h.3⟩, he₂⟩) (fun _ _ h => ⟨h.1, h.2, h.3⟩) (fun _ h => h.3)
    (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (mpre_sat hs hsl hp.fit₁ hp.fit₂ hp.apart) h

/-- The issue-level fetch past the end of a code fails. -/
theorem fetch_end (b : BitVec 64) (code : Array (BitVec 32)) (hs : code.size < 2 ^ 32) :
    Wave.fetch b code (b + BitVec.ofNat 64 (4 * code.size)) = none := by
  have h1 : b + BitVec.ofNat 64 (4 * code.size) - b = BitVec.ofNat 64 (4 * code.size) := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have h2 : (BitVec.ofNat 64 (4 * code.size)).toNat = 4 * code.size := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have h3 : ¬ (4 * code.size % 4 = 0 ∧ 4 * code.size / 4 < code.size) := by omega
  simp only [Wave.fetch, h1, h2, h3, ↓reduceIte]

/-! ## #237629 -/

/-- The before code's steps: from every `Ready` state, each `v_mov_b32` is a plain ALU issue. -/
theorem before_next (b : BitVec 64) (s t : WaveState cfg) (hr : Ready s) (_ : True)
    (h : (aluMachine cfg).step b Pr237629.before s = .next t) :
    ∃ ws n, DataW ws ∧ True ∧ t = issuePost s (.clearError :: ws) n ∧
      ∀ x, (aluMachine cfg).step b Pr237629.before { s with wait := x } =
        .next (issuePost { s with wait := x } (.clearError :: ws) n) := by
  obtain ⟨w, hw, -⟩ := aluStep_fetch h
  obtain ⟨k, hk, rfl⟩ := fetch_extract hw
  have hk2 : k = 0 ∨ k = 1 := by
    have : Pr237629.before.size = 2 := rfl
    omega
  rcases hk2 with rfl | rfl
  · rw [Pr237629.step_movV (code := Pr237629.before) hr hw Pr237629.dec_b0 rfl Pr237629.cb_mov0
      rfl Pr237629.dsts_mov0 vD0 Pr237629.vs0_v3] at h
    cases h
    exact ⟨_, 1, dataW_vWrites _ _ _ _, trivial, rfl, fun x =>
      Pr237629.step_movV (s := { s with wait := x }) (ready_wait hr x) hw Pr237629.dec_b0 rfl
        Pr237629.cb_mov0 rfl Pr237629.dsts_mov0 vD0 Pr237629.vs0_v3⟩
  · rw [Pr237629.step_movV (code := Pr237629.before) hr hw Pr237629.dec_b1 rfl Pr237629.cb_mov1
      rfl Pr237629.dsts_mov1 vD1 Pr237629.vs0_v2] at h
    cases h
    exact ⟨_, 1, dataW_vWrites _ _ _ _, trivial, rfl, fun x =>
      Pr237629.step_movV (s := { s with wait := x }) (ready_wait hr x) hw Pr237629.dec_b1 rfl
        Pr237629.cb_mov1 rfl Pr237629.dsts_mov1 vD1 Pr237629.vs0_v2⟩

/-- The PCs of the after code: its entry and its exit. -/
def afterPcs (b : BitVec 64) (p : BitVec 64) : Prop :=
  p = b + BitVec.ofNat 64 (4 * 0) ∨ p = b + BitVec.ofNat 64 (4 * 2)

/-- The after code's steps: from a `Ready` state at its entry, `v_pk_mov_b32` is a plain ALU issue
to its exit; at its exit nothing is fetched. -/
theorem after_next (b : BitVec 64) (s t : WaveState cfg) (hr : Ready s) (hp : afterPcs b s.pc)
    (h : (aluMachine cfg).step b Pr237629.after s = .next t) :
    ∃ ws n, DataW ws ∧ afterPcs b (s.pc + BitVec.ofNat 64 (4 * n)) ∧
      t = issuePost s (.clearError :: ws) n ∧
      ∀ x, (aluMachine cfg).step b Pr237629.after { s with wait := x } =
        .next (issuePost { s with wait := x } (.clearError :: ws) n) := by
  have hs : Pr237629.after.size < 2 ^ 32 := by decide
  obtain ⟨w, hw, -⟩ := aluStep_fetch h
  rcases hp with hp | hp
  · have hf := fetch_at b Pr237629.after 0 (by decide) hs
    rw [← hp, hw] at hf
    cases hf
    rw [Pr237629.step_pk (code := Pr237629.after) hr hw Pr237629.dec_a0] at h
    cases h
    exact ⟨_, 2, Pr237629.dataW_regWords _ _ _ _, .inr (by rw [hp, BitVec.add_assoc]; rfl), rfl,
      fun x => Pr237629.step_pk (s := { s with wait := x }) (ready_wait hr x) hw
        Pr237629.dec_a0⟩
  · have hf : Wave.fetch b Pr237629.after (b + BitVec.ofNat 64 (4 * 2)) = none :=
      fetch_end b Pr237629.after hs
    rw [← hp, hw] at hf
    cases hf

/-- **V5 machine, PR #237629, any inputs** (`Pr237629.equiv` on the wave machine; the inputs may
complete wait counters at any step). -/
theorem equiv237629Rel {inp : RjIsa.Machine.Inputs} (b₁ b₂ : BitVec 64) (hp : Placed b₁ 2 b₂ 2) :
    MEquiv inp (lanes 0 ++ lanes 1) b₁ Pr237629.before b₂ Pr237629.after :=
  liftR (P₁ := fun _ => True) (P₂ := afterPcs b₂) hp
    (waitBlind_ready (fun _ => True) (before_next b₁))
    (waitBlind_ready (afterPcs b₂) (after_next b₂)) trivial (.inl (by simp))
    (Pr237629.equivAt b₁ b₂)

/-! ## Codes of one-word instructions -/

/-- The step property of `waitBlind_ready` for `code` at `b` and the PCs `P`. -/
def NextW (b : BitVec 64) (code : Array (BitVec 32)) (P : BitVec 64 → Prop) : Prop :=
  ∀ s t, Ready s → P s.pc → (aluMachine cfg).step b code s = .next t →
    ∃ ws n, DataW ws ∧ P (s.pc + BitVec.ofNat 64 (4 * n)) ∧
      t = issuePost s (.clearError :: ws) n ∧
      ∀ x, (aluMachine cfg).step b code { s with wait := x } =
        .next (issuePost { s with wait := x } (.clearError :: ws) n)

/-- A one-word plain issue whose step from the state with any wait counters is the same issue. -/
theorem next1 {b : BitVec 64} {code : Array (BitVec 32)} {s t : WaveState cfg} {ws : List Write}
    (hdw : DataW ws) (h : (aluMachine cfg).step b code s = .next t)
    (hs : (aluMachine cfg).step b code s = .next (issuePost s (.clearError :: ws) 1))
    (hx : ∀ x, (aluMachine cfg).step b code { s with wait := x } =
      .next (issuePost { s with wait := x } (.clearError :: ws) 1)) :
    ∃ ws n, DataW ws ∧ True ∧ t = issuePost s (.clearError :: ws) n ∧
      ∀ x, (aluMachine cfg).step b code { s with wait := x } =
        .next (issuePost { s with wait := x } (.clearError :: ws) n) := by
  rw [hs] at h
  cases h
  exact ⟨ws, 1, hdw, trivial, rfl, hx⟩

theorem next243196b (b : BitVec 64) : NextW b Pr243196.before fun _ => True := by
  intro s t hr _ h
  obtain ⟨w, hw, -⟩ := aluStep_fetch h
  obtain ⟨k, hk, rfl⟩ := fetch_extract hw
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by have : Pr243196.before.size = 3 := rfl; omega
  rcases hk' with rfl | rfl | rfl
  · exact next1 (dataW_scc _) h (step_cmpEq hr hw Pr243196.dec_b0)
      fun x => step_cmpEq (ready_wait hr x) hw Pr243196.dec_b0
  · exact next1 (dataW_sgpr 0 _) h (step_selM1 hr hw Pr243196.dec_b1)
      fun x => step_selM1 (ready_wait hr x) hw Pr243196.dec_b1
  · exact next1 (dataW_vWrites _ _ _ _) h (step_orS0 hr hw Pr243196.dec_b2)
      fun x => step_orS0 (ready_wait hr x) hw Pr243196.dec_b2

theorem next243196a (b : BitVec 64) : NextW b Pr243196.after fun _ => True := by
  intro s t hr _ h
  obtain ⟨w, hw, -⟩ := aluStep_fetch h
  obtain ⟨k, hk, rfl⟩ := fetch_extract hw
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by have : Pr243196.after.size = 3 := rfl; omega
  rcases hk' with rfl | rfl | rfl
  · exact next1 (dataW_scc _) h (step_cmpLg hr hw Pr243196.dec_a0)
      fun x => step_cmpLg (ready_wait hr x) hw Pr243196.dec_a0
  · exact next1 (dataW_vcc _) h (step_selVcc hr hw Pr243196.dec_a1)
      fun x => step_selVcc (ready_wait hr x) hw Pr243196.dec_a1
  · exact next1 (dataW_vWrites _ _ _ _) h (step_cndM1 hr hw Pr243196.dec_a2)
      fun x => step_cndM1 (ready_wait hr x) hw Pr243196.dec_a2

/-- **V5 machine, PR #243196, any inputs** (`Pr243196.equiv` on the wave machine; the inputs may
complete wait counters at any step). -/
theorem equiv243196Rel {inp : RjIsa.Machine.Inputs} (b₁ b₂ : BitVec 64) (hp : Placed b₁ 3 b₂ 3) :
    MEquiv inp (lanes 0) b₁ Pr243196.before b₂ Pr243196.after :=
  liftR (P₁ := fun _ => True) (P₂ := fun _ => True) hp
    (waitBlind_ready (fun _ => True) (next243196b b₁))
    (waitBlind_ready (fun _ => True) (next243196a b₂)) trivial trivial (Pr243196.equivAt b₁ b₂)

theorem next230701b (b : BitVec 64) : NextW b Pr230701.before fun _ => True := by
  intro s t hr _ h
  obtain ⟨w, hw, -⟩ := aluStep_fetch h
  obtain ⟨k, hk, rfl⟩ := fetch_extract hw
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    have : Pr230701.before.size = 4 := rfl; omega
  rcases hk' with rfl | rfl | rfl | rfl
  · exact next1 (dataW_scc _) h (step_cmpEq hr hw Pr230701.dec_b0)
      fun x => step_cmpEq (ready_wait hr x) hw Pr230701.dec_b0
  · exact next1 (dataW_sgpr 0 _) h (step_sel1 hr hw Pr230701.dec_b1)
      fun x => step_sel1 (ready_wait hr x) hw Pr230701.dec_b1
  · exact next1 (dataW_vWrites _ _ _ _) h (step_lshr31 hr hw Pr230701.dec_b2)
      fun x => step_lshr31 (ready_wait hr x) hw Pr230701.dec_b2
  · exact next1 (dataW_vWrites _ _ _ _) h (step_andS0 hr hw Pr230701.dec_b3)
      fun x => step_andS0 (ready_wait hr x) hw Pr230701.dec_b3

theorem next230701a (b : BitVec 64) : NextW b Pr230701.after fun _ => True := by
  intro s t hr _ h
  obtain ⟨w, hw, -⟩ := aluStep_fetch h
  obtain ⟨k, hk, rfl⟩ := fetch_extract hw
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    have : Pr230701.after.size = 4 := rfl; omega
  rcases hk' with rfl | rfl | rfl | rfl
  · exact next1 (dataW_scc _) h (step_cmpEq hr hw Pr230701.dec_a0)
      fun x => step_cmpEq (ready_wait hr x) hw Pr230701.dec_a0
  · exact next1 (dataW_vWrites _ _ _ _) h (step_lshr31 hr hw Pr230701.dec_a1)
      fun x => step_lshr31 (ready_wait hr x) hw Pr230701.dec_a1
  · exact next1 (dataW_vcc _) h (step_selVcc hr hw Pr230701.dec_a2)
      fun x => step_selVcc (ready_wait hr x) hw Pr230701.dec_a2
  · exact next1 (dataW_vWrites _ _ _ _) h (step_cnd0 hr hw Pr230701.dec_a3)
      fun x => step_cnd0 (ready_wait hr x) hw Pr230701.dec_a3

/-- **V5 machine, PR #230701, any inputs** (`Pr230701.equiv` on the wave machine; the inputs may
complete wait counters at any step). -/
theorem equiv230701Rel {inp : RjIsa.Machine.Inputs} (b₁ b₂ : BitVec 64) (hp : Placed b₁ 4 b₂ 4) :
    MEquiv inp (lanes 0) b₁ Pr230701.before b₂ Pr230701.after :=
  liftR (P₁ := fun _ => True) (P₂ := fun _ => True) hp
    (waitBlind_ready (fun _ => True) (next230701b b₁))
    (waitBlind_ready (fun _ => True) (next230701a b₂)) trivial trivial (Pr230701.equivAt b₁ b₂)

theorem next241946b (b : BitVec 64) : NextW b Pr241946.before fun _ => True := by
  intro s t hr _ h
  obtain ⟨w, hw, -⟩ := aluStep_fetch h
  obtain ⟨k, hk, rfl⟩ := fetch_extract hw
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
    have : Pr241946.before.size = 4 := rfl; omega
  rcases hk' with rfl | rfl | rfl | rfl
  · exact next1 (DataW.append (dataW_sgpr 3 _) (dataW_scc _)) h
      (step_addI hr hw Pr241946.dec_b0) fun x => step_addI (ready_wait hr x) hw Pr241946.dec_b0
  · exact next1 (dataW_scc _) h (step_cmpGe hr hw Pr241946.dec_b1)
      fun x => step_cmpGe (ready_wait hr x) hw Pr241946.dec_b1
  · exact next1 (dataW_sgpr 0 _) h (step_selS3S2 hr hw Pr241946.dec_b2)
      fun x => step_selS3S2 (ready_wait hr x) hw Pr241946.dec_b2
  · exact next1 (dataW_vWrites _ _ _ _) h (step_movS0 hr hw Pr241946.dec_b3)
      fun x => step_movS0 (ready_wait hr x) hw Pr241946.dec_b3

theorem next241946a (b : BitVec 64) : NextW b Pr241946.after fun _ => True := by
  intro s t hr _ h
  obtain ⟨w, hw, -⟩ := aluStep_fetch h
  obtain ⟨k, hk, rfl⟩ := fetch_extract hw
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by have : Pr241946.after.size = 3 := rfl; omega
  rcases hk' with rfl | rfl | rfl
  · exact next1 (dataW_scc _) h (step_cmpGe hr hw Pr241946.dec_a0)
      fun x => step_cmpGe (ready_wait hr x) hw Pr241946.dec_a0
  · exact next1 (DataW.append (dataW_sgpr 0 _) (dataW_scc _)) h
      (step_addc hr hw Pr241946.dec_a1) fun x => step_addc (ready_wait hr x) hw Pr241946.dec_a1
  · exact next1 (dataW_vWrites _ _ _ _) h (step_movS0 hr hw Pr241946.dec_a2)
      fun x => step_movS0 (ready_wait hr x) hw Pr241946.dec_a2

/-- **V5 machine, PR #241946, any inputs** (`Pr241946.equiv` on the wave machine; the inputs may
complete wait counters at any step). -/
theorem equiv241946Rel {inp : RjIsa.Machine.Inputs} (b₁ b₂ : BitVec 64) (hp : Placed b₁ 4 b₂ 3) :
    MEquiv inp (.sgpr 0 :: lanes 0) b₁ Pr241946.before b₂ Pr241946.after :=
  liftR (P₁ := fun _ => True) (P₂ := fun _ => True) hp
    (waitBlind_ready (fun _ => True) (next241946b b₁))
    (waitBlind_ready (fun _ => True) (next241946a b₂)) trivial trivial (Pr241946.equivAt b₁ b₂)

end RjIsa.Logic.Examples.Machine.V5
