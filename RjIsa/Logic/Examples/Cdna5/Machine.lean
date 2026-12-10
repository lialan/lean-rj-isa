-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.MachineLift
import RjIsa.Logic.Examples.Cdna5.Pr247220

/-!
# V5 on gfx1250: the wave machine

The gfx1250 V5 equivalence (`Pr247220`) restated over the gfx1250 wave machine of
`RjIsa.Machine` (`Logic.Cdna5.mmachine`, `Isa.cdna5` with the cdna5 table): the before code at
`b₁` and the after code at `b₂` are bytes of one memory image, fetched through the instruction
cache and the address space, and issued by the machine's `step` with the clocks the inputs stream
(`MEquiv`).

The theorem is the issue-level `equivAt` lifted by `Logic.Cdna5.Equiv.lift` (`lift`). The
precondition `MPre Ready b₁ c₁ b₂ c₂` of a machine state is `Ready` of its wave, `Idle` (no
retained memory request, the wave not sleeping, no pending memory trap) and `Loaded` for both
codes. The inputs complete no wait counter (`inp.releases k = []`) and the two placements fit and
do not overlap (`Placed`), which makes `MPre` satisfiable (`Logic.Cdna5.mpre_sat`). The
observation is the issue-level one of the wave: lanes 0-31 of `v0`.
-/

namespace RjIsa.Logic.Examples.Cdna5.Machine

open RjIsa RjIsa.Logic RjIsa.Logic.Examples.Cdna5

/-- The two codes fit below `2^64` (with the 16-byte window margin) and do not overlap (the cdna4
`Examples.Machine.V5.Placed`). -/
structure Placed (b₁ : BitVec 64) (n₁ : Nat) (b₂ : BitVec 64) (n₂ : Nat) : Prop where
  fit₁ : b₁.toNat + 4 * n₁ + 16 ≤ 2 ^ 64
  fit₂ : b₂.toNat + 4 * n₂ + 16 ≤ 2 ^ 64
  apart : b₁.toNat + 4 * n₁ ≤ b₂.toNat ∨ b₂.toNat + 4 * n₂ ≤ b₁.toNat

/-- A V5 equivalence on the gfx1250 wave machine: the codes `c₁` at `b₁` and `c₂` at `b₂` in
memory, inputs `inp`, live-out cells `cs`. -/
abbrev MEquiv (inp : RjIsa.Machine.Inputs) (cs : List Cell) (b₁ : BitVec 64)
    (c₁ : Array (BitVec 32)) (b₂ : BitVec 64) (c₂ : Array (BitVec 32)) : Prop :=
  Equiv (Logic.Cdna5.mmachine cfg Exec.Table.forms5 inp) (Logic.Cdna5.MPre Ready b₁ c₁ b₂ c₂)
    (Logic.Cdna5.mobs (obs cs))
    (Logic.Cdna5.mregion b₁ c₁.size (Logic.Cdna5.MPre Ready b₁ c₁ b₂ c₂))
    (Logic.Cdna5.mregion b₂ c₂.size (Logic.Cdna5.MPre Ready b₁ c₁ b₂ c₂))

/-- A dispatched gfx1250 wave is `Ready` and not sleeping. -/
theorem ready_idle_sat : ∃ s : WaveState cfg, Ready s ∧ s.sleep.cycles = 0 := by
  obtain ⟨s, hs⟩ := ready_sat
  exact ⟨{ s with sleep := {} }, ⟨hs.1, hs.2, hs.3, hs.4⟩, rfl⟩

/-- **The gfx1250 V5 lift.** An issue-level V5 equivalence at bases `b₁`, `b₂` holds on the
gfx1250 wave machine for inputs that complete no wait counter and placements that fit and do not
overlap. -/
theorem lift {inp : RjIsa.Machine.Inputs} (hrel : ∀ k, inp.releases k = []) {cs : List Cell}
    {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} (hp : Placed b₁ c₁.size b₂ c₂.size)
    (h : Equiv (Logic.Cdna5.aluMachine cfg) Ready (obs cs) (region b₁ c₁) (region b₂ c₂)) :
    MEquiv inp cs b₁ c₁ b₂ c₂ := by
  obtain ⟨s, hs, hsl⟩ := ready_idle_sat
  exact Logic.Cdna5.Equiv.lift (pre := Ready) (obs := obs cs) hrel
    (fun _ _ h => ⟨h.1, h.2, h.3, h.4⟩) (fun _ h => h.1) (fun _ _ _ => Iff.rfl)
    (Logic.Cdna5.mpre_sat hs hsl hs.pend hp.fit₁ hp.fit₂ hp.apart) h

/-- **V5 machine on gfx1250, PR #247220** (`Pr247220.equiv` on the gfx1250 wave machine), for
PERMLANE16 (`cross` false) and PERMLANEX16. -/
theorem equiv247220 (cross : Bool) {inp : RjIsa.Machine.Inputs} (hrel : ∀ k, inp.releases k = [])
    (b₁ b₂ : BitVec 64) (hp : Placed b₁ 4 b₂ 1) :
    MEquiv inp (lanes 0) b₁ (Pr247220.before cross) b₂ Pr247220.after :=
  lift hrel hp (Pr247220.equivAt cross b₁ b₂)

end RjIsa.Logic.Examples.Cdna5.Machine
