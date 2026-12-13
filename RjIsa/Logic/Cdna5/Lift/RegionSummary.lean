-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Cdna5.Auto.Prog
import RjIsa.Logic.Cdna5.Auto.Wait

/-!
# Single-side region summaries (gfx1250 straight-line ALU regions)

The ISA equivalence proofs of lean-rj-isa compare two regions. Translation validation needs the
run of one region by itself: from every `Ready` wave at the region's entry, the region of `code`
at `b` reaches its exit (the PC just past the last word), and the exit state is the program's
closed form `runW P` of the entry state. `region_reach` is that statement for any program `P`
whose instructions cover the code (`ProgOk`). It is the unary part of
`RjIsa.Logic.Cdna5.Auto.equiv_of_progs`, stated without a second region.

`regionW_reach` is the same for a program with wait instructions (`ProgOkW`), from a wave whose
wait counters satisfy every target the program installs (`ReadyW T`): the waits then issue
without a stall, and the exit state is `runWW P G`, which reads as `runW P` on every cell
(`readCell_runWW`).
-/

namespace RjIsa.Logic.Cdna5.Lift

open RjIsa RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5 RjIsa.Logic.Cdna5.Auto

/-- The entry state of the region of `code` at `b` from wave `s` (only the PC changes). -/
abbrev entry (b : BitVec 64) (code : Array (BitVec 32)) (s : WaveState cfg) : WaveState cfg :=
  (region b code).init (aluMachine cfg) s

/-- **Single-side run.** From every `Ready` wave the region reaches its exit in the state
`runW P (entry b code s)`. -/
theorem region_reach {b : BitVec 64} {code : Array (BitVec 32)} {P : Prog}
    (hs : code.size < 2 ^ 32) (hp : ProgOk b code 0 P) {s : WaveState cfg} (hr : Ready s) :
    (region b code).Reach (aluMachine cfg) s (.exit (runW P (entry b code s))) :=
  run_prog hs P 0 _ hp (ready_init hr) (init_pc b code s)

/-- **Single-side run of a waiting program.** -/
theorem regionW_reach {T : List WaitTarget} {b : BitVec 64} {code : Array (BitVec 32)} {P : Prog}
    {G : List (Option WaitTarget)} (hs : code.size < 2 ^ 32) (hp : ProgOkW b code 0 P G)
    (hT : ∀ t ∈ targets G, t ∈ T) {s : WaveState cfg} (hr : ReadyW T s) :
    (regionW T b code).Reach (aluMachine cfg) s (.exit (runWW P G (entry b code s))) :=
  run_progW hs P G 0 _ hp (ready_init (b := b) (code := code) hr.ready) (waitsOk_of_sub hr.waits hT)
    (init_pc b code s)

/-- The exit of a region run is its only finished outcome. -/
theorem exit_unique {T : List WaitTarget} {b : BitVec 64} {code : Array (BitVec 32)}
    {s t : WaveState cfg} (h : (regionW T b code).Reach (aluMachine cfg) s (.exit t))
    {o : Outcome (WaveState cfg)} (ho : (regionW T b code).Reach (aluMachine cfg) s o)
    (hd : o.Done) : o = .exit t :=
  Reach.det ho h hd trivial

/-- Cells other than the PC read the same at the region entry as before it. -/
theorem readCell_entry (b : BitVec 64) (code : Array (BitVec 32)) (s : WaveState cfg) {x : Cell}
    (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) : (entry b code s).readCell x = s.readCell x :=
  readCell_init b code s h1 h2

/-- **Transfer through an equivalence.** If the regions `r₁` and `r₂` are equivalent on the cells
`cs` from `Ready` waves, and `r₂` reaches the exit state `t₂` from `s`, then `r₁` reaches an exit
state from `s` that agrees with `t₂` on `cs`. The exit of `r₂` is unique (`Reach.det`), so the
equivalence speaks about this `t₂`. -/
theorem equiv_transfer {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {cs : List Cell}
    (he : Equiv (aluMachine cfg) Ready (obs cs) (region b₁ c₁) (region b₂ c₂))
    {s t₂ : WaveState cfg} (hr : Ready s)
    (h₂ : (region b₂ c₂).Reach (aluMachine cfg) s (.exit t₂)) :
    ∃ t₁, (region b₁ c₁).Reach (aluMachine cfg) s (.exit t₁) ∧
      ∀ x ∈ cs, t₁.readCell x = t₂.readCell x := by
  obtain ⟨u₁, u₂, hu₁, hu₂, hobs⟩ := he.2 s hr
  have hu : Outcome.exit u₂ = Outcome.exit t₂ := Reach.det hu₂ h₂ trivial trivial
  injection hu with hu
  subst hu
  exact ⟨u₁, hu₁, (hobs (fun x => u₂.readCell x)).2 (fun _ _ => rfl)⟩

end RjIsa.Logic.Cdna5.Lift
