-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Inflight

/-!
# gfx1250 exported goals of regions that wait, with memory in flight at the entry

A region may wait on a wait counter (`s_wait_loadcnt`, `_storecnt`, `_dscnt`, `_kmcnt`,
`_loadcnt_dscnt`, `_storecnt_dscnt`, `_asynccnt`, `_tensorcnt`, `s_wait_idle`): the issue
installs the instruction's target (`WaitTarget`) and the wave continues when the counters satisfy
it (`WaitTarget.satisfied`), else it stalls (`Exec.Event.apply`, `waitFor`). Under `Pre` every
counter is 0 (`idle`), which satisfies every target, so a goal over `Pre` needs nothing more. With
memory in flight at the entry (`PreInflight`, any counters) the goal states that the counters
satisfy every target of the two regions' waits: `PreWait k ws` is `PreInflight k` with
`∀ t ∈ ws, t.satisfied s.wait` (`ws` lists the targets, old's then new's).

What that assumes of the in-flight operations: when the wave issues the region, the operations
it waits on have completed and released their counters (the counters are at most the targets).
On the gfx1250 wave machine the wave's own memory requests complete before it issues again:
`issueRouted1` (`RjIsa/Machine/Cdna5/Mem.lean:47-80`) completes the request at its issue and
releases its tokens (`:58-63`), or retains it with the wave in `vmRetry` (`:54-57`) until
`retryStep` (`:227-243`) completes it, releases the tokens and sets the wave running again
(`:237`). So at the region's entry nothing the wave issued is outstanding in the model, its
loads have written their destinations, and the counters hold only what the inputs still complete
(`Inputs.releases`).

`preWait_sat_of`: `PreWait` is satisfiable when the contract's constraints hold of `satState`
(zero counters satisfy every target). `InputsOnlyWait` is `InputsOnly` under `PreWait`.
-/

namespace RjIsa.Logic.Export.Cdna5

open RjIsa RjIsa.Logic
open RjIsa.Logic.Export (Contract)

/-- The precondition of a gfx1250 exported goal whose regions wait on wait counters, with memory
in flight at the entry: `PreInflight`, and the counters satisfy every target `ws` of the regions'
waits. -/
structure PreWait (k : Contract) (ws : List WaitTarget) (s : WaveState cfg) : Prop where
  inflight : PreInflight k s
  /-- Every wait of the regions continues: the counters satisfy its target. -/
  waits : ∀ t ∈ ws, t.satisfied s.wait = true

/-- `PreWait` says nothing more of the counters than the targets. -/
theorem preWait_wait {k : Contract} {ws : List WaitTarget} {s : WaveState cfg}
    (h : PreWait k ws s) (x : WaitCounters) (hx : ∀ t ∈ ws, t.satisfied x = true) :
    PreWait k ws { s with wait := x } :=
  ⟨preInflight_wait h.inflight x, hx⟩

/-- **`PreWait` is satisfiable** when the contract's constraints hold of `satState` (checked by
evaluation) and it has no input masks: `satState` has zero counters. -/
theorem preWait_sat_of (k : Contract) (ws : List WaitTarget)
    (hc : k.constraints.all (holdsB (satState k)) = true) (hm : k.inputMasks = []) :
    ∃ s, PreWait k ws s := by
  have hi : Step.issuable (WaveState.dispatchRaw cfg default 0) = true := rfl
  have he : (WaveState.dispatchRaw cfg default 0).execMask ≠ 0 := by decide
  have hw : (WaveState.dispatchRaw cfg default 0).vgprWriteMaskView = cfg.laneMask := by
    simp [WaveState.vgprWriteMaskView, WaveState.dispatchRaw]
  rw [List.all_eq_true] at hc
  refine ⟨satState k, ⟨⟨rfl, ?_, rfl, hw, fun _ => he, fun c h => holds_of_holdsB (hc c h),
    by simp [hm]⟩, fun t _ => ?_⟩⟩
  · exact (WavePilot.issuable_congr (s := WaveState.dispatchRaw cfg default 0) rfl rfl rfl rfl rfl
      rfl rfl rfl).trans hi
  · show t.satisfied {} = true
    simp [WaitTarget.satisfied, BitVec.le_def]

/-- The contract's entry relation on one side under `PreWait` (`InputsOnly`). -/
def InputsOnlyWait {κ : Type} (M : Machine κ (WaveState cfg) (BitVec 64)) (k : Contract)
    (ws : List WaitTarget) (r : Region κ (WaveState cfg) (BitVec 64)) : Prop :=
  ∀ s f, PreWait k ws s → PreWait k ws (fill k s f) → ∀ t t', r.Reach M s (.exit t) →
    r.Reach M (fill k s f) (.exit t') → ∀ ω, Obs k t ω ↔ Obs k t' ω

end RjIsa.Logic.Export.Cdna5
