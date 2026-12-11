-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Basic

/-!
# gfx1250 exported goals of regions entered with memory in flight

rj_isa_diff's contract says `pending_effects` `DISJOINT` when memory operations issued before the
region may still be outstanding at its entry, none of them writing a location the region reads
or writes. `tools/isadiff/export_lean.py --arch cdna5` exports such a region only when every
in-flight operation, on both sides, has no register destination, and no region instruction
waits on a counter. Its goal then states the precondition `PreInflight` in place of `Pre`
(`docs/auto.md`, "Memory in flight at the entry").

What the issue-level state holds of an in-flight operation is the wait counters its tokens
occupy, so `PreInflight k` is `Pre k` without `idle` (every wait counter 0): the counters are
arbitrary (`pre_iff_inflight`; `preInflight_wait`: a change of the counters keeps it). The rest
of `Pre` stays, `noMemTrap` included: an in-flight operation without destinations does not
raise a memory trap (on gfx1250 the only such operation the PRs show, `global_prefetch_b8`, is
a no-op in rocjitsu and in the model, `docs/auto.md`).

The issue step (`Logic.Cdna5.machine`) does not model the operations' completion. What the goal
assumes of it: a completion changes no cell (no register destination) and no memory the region
reads (the contract has no memory in the region), so its only effect on the wave is releasing
counters. The machine-level theorem of a proved region covers the completions at any step
(`RjIsa.Logic.Cdna5.Equiv.liftRel`, `RjIsa.Logic.Cdna5.Auto.mequiv_of_progs`).

`InputsOnlyInflight` is `InputsOnly` under `PreInflight`.
-/

namespace RjIsa.Logic.Export.Cdna5

open RjIsa RjIsa.Logic
open RjIsa.Logic.Export (Key Contract)

/-- The precondition of a gfx1250 exported goal whose region is entered with memory operations
in flight: `Pre` without `idle`, so the wait counters are arbitrary. -/
structure PreInflight (k : Contract) (s : WaveState cfg) : Prop where
  mode : s.mode = k.mode
  issuable : RjIsa.Step.issuable s = true
  /-- No memory trap pending: the in-flight operations raise none. -/
  noMemTrap : s.trap.pendingMemoryTrap = .none
  /-- rj_isa_diff's wave: every lane in the VGPR write mask. -/
  writeMask : s.vgprWriteMaskView = cfg.laneMask
  exec : k.execNonzero = true → s.execMask ≠ 0
  cons : ∀ c ∈ k.constraints, holds s c
  masks : ∀ p ∈ k.inputMasks, ∀ l < waveLanes, s.readCell (.vgpr p.1 l) &&& ~~~p.2 = 0

/-- **The in-flight assumption at the issue level**: `PreInflight` is `Pre` with the wait
counters released. -/
theorem pre_iff_inflight (k : Contract) (s : WaveState cfg) :
    Pre k s ↔ PreInflight k s ∧ s.wait = {} :=
  ⟨fun h => ⟨⟨h.mode, h.issuable, h.noMemTrap, h.writeMask, h.exec, h.cons, h.masks⟩, h.idle⟩,
    fun ⟨h, hw⟩ => ⟨h.mode, h.issuable, hw, h.noMemTrap, h.writeMask, h.exec, h.cons, h.masks⟩⟩

theorem preInflight_of_pre {k : Contract} {s : WaveState cfg} (h : Pre k s) : PreInflight k s :=
  ((pre_iff_inflight k s).1 h).1

/-- `PreInflight` says nothing of the wait counters. -/
theorem preInflight_wait {k : Contract} {s : WaveState cfg} (h : PreInflight k s)
    (x : WaitCounters) : PreInflight k { s with wait := x } :=
  ⟨h.mode, h.issuable, h.noMemTrap, h.writeMask, h.exec, h.cons, h.masks⟩

/-- A dispatched wave with the contract's MODE satisfies `PreInflight` without constraints or
input masks. -/
theorem preInflight_sat (k : Contract) (hc : k.constraints = []) (hm : k.inputMasks = []) :
    ∃ s, PreInflight k s :=
  let ⟨s, h⟩ := pre_sat k hc hm
  ⟨s, preInflight_of_pre h⟩

/-- The contract's entry relation on one side under `PreInflight` (`InputsOnly`). -/
def InputsOnlyInflight {κ : Type} (M : Machine κ (WaveState cfg) (BitVec 64)) (k : Contract)
    (r : Region κ (WaveState cfg) (BitVec 64)) : Prop :=
  ∀ s f, PreInflight k s → PreInflight k (fill k s f) → ∀ t t', r.Reach M s (.exit t) →
    r.Reach M (fill k s f) (.exit t') → ∀ ω, Obs k t ω ↔ Obs k t' ω

end RjIsa.Logic.Export.Cdna5
