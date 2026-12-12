-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Inflight

/-!
# gfx1250 goals over undefined inactive input lanes

rj_isa_diff's lane-undef contracts list in `vgpr_undef_inactive_old` the VGPRs whose lanes outside
the entry EXEC hold no defined value: the function did not write them (LLVM `undef`). The tester
runs old again with those lanes refilled, and where old's output changes with the refill it
accepts any value of new (`differential.cpp`, `UndefMask`, `refill_undef`). The contract's claim
is so a refinement: every observation new makes is one old makes under some refill of the
undefined lanes.

The exact goal (`Equiv`: both sides from one entry state) is stronger. A pair whose sides read
different undefined lanes is not equivalent from one entry state: PERMLANE16/X16 with FI reads
the source lane also outside EXEC, and in #247220 old reads `v2` there and new reads `v0`.

`EquivU M pre obs U r₁ r₂` states the contract's claim. `pre` can be met, and from every entry
state `s` that satisfies `pre` there is a refill `refill U f s` that also satisfies `pre`, from
which the old region `r₁` reaches its exit with the observations that the new region `r₂`
permits from `s`. `refill U f s` is `s` with lane `l` of VGPR `r` set to `f r l` for each
`r ∈ U` and each lane `l` below 32 outside `s`'s EXEC; nothing else changes.

The proofs are in `RjIsa/Logic/Export/Cdna5/Auto/Undef.lean`.
-/

namespace RjIsa.Logic.Export.Cdna5

open RjIsa RjIsa.Logic

/-- The entry state `s` with lane `l` of VGPR `r` set to `f r l` for each `r ∈ U` and each lane
`l` below 32 outside `s`'s EXEC (`WaveState.execMask`). -/
def refill (U : List Nat) (f : Nat → Nat → BitVec 32) (s : WaveState cfg) : WaveState cfg :=
  U.foldl (fun t r => (List.range waveLanes).foldl (fun t l =>
    if s.execMask.getLsbD l then t else t.writeCell (.vgpr r l) (f r l)) t) s

/-- **Region refinement over refills of undefined lanes.** `pre` can be met. From every state
`s` that satisfies `pre`, some refill of the lanes outside EXEC of the VGPRs `U` satisfies `pre`;
from it `r₁` reaches an exit `t₁`, from `s` `r₂` reaches an exit `t₂`, and the two exit states
permit the same observations. -/
def EquivU {κ Ω : Type} (M : Machine κ (WaveState cfg) (BitVec 64)) (pre : WaveState cfg → Prop)
    (obs : WaveState cfg → Ω → Prop) (U : List Nat)
    (r₁ r₂ : Region κ (WaveState cfg) (BitVec 64)) : Prop :=
  (∃ s, pre s) ∧ ∀ s, pre s → ∃ f : Nat → Nat → BitVec 32, pre (refill U f s) ∧
    ∃ t₁ t₂, r₁.Reach M (refill U f s) (.exit t₁) ∧ r₂.Reach M s (.exit t₂) ∧
      ∀ ω, obs t₁ ω ↔ obs t₂ ω

end RjIsa.Logic.Export.Cdna5
