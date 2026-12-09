-- SPDX-License-Identifier: MIT
import RjIsa.Logic.MachineLift
import RjIsa.Logic.Examples.V5.Pr243196
import RjIsa.Logic.Examples.V5.Pr230701
import RjIsa.Logic.Examples.V5.Pr243098
import RjIsa.Logic.Examples.V5.Pr241946
import RjIsa.Logic.Examples.V5.Pr248230
import RjIsa.Logic.Examples.V5.Pr230701Div
import RjIsa.Logic.Examples.V5.Pr243196Div
import RjIsa.Logic.Examples.V5.Pr237629

/-!
# V5 on the wave machine

The V5 equivalences (`docs/v5.md`: the six of the first unit, the divergent variants of
#230701 and #243196, and #237629) restated over the single-wave machine of `RjIsa.Machine`
(`MachineWave.machine`): the before code at `b₁` and the after code at `b₂` are bytes of one
memory image, fetched through the instruction cache and the address space, and issued by the
machine's `step()` with the clocks the inputs stream (`MEquiv`).

Each theorem is the issue-level `equivAt` lifted by `MachineLift.Equiv.lift` (`lift`). The
precondition `MPre Ready b₁ c₁ b₂ c₂` of a machine state is

* `Ready` of its wave (MODE.VSKIP and GPR indexing off, running, not debug-paused);
* `Idle`: no retained memory request, the wave not sleeping;
* `Loaded` for both codes: the words are the backing's little-endian bytes at `b₁` and `b₂`, the
  64-byte lines their fetch windows meet are executable and on code pages, and each code with a
  16-byte margin fits below `2^64`.

The inputs complete no wait counter (`inp.releases k = []`; the default inputs do not), and the
two placements must fit and not overlap (`Placed`), which makes `MPre` satisfiable
(`MachineLift.mpre_sat`). The observation is the issue-level one of the wave: the live-out cells.
-/

namespace RjIsa.Logic.Examples.Machine.V5

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WaveAlu RjIsa.Logic.MachineLift
open RjIsa.Verify.V5 RjIsa.Logic.Examples.V5

/-- The two codes fit below `2^64` (with the 16-byte window margin) and do not overlap. -/
structure Placed (b₁ : BitVec 64) (n₁ : Nat) (b₂ : BitVec 64) (n₂ : Nat) : Prop where
  fit₁ : b₁.toNat + 4 * n₁ + 16 ≤ 2 ^ 64
  fit₂ : b₂.toNat + 4 * n₂ + 16 ≤ 2 ^ 64
  apart : b₁.toNat + 4 * n₁ ≤ b₂.toNat ∨ b₂.toNat + 4 * n₂ ≤ b₁.toNat

/-- A V5 equivalence on the wave machine: the codes `c₁` at `b₁` and `c₂` at `b₂` in memory,
inputs `inp`, live-out cells `cs`. -/
abbrev MEquiv (inp : RjIsa.Machine.Inputs) (cs : List Cell) (b₁ : BitVec 64)
    (c₁ : Array (BitVec 32)) (b₂ : BitVec 64) (c₂ : Array (BitVec 32)) : Prop :=
  Equiv (MachineWave.machine cfg Table.forms inp) (MPre Ready b₁ c₁ b₂ c₂) (mobs (obs cs))
    (mregion b₁ c₁.size (MPre Ready b₁ c₁ b₂ c₂)) (mregion b₂ c₂.size (MPre Ready b₁ c₁ b₂ c₂))

/-- A dispatched wave is `Ready` and not sleeping. -/
theorem ready_idle_sat : ∃ s : WaveState cfg, Ready s ∧ s.sleep.cycles = 0 := by
  obtain ⟨s, hs⟩ := ready_sat
  exact ⟨{ s with sleep := {} }, ⟨hs.1, hs.2, hs.3⟩, rfl⟩

/-- **The V5 lift.** An issue-level V5 equivalence at bases `b₁`, `b₂` holds on the wave machine
for inputs that complete no wait counter and placements that fit and do not overlap. -/
theorem lift {inp : RjIsa.Machine.Inputs} (hrel : ∀ k, inp.releases k = []) {cs : List Cell}
    {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} (hp : Placed b₁ c₁.size b₂ c₂.size)
    (h : Equiv (aluMachine cfg) Ready (obs cs) (region b₁ c₁) (region b₂ c₂)) :
    MEquiv inp cs b₁ c₁ b₂ c₂ := by
  obtain ⟨s, hs, hsl⟩ := ready_idle_sat
  exact Equiv.lift (pre := Ready) (obs := obs cs) hrel (fun _ _ h => ⟨h.1, h.2, h.3⟩)
    (fun _ h => h.3) (fun _ _ _ => Iff.rfl) (mpre_sat hs hsl hp.fit₁ hp.fit₂ hp.apart) h

variable {inp : RjIsa.Machine.Inputs} (hrel : ∀ k, inp.releases k = []) (b₁ b₂ : BitVec 64)
include hrel

/-- **V5 machine, PR #243196** (`Pr243196.equiv` on the wave machine). -/
theorem equiv243196 (hp : Placed b₁ 3 b₂ 3) :
    MEquiv inp (lanes 0) b₁ Pr243196.before b₂ Pr243196.after :=
  lift hrel hp (Pr243196.equivAt b₁ b₂)

/-- **V5 machine, PR #230701** (`Pr230701.equiv` on the wave machine). -/
theorem equiv230701 (hp : Placed b₁ 4 b₂ 4) :
    MEquiv inp (lanes 0) b₁ Pr230701.before b₂ Pr230701.after :=
  lift hrel hp (Pr230701.equivAt b₁ b₂)

/-- **V5 machine, PR #243098 `test_126`** (`Pr243098.equiv126` on the wave machine). -/
theorem equiv243098_126 (hp : Placed b₁ 3 b₂ 2) :
    MEquiv inp (lanes 0) b₁ Pr243098.before126 b₂ Pr243098.after126 :=
  lift hrel hp (Pr243098.equiv126At b₁ b₂)

/-- **V5 machine, PR #243098 `test_12`** (`Pr243098.equiv12` on the wave machine). -/
theorem equiv243098_12 (hp : Placed b₁ 2 b₂ 2) :
    MEquiv inp (lanes 0) b₁ Pr243098.before12 b₂ Pr243098.after12 :=
  lift hrel hp (Pr243098.equiv12At b₁ b₂)

/-- **V5 machine, PR #241946** (`Pr241946.equiv` on the wave machine). -/
theorem equiv241946 (hp : Placed b₁ 4 b₂ 3) :
    MEquiv inp (.sgpr 0 :: lanes 0) b₁ Pr241946.before b₂ Pr241946.after :=
  lift hrel hp (Pr241946.equivAt b₁ b₂)

/-- **V5 machine, PR #248230** (`Pr248230.equiv` on the wave machine; the after code is empty). -/
theorem equiv248230 (hp : Placed b₁ 2 b₂ 0) :
    MEquiv inp (lanes 0) b₁ Pr248230.before b₂ Pr248230.after :=
  lift hrel hp (Pr248230.equivAt b₁ b₂)

/-- **V5 machine, PR #230701, divergent variant** (`Pr230701Div.equiv` on the wave machine). -/
theorem equiv230701Div (hp : Placed b₁ 6 b₂ 4) :
    MEquiv inp (lanes 0) b₁ Pr230701Div.before b₂ Pr230701Div.after :=
  lift hrel hp (Pr230701Div.equivAt b₁ b₂)

/-- **V5 machine, PR #243196, divergent variant** (`Pr243196Div.equiv` on the wave machine). -/
theorem equiv243196Div (hp : Placed b₁ 5 b₂ 3) :
    MEquiv inp (lanes 0) b₁ Pr243196Div.before b₂ Pr243196Div.after :=
  lift hrel hp (Pr243196Div.equivAt b₁ b₂)

/-- **V5 machine, PR #237629** (`Pr237629.equiv` on the wave machine): two `v_mov_b32` against
one `v_pk_mov_b32 op_sel:[1,0]`. -/
theorem equiv237629 (hp : Placed b₁ 2 b₂ 2) :
    MEquiv inp (lanes 0 ++ lanes 1) b₁ Pr237629.before b₂ Pr237629.after :=
  lift hrel hp (Pr237629.equivAt b₁ b₂)

end RjIsa.Logic.Examples.Machine.V5
