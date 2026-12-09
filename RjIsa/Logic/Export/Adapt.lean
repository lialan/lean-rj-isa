-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export
import RjIsa.Logic.Examples.V5.Run

/-!
# Exported goals from hand-stated V5 theorems

A V5 theorem (`docs/v5.md`) states `Equiv (aluMachine cfg) Ready (obs cs) (region b₁ before)
(region b₂ after)`: from every `Ready` state both windows run to their end and agree on the
cells `cs`. An exported goal (`RjIsa.Logic.Export`) has the contract's precondition, which
implies `Ready` (`ready_of_pre`), and observes the contract's live-outs: the callee-saved SGPRs,
EXEC, and some VGPRs. `goal_of_v5` gives the exported goal from the V5 theorem and, for each side,
the write footprint of its instructions (`Prog`: the issue at each instruction start writes only
footprint cells, `StepAt`), when every live-out is outside both footprints or a VGPR whose lanes
`cs` lists (`Item.FrameOk`, checked by evaluation).
-/

namespace RjIsa.Logic.Export

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Logic.WaveAlu
open RjIsa.Logic.Examples.V5

/-- The contract's precondition implies `Ready` when its MODE has VSKIP and GPR indexing off. -/
theorem ready_of_pre {k : Contract} (hv : k.mode.getLsbD Step.vskipBit = false)
    (hg : k.mode.getLsbD WaveState.modeGprIdxEnBit = false) {s : WaveState cfg} (h : k.Pre s) :
    Ready s :=
  ⟨by rw [h.mode]; exact hv, by simp only [WaveState.gprIdxEn, h.mode, hg, Bool.and_false],
    h.issuable⟩

/-- The issue at word `k` of the code placed at `b`: from every `Ready` state there, the step is
a `next` issue of size `n` whose writes are data writes inside the footprint `W`. -/
def StepAt (b : BitVec 64) (code : Array (BitVec 32)) (W : Footprint) (k n : Nat) : Prop :=
  ∀ s : WaveState cfg, Ready s → s.pc = b + BitVec.ofNat 64 (4 * k) →
    ∃ ws, DataW ws ∧ (∀ x, W x = false → Loc.cell x ∉ writeSet ws) ∧
      (aluMachine cfg).step b code s = .next (issuePost s (.clearError :: ws) n)

/-- The straight-line program of a region: its instruction starts and sizes `P`, each issue
inside the footprint `W` (the PC cells in `W`), each start followed by a start or the end. -/
structure Prog (b : BitVec 64) (code : Array (BitVec 32)) (W : Footprint) (P : List (Nat × Nat)) :
    Prop where
  steps : ∀ p ∈ P, StepAt b code W p.1 p.2
  next : ∀ p ∈ P, p.1 + p.2 = code.size ∨ ∃ q ∈ P, q.1 = p.1 + p.2
  start : code.size = 0 ∨ ∃ p ∈ P, p.1 = 0
  size : code.size < 2 ^ 32
  pc : W .pcLo = true ∧ W .pcHi = true

/-- The invariant of a program run: `Ready`, the PC at a start or at the end. -/
def Prog.J (b : BitVec 64) (code : Array (BitVec 32)) (P : List (Nat × Nat)) (s : WaveState cfg) :
    Prop :=
  Ready s ∧ (s.pc = b + BitVec.ofNat 64 (4 * code.size) ∨
    ∃ p ∈ P, s.pc = b + BitVec.ofNat 64 (4 * p.1))

theorem ne_of_footprint {W : Footprint} {x y : Cell} (hx : W x = false) (hy : W y = true) :
    x ≠ y := by
  rintro rfl
  rw [hy] at hx
  cases hx

theorem Prog.modifies {b : BitVec 64} {code : Array (BitVec 32)} {W : Footprint}
    {P : List (Nat × Nat)} (hp : Prog b code W P) :
    Modifies ((region b code).sys (aluMachine cfg)) ((region b code).exitTest (aluMachine cfg))
      (Prog.J b code P) (fun s x => s.readCell x) (fun x => W x = true) := by
  intro s t ⟨hr, hpc⟩ hex hst
  rcases hpc with hpc | ⟨p, hmem, hpc⟩
  · rw [exitTest_at b code code.size hpc (Nat.le_refl _) hp.size] at hex
    simp at hex
  · obtain ⟨ws, hd, hw, he⟩ := hp.steps p hmem s hr hpc
    have he' : (region b code).sys (aluMachine cfg) s =
        .next (issuePost s (.clearError :: ws) p.2) := he
    rw [he'] at hst
    obtain rfl := RjIsa.Logic.Step.next.inj hst
    refine ⟨⟨post_ready p.2 hd hr, ?_⟩, fun x hx => ?_⟩
    · have ht := post_pc b (.clearError :: ws) p.2 hpc
      rcases hp.next p hmem with h | ⟨q, hq, hqe⟩
      · exact .inl (by rw [ht, h])
      · exact .inr ⟨q, hq, by rw [ht, hqe]⟩
    · have hx' : W x = false := by simpa using hx
      exact (post_cell (hw x hx') (ne_of_footprint hx' hp.pc.1)
        (ne_of_footprint hx' hp.pc.2)).symm

theorem Prog.init {b : BitVec 64} {code : Array (BitVec 32)} {W : Footprint}
    {P : List (Nat × Nat)} (hp : Prog b code W P) {s : WaveState cfg} (hr : Ready s) :
    Prog.J b code P ((region b code).init (aluMachine cfg) s) := by
  refine ⟨ready_init hr, ?_⟩
  rcases hp.start with h | ⟨p, hmem, h0⟩
  · exact .inl (by rw [init_pc, h])
  · exact .inr ⟨p, hmem, by rw [init_pc, h0]⟩

theorem vgpr_mem_lanes {r l : Nat} (hl : l < waveLanes) : Cell.vgpr r l ∈ lanes r :=
  List.mem_map.2 ⟨l, List.mem_range.2 hl, rfl⟩

/-- `lanes r` lists every lane of VGPR `r`. -/
theorem lanes_cover (r : Nat) : ∀ r' ∈ [r], ∀ l < waveLanes, Cell.vgpr r' l ∈ lanes r := by
  intro r' hr l hl
  rw [List.mem_singleton] at hr
  subst hr
  exact vgpr_mem_lanes hl

/-- **Exported goal from a V5 theorem.** The V5 equivalence on the cells `cs`, a contract whose
precondition implies `Ready` and has no constraints or input masks, the two sides' programs, and
the live-outs outside both footprints or VGPRs of `rs` (whose lanes `cs` lists) give the
exported goal on the production issue step. -/
theorem goal_of_v5 {k : Contract} {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {cs : List Cell}
    {rs : List Nat} {W₁ W₂ : Footprint} {P₁ P₂ : List (Nat × Nat)}
    (h : Equiv (aluMachine cfg) Ready (obs cs) (region b₁ c₁) (region b₂ c₂))
    (hc : k.constraints = []) (hm : k.inputMasks = [])
    (hv : k.mode.getLsbD Step.vskipBit = false)
    (hg : k.mode.getLsbD WaveState.modeGprIdxEnBit = false)
    (hcs : ∀ r ∈ rs, ∀ l < waveLanes, Cell.vgpr r l ∈ cs)
    (hp₁ : Prog b₁ c₁ W₁ P₁) (hp₂ : Prog b₂ c₂ W₂ P₂)
    (hok : k.liveOut.all (Item.FrameOk W₁ W₂ rs) = true) :
    Equiv (WavePilot.machine cfg) k.Pre k.Obs (Wave.Region.ofRange b₁ c₁ k.Pre)
      (Wave.Region.ofRange b₂ c₂ k.Pre) :=
  Equiv.of_alu (equiv_of_lanes (issue := aluStep cfg Table.forms) h (Contract.pre_sat k hc hm)
    (fun _ hs => ready_of_pre hv hg hs) hcs hp₁.modifies hp₂.modifies
    (fun _ hs => hp₁.init (ready_of_pre hv hg hs)) (fun _ hs => hp₂.init (ready_of_pre hv hg hs))
    hp₁.pc hp₂.pc hok)

end RjIsa.Logic.Export
