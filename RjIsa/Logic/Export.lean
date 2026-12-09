-- SPDX-License-Identifier: MIT
import RjIsa.Logic.WaveAlu
import RjIsa.Verify.State

/-!
# rj_isa_diff region pairs as Lean goals (plan §4 Phase 7)

`tools/isadiff/export_lean.py` turns a region pair of rj_isa_diff's `case.json` (the old and new
words, their PCs and the region's contract) into a module under `RjIsa/Logic/Export/Gen/`. This
file is the vocabulary those modules state their goals in (`docs/logic.md`, "rj_isa_diff
export", has the field-by-field mapping):

* `Contract`: the contract's entry side (`mode_old`/`mode_new`, `exec_nonzero`, `constraints`,
  `vgpr_input_masks`, `canary`), its live-outs (`observable`, `vgpr_observable`,
  `vgpr_active_lanes_only`, `exit_masks`, `vgpr_exit_masks`).
* `Contract.Pre`: the precondition. The contract's MODE, the wave issuing, no memory operation
  outstanding (`pending_effects` `NONE`: every wait counter 0), EXEC not zero when the contract
  says so, the constraints and the input masks. Every other location is arbitrary.
* `Contract.Obs`: the permitted observations of an exit state, a set of valuations of the
  live-out keys (`Key`): a scalar location's bits under its mask, SCC, and the lanes of an
  observable VGPR (every lane, or only the lanes in the exit state's EXEC).
* `InputsOnly`: the rest of the contract's entry relation. rj_isa_diff starts the sides equal
  on `entry_equal` only and gives every canary an independent value per side; `Equiv` runs both
  sides from one state, so the old side's observation must not depend on the canaries
  (`relational` recovers the two-state claim).
* `FrameItem`, `Preserves`: the contract's `frame_preserved` clause (each side keeps them), which
  an `Equiv` cannot state because its observation sees the exit states only.

A generated module defines the two regions with `Wave.Region.ofRange` and states
`goal : Prop := Equiv (WavePilot.machine cfg) contract.Pre contract.Obs rOld rNew`, `inputs`
(`InputsOnly` of the old region), `frame`, and the whole contract `full := goal ∧ inputs ∧ frame`.

For proofs: `Contract.obs_iff` (observations agree item by item), `Item.agree_of_frame` and
`equiv_of_lanes` (an equivalence observing some VGPR lanes, plus each side's write footprint,
gives the exported goal), `Contract.pre_sat`.
-/

namespace RjIsa.Logic.Export

open RjIsa RjIsa.Logic

/-- The configuration of every exported goal: gfx950, wave64. The Lean instruction table
(`RjIsa.Exec.Table.forms`) is CDNA4's, so the exporter refuses contracts for other targets. -/
abbrev cfg : WaveConfig := WaveConfig.gfx950Full

/-- The lanes of a wave64 VGPR. -/
abbrev waveLanes : Nat := 64

/-! ## Keys, constraints and the precondition -/

/-- A constrained or observed scalar location: a 32-bit cell, or STATUS.SCC (`scc`). VGPR lanes
are keys `.cell (.vgpr r l)`. -/
inductive Key where
  | cell (x : Cell)
  | scc
  deriving DecidableEq, Repr

/-- The value of a key: the cell, or SCC as 0 or 1. -/
def Key.read (s : WaveState cfg) : Key → BitVec 32
  | .cell x => s.readCell x
  | .scc => if s.readScc then 1 else 0

/-- One entry of the contract's `constraints`, on the entry state. -/
inductive Constraint where
  /-- `known_zero`, `known_one`: the bits of `zero` are 0 and the bits of `one` are 1. -/
  | bits (x : Key) (zero one : BitVec 32)
  /-- `umin`, `umax`: an unsigned range. -/
  | range (x : Key) (lo hi : BitVec 32)
  /-- `equal_to`. -/
  | eq (x y : Key)
  deriving Repr

def Constraint.Holds (s : WaveState cfg) : Constraint → Prop
  | .bits x zero one => x.read s &&& zero = 0 ∧ x.read s &&& one = one
  | .range x lo hi => lo ≤ x.read s ∧ x.read s ≤ hi
  | .eq x y => x.read s = y.read s

/-- One live-out of the contract. -/
inductive Item where
  /-- A scalar location, compared on the bits of the mask (`exit_masks`; all bits otherwise). -/
  | key (x : Key) (m : BitVec 32)
  /-- VGPR `r` on the bits of `m` (`vgpr_exit_masks`), on every lane, or (`active`,
  `vgpr_active_lanes_only`) on the lanes in EXEC at the exit. -/
  | lanes (r : Nat) (m : BitVec 32) (active : Bool)
  deriving Repr

/-- Every bit. -/
abbrev full : BitVec 32 := 0xFFFFFFFF#32

/-- A whole scalar cell. -/
abbrev Item.cell (x : Cell) : Item := .key (.cell x) full

/-- The contract of an exported region pair. -/
structure Contract where
  /-- MODE at the entry (`mode_old`, equal to `mode_new`). -/
  mode : BitVec 32
  /-- `exec_nonzero`. -/
  execNonzero : Bool
  constraints : List Constraint := []
  /-- `vgpr_input_masks`: every lane of the VGPR is within the mask. -/
  inputMasks : List (Nat × BitVec 32) := []
  liveOut : List Item
  /-- `canary`: the scalar keys that start with an independent value on each side (the
  target's SGPRs only; rj_isa_diff zeroes the others on both sides). -/
  canary : List Key := []
  /-- The VGPRs below `vgpr_count` outside `vgpr_entry_equal`: every lane starts with an
  independent value on each side. -/
  vgprCanary : List Nat := []

/-- The precondition of the exported goal. -/
structure Contract.Pre (k : Contract) (s : WaveState cfg) : Prop where
  mode : s.mode = k.mode
  issuable : RjIsa.Step.issuable s = true
  idle : s.wait = {}
  exec : k.execNonzero = true → s.exec ≠ 0
  cons : ∀ c ∈ k.constraints, c.Holds s
  masks : ∀ p ∈ k.inputMasks, ∀ l < waveLanes, s.readCell (.vgpr p.1 l) &&& ~~~p.2 = 0

/-- A dispatched wave with the contract's MODE satisfies a precondition without constraints or
input masks. -/
theorem Contract.pre_sat (k : Contract) (hc : k.constraints = []) (hm : k.inputMasks = []) :
    ∃ s, k.Pre s := by
  have hi : Step.issuable (WaveState.dispatchRaw cfg default 0) = true := rfl
  have he : (WaveState.dispatchRaw cfg default 0).exec ≠ 0 := by decide
  refine ⟨{ WaveState.dispatchRaw cfg default 0 with mode := k.mode },
    ⟨rfl, ?_, rfl, fun _ => he, by simp [hc], by simp [hm]⟩⟩
  exact (WavePilot.issuable_congr (s := WaveState.dispatchRaw cfg default 0) rfl rfl rfl rfl rfl
    rfl rfl rfl).trans hi

/-! ## Observations -/

/-- The valuation `ω` is permitted by item `i` at the exit state `t`. -/
def Item.Holds (t : WaveState cfg) (ω : Key → BitVec 32) : Item → Prop
  | .key x m => ω x = x.read t &&& m
  | .lanes r m a => ∀ l < waveLanes, (a = false ∨ t.exec.getLsbD l = true) →
      ω (.cell (.vgpr r l)) = t.readCell (.vgpr r l) &&& m

/-- The permitted observations of an exit state. -/
def Contract.Obs (k : Contract) (t : WaveState cfg) (ω : Key → BitVec 32) : Prop :=
  ∀ i ∈ k.liveOut, i.Holds t ω

/-- Two exit states agree on item `i`. -/
def Item.Agree (t₁ t₂ : WaveState cfg) : Item → Prop
  | .key x m => x.read t₁ &&& m = x.read t₂ &&& m
  | .lanes r m a => (a = true → t₁.exec = t₂.exec) ∧ ∀ l < waveLanes,
      (a = false ∨ t₁.exec.getLsbD l = true) →
        t₁.readCell (.vgpr r l) &&& m = t₂.readCell (.vgpr r l) &&& m

theorem Item.holds_of_agree {i : Item} {t₁ t₂ : WaveState cfg} (h : i.Agree t₁ t₂)
    {ω : Key → BitVec 32} (h₁ : i.Holds t₁ ω) : i.Holds t₂ ω := by
  cases i with
  | key x m =>
    unfold Item.Agree at h
    unfold Item.Holds at h₁ ⊢
    exact Eq.trans h₁ h
  | lanes r m a =>
    unfold Item.Agree at h
    unfold Item.Holds at h₁ ⊢
    intro l hl ha
    have ha₁ : a = false ∨ t₁.exec.getLsbD l = true := by
      cases a with
      | false => exact .inl rfl
      | true =>
        rcases ha with ha | ha
        · cases ha
        · exact .inr (by rw [h.1 rfl]; exact ha)
    exact Eq.trans (h₁ l hl ha₁) (h.2 l hl ha₁)

theorem Item.agree_symm {i : Item} {t₁ t₂ : WaveState cfg} (h : i.Agree t₁ t₂) :
    i.Agree t₂ t₁ := by
  cases i with
  | key x m =>
    unfold Item.Agree at h ⊢
    exact Eq.symm h
  | lanes r m a =>
    unfold Item.Agree at h ⊢
    refine ⟨fun ha => Eq.symm (h.1 ha), fun l hl ha => ?_⟩
    have ha₁ : a = false ∨ t₁.exec.getLsbD l = true := by
      cases a with
      | false => exact .inl rfl
      | true =>
        rcases ha with ha | ha
        · cases ha
        · exact .inr (by rw [h.1 rfl]; exact ha)
    exact Eq.symm (h.2 l hl ha₁)

/-- Exit states that agree on every live-out item have the same permitted observations. -/
theorem Contract.obs_iff {k : Contract} {t₁ t₂ : WaveState cfg}
    (h : ∀ i ∈ k.liveOut, i.Agree t₁ t₂) (ω : Key → BitVec 32) : k.Obs t₁ ω ↔ k.Obs t₂ ω :=
  ⟨fun H i hi => Item.holds_of_agree (h i hi) (H i hi),
    fun H i hi => Item.holds_of_agree (Item.agree_symm (h i hi)) (H i hi)⟩

/-! ## The input relation -/

/-- `s` with key `x` set to `v` (SCC: bit 0 of `v`). -/
def Key.write (s : WaveState cfg) (v : BitVec 32) : Key → WaveState cfg
  | .cell x => s.writeCell x v
  | .scc => s.writeCell .status ((s.status &&& ~~~1#32) ||| (v &&& 1#32))

/-- `s` with the contract's canary keys and every lane of its canary VGPRs set from `f`. -/
def Contract.fill (k : Contract) (s : WaveState cfg) (f : Key → BitVec 32) : WaveState cfg :=
  let s := k.canary.foldl (fun s x => x.write s (f x)) s
  k.vgprCanary.foldl (fun s r => (List.range waveLanes).foldl
    (fun s l => s.writeCell (.vgpr r l) (f (.cell (.vgpr r l)))) s) s

/-- The contract's entry relation on one side: runs of `r` from `s` and from `s` with other
canary values permit the same observations. The contract's `R_in` is equality on
`entry_equal` only, every canary starting with an independent value on each side; `Equiv` runs
both sides from one state, so this is the rest of `R_in` (`relational`). -/
def InputsOnly {κ : Type} (M : Machine κ (WaveState cfg) (BitVec 64)) (k : Contract)
    (r : Region κ (WaveState cfg) (BitVec 64)) : Prop :=
  ∀ s f, k.Pre s → k.Pre (k.fill s f) → ∀ t t', r.Reach M s (.exit t) →
    r.Reach M (k.fill s f) (.exit t') → ∀ ω, k.Obs t ω ↔ k.Obs t' ω

/-- The contract's relational claim from the exported goal and the old side's `InputsOnly`:
the old side from `s` and the new side from `s` with other canary values reach exits with the
same permitted observations. -/
theorem relational {κ : Type} {M : Machine κ (WaveState cfg) (BitVec 64)} {k : Contract}
    {r₁ r₂ : Region κ (WaveState cfg) (BitVec 64)} (h : Equiv M k.Pre k.Obs r₁ r₂)
    (hi : InputsOnly M k r₁) {s : WaveState cfg} {f : Key → BitVec 32} (hs : k.Pre s)
    (hs' : k.Pre (k.fill s f)) :
    ∃ t₁ t₂, r₁.Reach M s (.exit t₁) ∧ r₂.Reach M (k.fill s f) (.exit t₂) ∧
      ∀ ω, k.Obs t₁ ω ↔ k.Obs t₂ ω := by
  obtain ⟨t₁, -, h₁, -, -⟩ := h.2 s hs
  obtain ⟨t₁', t₂, h₁', h₂, ho⟩ := h.2 _ hs'
  exact ⟨t₁, t₂, h₁, h₂, fun ω => (hi s f hs hs' t₁ t₁' h₁ h₁' ω).trans (ho ω)⟩

/-! ## The frame clause -/

/-- One entry of the contract's `frame_preserved`. -/
inductive FrameItem where
  /-- `status_except_scc`. -/
  | statusExceptScc
  /-- `mode`. -/
  | mode
  /-- `trapsts`, except the sticky arithmetic exception bits EXCP[6:0], which the contract
  excludes. -/
  | trapstsExceptExcp
  /-- `ttmp[0:15]`. -/
  | ttmp
  /-- `scratch_base`: the whole scratch state. -/
  | scratch
  /-- `sN`. -/
  | sgpr (i : Nat)
  /-- `wait_counters`. -/
  | wait
  /-- `in_trap_handler`. -/
  | inTrapHandler
  /-- `wave_state`: the run state. -/
  | run
  /-- `sleep_cycles`. -/
  | sleepCycles
  deriving Repr

/-- The exit state `t` keeps the frame item of the start state `s`. -/
def FrameItem.Keeps (s t : WaveState cfg) : FrameItem → Prop
  | .statusExceptScc => ∀ i, i ≠ 0 → t.status.getLsbD i = s.status.getLsbD i
  | .mode => t.mode = s.mode
  | .trapstsExceptExcp => ∀ i, 7 ≤ i → t.trapsts.getLsbD i = s.trapsts.getLsbD i
  | .ttmp => t.ttmp = s.ttmp
  | .scratch => t.scratch = s.scratch
  | .sgpr i => t.readCell (.sgpr i) = s.readCell (.sgpr i)
  | .wait => t.wait = s.wait
  | .inTrapHandler => t.trap.inTrapHandler = s.trap.inTrapHandler
  | .run => t.run = s.run
  | .sleepCycles => t.sleep.cycles = s.sleep.cycles

/-- Every exit of `r` from a `pre` state keeps the frame items. -/
def Preserves {κ : Type} (M : Machine κ (WaveState cfg) (BitVec 64)) (pre : WaveState cfg → Prop)
    (fs : List FrameItem) (r : Region κ (WaveState cfg) (BitVec 64)) : Prop :=
  ∀ s, pre s → ∀ t, r.Reach M s (.exit t) → ∀ f ∈ fs, f.Keeps s t

/-! ## Write footprints -/

/-- The cells a region may write (`true`). -/
abbrev Footprint := Cell → Bool

/-- Neither side writes `x`. -/
def free (W₁ W₂ : Footprint) (x : Cell) : Bool := !W₁ x && !W₂ x

/-- Item `i` is outside both footprints, or a VGPR of `rs` (whose lanes are compared by other
means), with EXEC outside both footprints when only active lanes count. -/
def Item.FrameOk (W₁ W₂ : Footprint) (rs : List Nat) : Item → Bool
  | .key (.cell x) _ => free W₁ W₂ x
  | .key .scc _ => free W₁ W₂ .status
  | .lanes r _ a =>
    (rs.contains r || (List.range waveLanes).all fun l => free W₁ W₂ (.vgpr r l)) &&
      (!a || (free W₁ W₂ .execLo && free W₁ W₂ .execHi))

theorem exec_eq_of_cells {s t : WaveState cfg} (hlo : s.readCell .execLo = t.readCell .execLo)
    (hhi : s.readCell .execHi = t.readCell .execHi) : s.exec = t.exec := by
  rw [← pack_hi_lo s.exec, ← pack_hi_lo t.exec]
  exact congr (congrArg pack hhi) hlo

theorem free_left {W₁ W₂ : Footprint} {x : Cell} (h : free W₁ W₂ x = true) : W₁ x = false := by
  unfold free at h
  cases h₁ : W₁ x <;> simp_all

theorem free_right {W₁ W₂ : Footprint} {x : Cell} (h : free W₁ W₂ x = true) : W₂ x = false := by
  unfold free at h
  cases h₂ : W₂ x <;> simp_all

/-- An item outside both footprints (or a VGPR of `rs`, whose lanes agree) agrees at the exits
of two runs from one state `s`. -/
theorem Item.agree_of_frame {W₁ W₂ : Footprint} {rs : List Nat} {s t₁ t₂ : WaveState cfg}
    {i : Item} (h₁ : ∀ x, W₁ x = false → t₁.readCell x = s.readCell x)
    (h₂ : ∀ x, W₂ x = false → t₂.readCell x = s.readCell x)
    (hr : ∀ r ∈ rs, ∀ l < waveLanes, t₁.readCell (.vgpr r l) = t₂.readCell (.vgpr r l))
    (hi : i.FrameOk W₁ W₂ rs = true) : i.Agree t₁ t₂ := by
  have hcell : ∀ x, free W₁ W₂ x = true → t₁.readCell x = t₂.readCell x := fun x hx =>
    (h₁ x (free_left hx)).trans (h₂ x (free_right hx)).symm
  cases i with
  | key x m =>
    cases x with
    | cell x =>
      have he : t₁.readCell x = t₂.readCell x := hcell x hi
      show t₁.readCell x &&& m = t₂.readCell x &&& m
      rw [he]
    | scc =>
      have he : t₁.readCell .status = t₂.readCell .status := hcell .status hi
      show (if t₁.readScc then (1 : BitVec 32) else 0) &&& m =
        (if t₂.readScc then (1 : BitVec 32) else 0) &&& m
      have hs : t₁.readScc = t₂.readScc := congrArg (·.getLsbD 0) he
      rw [hs]
  | lanes r m a =>
    unfold Item.FrameOk at hi
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.all_eq_true,
      List.mem_range] at hi
    obtain ⟨hl, he⟩ := hi
    unfold Item.Agree
    refine ⟨fun ha => ?_, fun l hl' _ => ?_⟩
    · subst ha
      have he' : free W₁ W₂ .execLo = true ∧ free W₁ W₂ .execHi = true := by simpa using he
      exact exec_eq_of_cells (hcell _ he'.1) (hcell _ he'.2)
    · rcases hl with hl | hl
      · rw [hr r hl l hl']
      · rw [hcell _ (hl l hl')]

/-! ## Runs and their footprint -/

theorem readCell_withPc {c : WaveConfig} (s : WaveState c) (p : BitVec 64) {x : Cell}
    (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) : ({ s with pc := p } : WaveState c).readCell x = s.readCell x :=
  WaveState.readCell_setPc s h1 h2 p

/-- The frame of a region run on a wave machine: when the region's steps modify only the cells
of `W` (the PC cells included) under the invariant `J`, an exit state agrees with the start
state outside `W`. -/
theorem region_frame {issue : Array (BitVec 32) → WaveState cfg → Logic.Step (WaveState cfg)}
    {r : Region (Array (BitVec 32)) (WaveState cfg) (BitVec 64)} {J : WaveState cfg → Prop}
    {W : Footprint}
    (hm : Modifies (r.sys (Wave.machine cfg issue)) (r.exitTest (Wave.machine cfg issue)) J
      (fun s x => s.readCell x) (fun x => W x = true))
    (hpc : W .pcLo = true ∧ W .pcHi = true) {s t : WaveState cfg}
    (hJ : J (r.init (Wave.machine cfg issue) s)) (h : r.Reach (Wave.machine cfg issue) s (.exit t)) :
    ∀ x, W x = false → t.readCell x = s.readCell x := by
  intro x hx
  obtain ⟨n, hn⟩ := h
  have ha := (run_agree hm hJ hn).2 x (show ¬ (W x = true) by rw [hx]; exact Bool.false_ne_true)
  refine ha.symm.trans (readCell_withPc s r.entry ?_ ?_)
  · rintro rfl; rw [hpc.1] at hx; cases hx
  · rintro rfl; rw [hpc.2] at hx; cases hx

/-- **Goal from an equivalence on VGPR lanes.** An equivalence of the two regions on a wave
machine whose observation is the values of the cells `cs` (as the V5 theorems state it), a
precondition the contract's implies, and a write footprint for each side give the exported goal,
when every live-out item is outside both footprints or a VGPR of `rs` whose lanes `cs` lists. -/
theorem equiv_of_lanes {issue : Array (BitVec 32) → WaveState cfg → Logic.Step (WaveState cfg)}
    {k : Contract} {pre : WaveState cfg → Prop} {cs : List Cell} {b₁ b₂ : BitVec 64}
    {c₁ c₂ : Array (BitVec 32)} {W₁ W₂ : Footprint} {rs : List Nat}
    {J₁ J₂ : WaveState cfg → Prop}
    (h : Equiv (Wave.machine cfg issue) pre (fun t (ω : Cell → BitVec 32) => ∀ x ∈ cs, t.readCell x = ω x)
      (Wave.Region.ofRange b₁ c₁ pre) (Wave.Region.ofRange b₂ c₂ pre))
    (hsat : ∃ s, k.Pre s) (hpre : ∀ s, k.Pre s → pre s)
    (hcs : ∀ r ∈ rs, ∀ l < waveLanes, Cell.vgpr r l ∈ cs)
    (hm₁ : Modifies ((Wave.Region.ofRange b₁ c₁ pre).sys (Wave.machine cfg issue))
      ((Wave.Region.ofRange b₁ c₁ pre).exitTest (Wave.machine cfg issue)) J₁
      (fun s x => s.readCell x) (fun x => W₁ x = true))
    (hm₂ : Modifies ((Wave.Region.ofRange b₂ c₂ pre).sys (Wave.machine cfg issue))
      ((Wave.Region.ofRange b₂ c₂ pre).exitTest (Wave.machine cfg issue)) J₂
      (fun s x => s.readCell x) (fun x => W₂ x = true))
    (hJ₁ : ∀ s, k.Pre s → J₁ ((Wave.Region.ofRange b₁ c₁ pre).init (Wave.machine cfg issue) s))
    (hJ₂ : ∀ s, k.Pre s → J₂ ((Wave.Region.ofRange b₂ c₂ pre).init (Wave.machine cfg issue) s))
    (hpc₁ : W₁ .pcLo = true ∧ W₁ .pcHi = true) (hpc₂ : W₂ .pcLo = true ∧ W₂ .pcHi = true)
    (hok : k.liveOut.all (Item.FrameOk W₁ W₂ rs) = true) :
    Equiv (Wave.machine cfg issue) k.Pre k.Obs (Wave.Region.ofRange b₁ c₁ k.Pre)
      (Wave.Region.ofRange b₂ c₂ k.Pre) := by
  refine ⟨hsat, fun s hs => ?_⟩
  obtain ⟨t₁, t₂, h₁, h₂, ho⟩ := h.2 s (hpre s hs)
  refine ⟨t₁, t₂, h₁, h₂, Contract.obs_iff fun i hi => ?_⟩
  have he : ∀ x ∈ cs, t₁.readCell x = t₂.readCell x := fun x hx =>
    ((ho fun y => t₁.readCell y).1 (fun _ _ => rfl) x hx).symm
  rw [List.all_eq_true] at hok
  exact Item.agree_of_frame (s := s) (region_frame hm₁ hpc₁ (hJ₁ s hs) h₁)
    (region_frame hm₂ hpc₂ (hJ₂ s hs) h₂) (fun r hr l hl => he _ (hcs r hr l hl)) (hok i hi)

end RjIsa.Logic.Export
