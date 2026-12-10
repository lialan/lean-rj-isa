-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export
import RjIsa.Logic.Cdna5.Wave

/-!
# rj_isa_diff region pairs as Lean goals on gfx1250

The gfx1250 (wave32) counterpart of `RjIsa.Logic.Export`, the vocabulary of the modules
`tools/isadiff/export_lean.py --arch cdna5` writes under `RjIsa/Logic/Export/Cdna5/Gen/`
(`docs/logic.md`, "rj_isa_diff export on gfx1250"). The contract's data are the gfx950 export's
(`Export.Key`, `Export.Constraint`, `Export.Item`, `Export.Contract`, `Export.FrameItem`); their
meaning on a gfx1250 wave is stated here:

* `Pre k`: the contract's precondition, as `Export.Contract.Pre` (MODE, the wave issuing, every
  wait counter 0, EXEC not zero when the contract says so, the constraints and the input masks)
  plus what rj_isa_diff's fresh gfx1250 wave fixes and the cdna5 state carries: no pending memory
  trap (`pending_effects` `NONE`) and every lane in the VGPR write mask (the dispatch value). EXEC
  is the wave32 mask (`WaveState.execMask`).
* `Obs k`: the permitted observations of an exit state; a VGPR item covers lanes 0-31.
* `InputsOnly`, `Preserves`: as `Export.InputsOnly`, `Export.Preserves`.
* `KeepsInactive`: the contract's `vgpr_keep_inactive` (rj_isa_diff's lane-undef contracts):
  on the lanes outside the entry EXEC, the new side's exit agrees with the old side's on the
  listed VGPRs (a relational claim on the entry state, which an `Equiv` observation cannot
  state).

A generated module states `goal := Equiv machine (Pre contract) (Obs contract) rOld rNew` over
the cdna5 issue machine (`Logic.Cdna5.machine`, the `forms5` table), `inputs`, `frame`, `keep`
and `full := goal ∧ inputs ∧ frame ∧ keep`. `equiv_of_lanes` gives `goal` from an equivalence on
VGPR lanes and each side's write footprint.
-/

namespace RjIsa.Logic.Export.Cdna5

open RjIsa RjIsa.Logic
open RjIsa.Logic.Export (Key Constraint Item Contract FrameItem Footprint free free_left
  free_right readCell_withPc)

/-- The configuration of every gfx1250 exported goal: gfx1250, wave32. -/
abbrev cfg : WaveConfig := WaveConfig.gfx1250Full

/-- The lanes of a wave32 VGPR. -/
abbrev waveLanes : Nat := 32

/-- The machine of the goals: the cdna5 issue step over `Exec.Table.forms5`. -/
abbrev machine : Machine (Array (BitVec 32)) (WaveState cfg) (BitVec 64) :=
  Logic.Cdna5.machine cfg

/-! ## Keys, constraints and the precondition -/

/-- The value of a key: the cell, or SCC as 0 or 1. -/
def read (s : WaveState cfg) : Key → BitVec 32
  | .cell x => s.readCell x
  | .scc => if s.readScc then 1 else 0

/-- A constraint holds on the entry state. -/
def holds (s : WaveState cfg) : Constraint → Prop
  | .bits x zero one => read s x &&& zero = 0 ∧ read s x &&& one = one
  | .range x lo hi => lo ≤ read s x ∧ read s x ≤ hi
  | .eq x y => read s x = read s y

/-- The precondition of a gfx1250 exported goal. -/
structure Pre (k : Contract) (s : WaveState cfg) : Prop where
  mode : s.mode = k.mode
  issuable : RjIsa.Step.issuable s = true
  idle : s.wait = {}
  /-- `pending_effects` `NONE`: no memory trap pending either. -/
  noMemTrap : s.trap.pendingMemoryTrap = .none
  /-- rj_isa_diff's wave: every lane in the VGPR write mask. -/
  writeMask : s.vgprWriteMaskView = cfg.laneMask
  exec : k.execNonzero = true → s.execMask ≠ 0
  cons : ∀ c ∈ k.constraints, holds s c
  masks : ∀ p ∈ k.inputMasks, ∀ l < waveLanes, s.readCell (.vgpr p.1 l) &&& ~~~p.2 = 0

/-- A dispatched wave with the contract's MODE satisfies a precondition without constraints or
input masks. -/
theorem pre_sat (k : Contract) (hc : k.constraints = []) (hm : k.inputMasks = []) :
    ∃ s, Pre k s := by
  have hi : Step.issuable (WaveState.dispatchRaw cfg default 0) = true := rfl
  have he : (WaveState.dispatchRaw cfg default 0).execMask ≠ 0 := by decide
  have hw : (WaveState.dispatchRaw cfg default 0).vgprWriteMaskView = cfg.laneMask := by
    simp [WaveState.vgprWriteMaskView, WaveState.dispatchRaw]
  refine ⟨{ WaveState.dispatchRaw cfg default 0 with mode := k.mode },
    ⟨rfl, ?_, rfl, rfl, hw, fun _ => he, by simp [hc], by simp [hm]⟩⟩
  exact (WavePilot.issuable_congr (s := WaveState.dispatchRaw cfg default 0) rfl rfl rfl rfl rfl
    rfl rfl rfl).trans hi

/-! ## Observations -/

/-- The valuation `ω` is permitted by item `i` at the exit state `t`. -/
def itemHolds (t : WaveState cfg) (ω : Key → BitVec 32) : Item → Prop
  | .key x m => ω x = read t x &&& m
  | .lanes r m a => ∀ l < waveLanes, (a = false ∨ t.exec.getLsbD l = true) →
      ω (.cell (.vgpr r l)) = t.readCell (.vgpr r l) &&& m

/-- The permitted observations of an exit state. -/
def Obs (k : Contract) (t : WaveState cfg) (ω : Key → BitVec 32) : Prop :=
  ∀ i ∈ k.liveOut, itemHolds t ω i

/-- Two exit states agree on item `i`. -/
def agree (t₁ t₂ : WaveState cfg) : Item → Prop
  | .key x m => read t₁ x &&& m = read t₂ x &&& m
  | .lanes r m a => (a = true → t₁.exec = t₂.exec) ∧ ∀ l < waveLanes,
      (a = false ∨ t₁.exec.getLsbD l = true) →
        t₁.readCell (.vgpr r l) &&& m = t₂.readCell (.vgpr r l) &&& m

theorem holds_of_agree {i : Item} {t₁ t₂ : WaveState cfg} (h : agree t₁ t₂ i)
    {ω : Key → BitVec 32} (h₁ : itemHolds t₁ ω i) : itemHolds t₂ ω i := by
  cases i with
  | key x m =>
    unfold agree at h
    unfold itemHolds at h₁ ⊢
    exact Eq.trans h₁ h
  | lanes r m a =>
    unfold agree at h
    unfold itemHolds at h₁ ⊢
    intro l hl ha
    have ha₁ : a = false ∨ t₁.exec.getLsbD l = true := by
      cases a with
      | false => exact .inl rfl
      | true =>
        rcases ha with ha | ha
        · cases ha
        · exact .inr (by rw [h.1 rfl]; exact ha)
    exact Eq.trans (h₁ l hl ha₁) (h.2 l hl ha₁)

theorem agree_symm {i : Item} {t₁ t₂ : WaveState cfg} (h : agree t₁ t₂ i) : agree t₂ t₁ i := by
  cases i with
  | key x m =>
    unfold agree at h ⊢
    exact Eq.symm h
  | lanes r m a =>
    unfold agree at h ⊢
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
theorem obs_iff {k : Contract} {t₁ t₂ : WaveState cfg} (h : ∀ i ∈ k.liveOut, agree t₁ t₂ i)
    (ω : Key → BitVec 32) : Obs k t₁ ω ↔ Obs k t₂ ω :=
  ⟨fun H i hi => holds_of_agree (h i hi) (H i hi),
    fun H i hi => holds_of_agree (agree_symm (h i hi)) (H i hi)⟩

/-! ## The input relation -/

/-- `s` with key `x` set to `v` (SCC: bit 0 of `v`). -/
def write (s : WaveState cfg) (v : BitVec 32) : Key → WaveState cfg
  | .cell x => s.writeCell x v
  | .scc => s.writeCell .status ((s.status &&& ~~~1#32) ||| (v &&& 1#32))

/-- `s` with the contract's canary keys and every lane of its canary VGPRs set from `f`. -/
def fill (k : Contract) (s : WaveState cfg) (f : Key → BitVec 32) : WaveState cfg :=
  let s := k.canary.foldl (fun s x => write s (f x) x) s
  k.vgprCanary.foldl (fun s r => (List.range waveLanes).foldl
    (fun s l => s.writeCell (.vgpr r l) (f (.cell (.vgpr r l)))) s) s

/-- The contract's entry relation on one side (`Export.InputsOnly` on gfx1250). -/
def InputsOnly {κ : Type} (M : Machine κ (WaveState cfg) (BitVec 64)) (k : Contract)
    (r : Region κ (WaveState cfg) (BitVec 64)) : Prop :=
  ∀ s f, Pre k s → Pre k (fill k s f) → ∀ t t', r.Reach M s (.exit t) →
    r.Reach M (fill k s f) (.exit t') → ∀ ω, Obs k t ω ↔ Obs k t' ω

/-- The contract's relational claim from the exported goal and the old side's `InputsOnly`. -/
theorem relational {κ : Type} {M : Machine κ (WaveState cfg) (BitVec 64)} {k : Contract}
    {r₁ r₂ : Region κ (WaveState cfg) (BitVec 64)} (h : Equiv M (Pre k) (Obs k) r₁ r₂)
    (hi : InputsOnly M k r₁) {s : WaveState cfg} {f : Key → BitVec 32} (hs : Pre k s)
    (hs' : Pre k (fill k s f)) :
    ∃ t₁ t₂, r₁.Reach M s (.exit t₁) ∧ r₂.Reach M (fill k s f) (.exit t₂) ∧
      ∀ ω, Obs k t₁ ω ↔ Obs k t₂ ω := by
  obtain ⟨t₁, -, h₁, -, -⟩ := h.2 s hs
  obtain ⟨t₁', t₂, h₁', h₂, ho⟩ := h.2 _ hs'
  exact ⟨t₁, t₂, h₁, h₂, fun ω => (hi s f hs hs' t₁ t₁' h₁ h₁' ω).trans (ho ω)⟩

/-! ## The frame and keep-inactive clauses -/

/-- The exit state `t` keeps the frame item of the start state `s`. -/
def keeps (s t : WaveState cfg) : FrameItem → Prop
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
  ∀ s, pre s → ∀ t, r.Reach M s (.exit t) → ∀ f ∈ fs, keeps s t f

/-- `vgpr_keep_inactive`: from every `pre` state, on the lanes outside its EXEC, the exits of the
two regions agree on the VGPRs `rs`. -/
def KeepsInactive {κ : Type} (M : Machine κ (WaveState cfg) (BitVec 64))
    (pre : WaveState cfg → Prop) (rs : List Nat) (r₁ r₂ : Region κ (WaveState cfg) (BitVec 64)) :
    Prop :=
  ∀ s, pre s → ∀ t₁ t₂, r₁.Reach M s (.exit t₁) → r₂.Reach M s (.exit t₂) →
    ∀ r ∈ rs, ∀ l < waveLanes, s.exec.getLsbD l = false →
      t₂.readCell (.vgpr r l) = t₁.readCell (.vgpr r l)

/-! ## Write footprints -/

/-- Item `i` is outside both footprints, or a VGPR of `rs` (whose lanes are compared by other
means), with EXEC outside both footprints when only active lanes count. -/
def frameOk (W₁ W₂ : Footprint) (rs : List Nat) : Item → Bool
  | .key (.cell x) _ => free W₁ W₂ x
  | .key .scc _ => free W₁ W₂ .status
  | .lanes r _ a =>
    (rs.contains r || (List.range waveLanes).all fun l => free W₁ W₂ (.vgpr r l)) &&
      (!a || (free W₁ W₂ .execLo && free W₁ W₂ .execHi))

theorem exec_eq_of_cells {s t : WaveState cfg} (hlo : s.readCell .execLo = t.readCell .execLo)
    (hhi : s.readCell .execHi = t.readCell .execHi) : s.exec = t.exec := by
  rw [← pack_hi_lo s.exec, ← pack_hi_lo t.exec]
  exact congr (congrArg pack hhi) hlo

/-- An item outside both footprints (or a VGPR of `rs`, whose lanes agree) agrees at the exits
of two runs from one state `s`. -/
theorem agree_of_frame {W₁ W₂ : Footprint} {rs : List Nat} {s t₁ t₂ : WaveState cfg}
    {i : Item} (h₁ : ∀ x, W₁ x = false → t₁.readCell x = s.readCell x)
    (h₂ : ∀ x, W₂ x = false → t₂.readCell x = s.readCell x)
    (hr : ∀ r ∈ rs, ∀ l < waveLanes, t₁.readCell (.vgpr r l) = t₂.readCell (.vgpr r l))
    (hi : frameOk W₁ W₂ rs i = true) : agree t₁ t₂ i := by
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
    unfold frameOk at hi
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.all_eq_true,
      List.mem_range] at hi
    obtain ⟨hl, he⟩ := hi
    unfold agree
    refine ⟨fun ha => ?_, fun l hl' _ => ?_⟩
    · subst ha
      have he' : free W₁ W₂ .execLo = true ∧ free W₁ W₂ .execHi = true := by simpa using he
      exact exec_eq_of_cells (hcell _ he'.1) (hcell _ he'.2)
    · rcases hl with hl | hl
      · rw [hr r hl l hl']
      · rw [hcell _ (hl l hl')]

/-! ## Runs and their footprint -/

/-- The frame of a region run on a wave machine (`Export.region_frame` on gfx1250). -/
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

/-- **Goal from an equivalence on VGPR lanes** (`Export.equiv_of_lanes` on gfx1250). -/
theorem equiv_of_lanes {issue : Array (BitVec 32) → WaveState cfg → Logic.Step (WaveState cfg)}
    {k : Contract} {pre : WaveState cfg → Prop} {cs : List Cell} {b₁ b₂ : BitVec 64}
    {c₁ c₂ : Array (BitVec 32)} {W₁ W₂ : Footprint} {rs : List Nat}
    {J₁ J₂ : WaveState cfg → Prop}
    (h : Equiv (Wave.machine cfg issue) pre
      (fun t (ω : Cell → BitVec 32) => ∀ x ∈ cs, t.readCell x = ω x)
      (Wave.Region.ofRange b₁ c₁ pre) (Wave.Region.ofRange b₂ c₂ pre))
    (hsat : ∃ s, Pre k s) (hpre : ∀ s, Pre k s → pre s)
    (hcs : ∀ r ∈ rs, ∀ l < waveLanes, Cell.vgpr r l ∈ cs)
    (hm₁ : Modifies ((Wave.Region.ofRange b₁ c₁ pre).sys (Wave.machine cfg issue))
      ((Wave.Region.ofRange b₁ c₁ pre).exitTest (Wave.machine cfg issue)) J₁
      (fun s x => s.readCell x) (fun x => W₁ x = true))
    (hm₂ : Modifies ((Wave.Region.ofRange b₂ c₂ pre).sys (Wave.machine cfg issue))
      ((Wave.Region.ofRange b₂ c₂ pre).exitTest (Wave.machine cfg issue)) J₂
      (fun s x => s.readCell x) (fun x => W₂ x = true))
    (hJ₁ : ∀ s, Pre k s → J₁ ((Wave.Region.ofRange b₁ c₁ pre).init (Wave.machine cfg issue) s))
    (hJ₂ : ∀ s, Pre k s → J₂ ((Wave.Region.ofRange b₂ c₂ pre).init (Wave.machine cfg issue) s))
    (hpc₁ : W₁ .pcLo = true ∧ W₁ .pcHi = true) (hpc₂ : W₂ .pcLo = true ∧ W₂ .pcHi = true)
    (hok : k.liveOut.all (frameOk W₁ W₂ rs) = true) :
    Equiv (Wave.machine cfg issue) (Pre k) (Obs k) (Wave.Region.ofRange b₁ c₁ (Pre k))
      (Wave.Region.ofRange b₂ c₂ (Pre k)) := by
  refine ⟨hsat, fun s hs => ?_⟩
  obtain ⟨t₁, t₂, h₁, h₂, ho⟩ := h.2 s (hpre s hs)
  refine ⟨t₁, t₂, h₁, h₂, obs_iff fun i hi => ?_⟩
  have he : ∀ x ∈ cs, t₁.readCell x = t₂.readCell x := fun x hx =>
    ((ho fun y => t₁.readCell y).1 (fun _ _ => rfl) x hx).symm
  rw [List.all_eq_true] at hok
  exact agree_of_frame (s := s) (region_frame hm₁ hpc₁ (hJ₁ s hs) h₁)
    (region_frame hm₂ hpc₂ (hJ₂ s hs) h₂) (fun r hr l hl => he _ (hcs r hr l hl)) (hok i hi)

end RjIsa.Logic.Export.Cdna5
