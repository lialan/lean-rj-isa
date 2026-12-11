-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Auto.Adapt
import RjIsa.Logic.Export.Cdna5.Inflight

/-!
# Exported gfx1250 goals with memory in flight from generated straight-line programs

`goal_of_auto`, `goal_of_auto'` and `keep_of_auto` for the goals over `PreInflight`
(`RjIsa.Logic.Export.Cdna5.Inflight`): `goal_of_autoI`, `goal_of_autoI'`, `keep_of_autoI`. They
take the same arguments, except that the goals take the satisfiability of `PreInflight`
(`preInflight_sat_of`: the contract's constraints checked on `satState` by evaluation) in place
of "no constraints, no input masks". They hold because the generated V5 theorem (`equivAt`) is
stated from every `Ready` state, and `Ready` does not read the wait counters: `PreInflight`
implies `Ready` exactly as `Pre` does (`ready_of_preInflight`; `idle` is not used).
`equiv_of_cellsP` is `equiv_of_cells` for any precondition implying the V5 theorem's.
-/

namespace RjIsa.Logic.Export.Cdna5.Auto

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Export (Contract Footprint free free_left free_right)
open RjIsa.Logic.Export.Cdna5 (frameOk keepOk region_frame PreInflight)

/-- `PreInflight` implies `Ready` when the contract's MODE selects VGPR-MSB bank 0
(`ready_of_pre`, which does not use `idle`). -/
theorem ready_of_preInflight {k : Contract}
    (hb : ∀ s : WaveState cfg, s.mode = k.mode → s.vgprMsbMode = 0) {s : WaveState cfg}
    (h : PreInflight k s) : Ready s := by
  refine ⟨h.issuable, hb s h.mode, fun l hl => ?_, h.noMemTrap⟩
  have hl' : ((RjIsa.Operand.execRawP).run (readLoc s) &&& cfg.laneMask).getLsbD l = true := hl
  rw [h.writeMask]
  rw [BitVec.getLsbD_and, Bool.and_eq_true] at hl'
  exact hl'.2

/-- `equiv_of_cells` for any precondition `Q` that implies the V5 theorem's. -/
theorem equiv_of_cellsP {issue : Array (BitVec 32) → WaveState cfg → Logic.Step (WaveState cfg)}
    {k : Contract} {Q pre : WaveState cfg → Prop} {cs : List Cell} {b₁ b₂ : BitVec 64}
    {c₁ c₂ : Array (BitVec 32)} {W₁ W₂ : Footprint} {rs : List Nat} {xs : List Cell}
    {J₁ J₂ : WaveState cfg → Prop}
    (h : Equiv (Wave.machine cfg issue) pre
      (fun t (ω : Cell → BitVec 32) => ∀ x ∈ cs, t.readCell x = ω x)
      (Wave.Region.ofRange b₁ c₁ pre) (Wave.Region.ofRange b₂ c₂ pre))
    (hsat : ∃ s, Q s) (hpre : ∀ s, Q s → pre s)
    (hcs : ∀ r ∈ rs, ∀ l < waveLanes, Cell.vgpr r l ∈ cs) (hxs : ∀ x ∈ xs, x ∈ cs)
    (hm₁ : Modifies ((Wave.Region.ofRange b₁ c₁ pre).sys (Wave.machine cfg issue))
      ((Wave.Region.ofRange b₁ c₁ pre).exitTest (Wave.machine cfg issue)) J₁
      (fun s x => s.readCell x) (fun x => W₁ x = true))
    (hm₂ : Modifies ((Wave.Region.ofRange b₂ c₂ pre).sys (Wave.machine cfg issue))
      ((Wave.Region.ofRange b₂ c₂ pre).exitTest (Wave.machine cfg issue)) J₂
      (fun s x => s.readCell x) (fun x => W₂ x = true))
    (hJ₁ : ∀ s, Q s → J₁ ((Wave.Region.ofRange b₁ c₁ pre).init (Wave.machine cfg issue) s))
    (hJ₂ : ∀ s, Q s → J₂ ((Wave.Region.ofRange b₂ c₂ pre).init (Wave.machine cfg issue) s))
    (hpc₁ : W₁ .pcLo = true ∧ W₁ .pcHi = true) (hpc₂ : W₂ .pcLo = true ∧ W₂ .pcHi = true)
    (hok : k.liveOut.all (frameOkC W₁ W₂ rs xs) = true) :
    Equiv (Wave.machine cfg issue) Q (Obs k) (Wave.Region.ofRange b₁ c₁ Q)
      (Wave.Region.ofRange b₂ c₂ Q) := by
  refine ⟨hsat, fun s hs => ?_⟩
  obtain ⟨t₁, t₂, h₁, h₂, ho⟩ := h.2 s (hpre s hs)
  refine ⟨t₁, t₂, h₁, h₂, obs_iff fun i hi => ?_⟩
  have he : ∀ x ∈ cs, t₁.readCell x = t₂.readCell x := fun x hx =>
    ((ho fun y => t₁.readCell y).1 (fun _ _ => rfl) x hx).symm
  rw [List.all_eq_true] at hok
  exact agree_of_frameC (s := s) (region_frame hm₁ hpc₁ (hJ₁ s hs) h₁)
    (region_frame hm₂ hpc₂ (hJ₂ s hs) h₂) (fun r hr l hl => he _ (hcs r hr l hl))
    (fun x hx => he x (hxs x hx)) (hok i hi)

/-- A live-out item admitted by `frameOk` is admitted by `frameOkC` with no cells. -/
theorem frameOkC_nil {W₁ W₂ : Footprint} {rs : List Nat} {i : Item}
    (h : frameOk W₁ W₂ rs i = true) : frameOkC W₁ W₂ rs [] i = true := by
  cases i with
  | key k m => cases k <;> simpa [frameOkC] using h
  | lanes r m a => exact h

/-- **Exported gfx1250 goal with memory in flight**: `goal_of_auto` over `PreInflight`. -/
theorem goal_of_autoI {k : Contract} {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)}
    {cs : List Cell} {rs : List Nat} {W₁ W₂ : Footprint} {Q₁ Q₂ : List (Nat × Nat)}
    (h : Equiv (aluMachine cfg) Ready (obs cs) (region b₁ c₁) (region b₂ c₂))
    (hsat : ∃ s, PreInflight k s)
    (hb : ∀ s : WaveState cfg, s.mode = k.mode → s.vgprMsbMode = 0)
    (hcs : ∀ r ∈ rs, ∀ l < waveLanes, Cell.vgpr r l ∈ cs)
    (hp₁ : ProgA b₁ c₁ W₁ Q₁) (hp₂ : ProgA b₂ c₂ W₂ Q₂)
    (hok : k.liveOut.all (frameOk W₁ W₂ rs) = true) :
    Equiv machine (PreInflight k) (Obs k)
      (Wave.Region.ofRange b₁ c₁ (PreInflight k)) (Wave.Region.ofRange b₂ c₂ (PreInflight k)) :=
  Logic.Cdna5.Equiv.of_alu (equiv_of_cellsP (issue := aluStep cfg Exec.Table.forms5) (xs := []) h
    hsat (fun _ hs => ready_of_preInflight hb hs) hcs (fun _ h => by cases h)
    hp₁.modifies hp₂.modifies (fun _ hs => hp₁.init (ready_of_preInflight hb hs))
    (fun _ hs => hp₂.init (ready_of_preInflight hb hs)) hp₁.pc hp₂.pc
    (by
      rw [List.all_eq_true] at hok ⊢
      exact fun i hi => frameOkC_nil (hok i hi)))

/-- **Exported gfx1250 goal with memory in flight and written live-out cells**: `goal_of_auto'`
over `PreInflight`. -/
theorem goal_of_autoI' {k : Contract} {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)}
    {cs : List Cell} {rs : List Nat} {xs : List Cell} {W₁ W₂ : Footprint}
    {Q₁ Q₂ : List (Nat × Nat)}
    (h : Equiv (aluMachine cfg) Ready (obs cs) (region b₁ c₁) (region b₂ c₂))
    (hsat : ∃ s, PreInflight k s)
    (hb : ∀ s : WaveState cfg, s.mode = k.mode → s.vgprMsbMode = 0)
    (hcs : ∀ r ∈ rs, ∀ l < waveLanes, Cell.vgpr r l ∈ cs) (hxs : ∀ x ∈ xs, x ∈ cs)
    (hp₁ : ProgA b₁ c₁ W₁ Q₁) (hp₂ : ProgA b₂ c₂ W₂ Q₂)
    (hok : k.liveOut.all (frameOkC W₁ W₂ rs xs) = true) :
    Equiv machine (PreInflight k) (Obs k)
      (Wave.Region.ofRange b₁ c₁ (PreInflight k)) (Wave.Region.ofRange b₂ c₂ (PreInflight k)) :=
  Logic.Cdna5.Equiv.of_alu (equiv_of_cellsP (issue := aluStep cfg Exec.Table.forms5) h
    hsat (fun _ hs => ready_of_preInflight hb hs) hcs hxs hp₁.modifies
    hp₂.modifies (fun _ hs => hp₁.init (ready_of_preInflight hb hs))
    (fun _ hs => hp₂.init (ready_of_preInflight hb hs)) hp₁.pc hp₂.pc hok)

/-- **The keep-inactive clause with memory in flight**: `keep_of_auto` over `PreInflight`. -/
theorem keep_of_autoI {k : Contract} {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)}
    {cs : List Cell} {rs ks : List Nat} {W₁ W₂ : Footprint} {Q₁ Q₂ : List (Nat × Nat)}
    (h : Equiv (aluMachine cfg) Ready (obs cs) (region b₁ c₁) (region b₂ c₂))
    (hb : ∀ s : WaveState cfg, s.mode = k.mode → s.vgprMsbMode = 0)
    (hcs : ∀ r ∈ rs, ∀ l < waveLanes, Cell.vgpr r l ∈ cs)
    (hp₁ : ProgA b₁ c₁ W₁ Q₁) (hp₂ : ProgA b₂ c₂ W₂ Q₂) (hok : keepOk W₁ W₂ rs ks = true) :
    KeepsInactive machine (PreInflight k) ks
      (Wave.Region.ofRange b₁ c₁ (PreInflight k)) (Wave.Region.ofRange b₂ c₂ (PreInflight k)) := by
  intro s hs t₁ t₂ h₁ h₂ r hr l hl _
  have hR := ready_of_preInflight hb hs
  obtain ⟨u₁, u₂, g₁, g₂, ho⟩ := h.2 s hR
  have g₁' : (Wave.Region.ofRange b₁ c₁ (PreInflight k)).Reach machine s
      (.exit u₁) := reach_of_alu g₁
  have g₂' : (Wave.Region.ofRange b₂ c₂ (PreInflight k)).Reach machine s
      (.exit u₂) := reach_of_alu g₂
  obtain rfl := Outcome.exit.inj (Reach.det h₁ g₁' (Outcome.done_exit t₁) (Outcome.done_exit u₁))
  obtain rfl := Outcome.exit.inj (Reach.det h₂ g₂' (Outcome.done_exit t₂) (Outcome.done_exit u₂))
  simp only [keepOk, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem,
    List.mem_range] at hok
  rcases hok r hr with hm | hf
  · exact (ho fun y => t₁.readCell y).1 (fun _ _ => rfl) _ (hcs r hm l hl)
  · have hx := hf l hl
    rw [region_frame (issue := aluStep cfg Exec.Table.forms5) hp₂.modifies hp₂.pc
        (hp₂.init hR) g₂ _ (free_right hx),
      region_frame (issue := aluStep cfg Exec.Table.forms5) hp₁.modifies hp₁.pc
        (hp₁.init hR) g₁ _ (free_left hx)]

end RjIsa.Logic.Export.Cdna5.Auto
