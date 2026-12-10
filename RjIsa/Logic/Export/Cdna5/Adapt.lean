-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Basic
import RjIsa.Logic.Examples.Cdna5.Bodies

/-!
# Exported gfx1250 goals from hand-stated V5 theorems

The gfx1250 counterpart of `RjIsa.Logic.Export.Adapt`. A gfx1250 V5 theorem
(`RjIsa.Logic.Examples.Cdna5`) states `Equiv (aluMachine cfg) Ready (obs cs) (region b₁ before)
(region b₂ after)`. The contract's precondition implies `Ready` when its MODE selects VGPR-MSB
bank 0 (`ready_of_pre`). `goal_of_v5` gives the exported goal from the V5 theorem and, for each
side, the write footprint of its instructions (`Prog`: the issue at each instruction start writes
only VGPR lanes inside the footprint, `StepAt`), when every live-out is outside both footprints or
a VGPR whose lanes `cs` lists (`frameOk`, checked by evaluation). `keep_of_v5` gives the
`vgpr_keep_inactive` clause from the same data, when every lane of each listed VGPR is a lane `cs`
compares or outside both footprints (`keepOk`): such a lane agrees at the two exits on every lane,
inactive ones included.
-/

namespace RjIsa.Logic.Export.Cdna5

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Logic.Export (Contract Footprint free free_left free_right)

/-- The contract's precondition implies `Ready` when its MODE selects VGPR-MSB bank 0. -/
theorem ready_of_pre {k : Contract}
    (hb : ∀ s : WaveState cfg, s.mode = k.mode → s.vgprMsbMode = 0) {s : WaveState cfg}
    (h : Pre k s) : Ready s := by
  refine ⟨h.issuable, hb s h.mode, fun l hl => ?_, h.noMemTrap⟩
  have hl' : ((RjIsa.Operand.execRawP).run (readLoc s) &&& cfg.laneMask).getLsbD l = true := hl
  rw [h.writeMask]
  rw [BitVec.getLsbD_and, Bool.and_eq_true] at hl'
  exact hl'.2

/-- The issue at word `k` of the code placed at `b`: from every `Ready` state there, the step is
a `next` issue of size `n` whose writes are VGPR lanes inside the footprint `W`. -/
def StepAt (b : BitVec 64) (code : Array (BitVec 32)) (W : Footprint) (k n : Nat) : Prop :=
  ∀ s : WaveState cfg, Ready s → s.pc = b + BitVec.ofNat 64 (4 * k) →
    ∃ ws, VgprW ws ∧ (∀ x, W x = false → Loc.cell x ∉ writeSet ws) ∧
      (aluMachine cfg).step b code s = .next (issuePost s ws n)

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

/-- VGPR `r`'s lane writes stay inside a footprint holding every lane of `r`. -/
theorem nw_vWrites {W : Footprint} (r : Nat) (m : BitVec 64) (f : Nat → BitVec 32)
    (ls : List Nat) (hW : ∀ l, W (.vgpr r l) = true) :
    ∀ x, W x = false → Loc.cell x ∉ writeSet (vWrites r m f ls) := by
  intro x hx hm
  obtain ⟨l, -, -, he⟩ := mem_writeSet_vWrites hm
  obtain rfl := Loc.cell.inj he
  rw [hW l] at hx
  cases hx

theorem nw_nil {W : Footprint} : ∀ x, W x = false → Loc.cell x ∉ writeSet ([] : List Write) :=
  fun _ _ h => by simp [writeSet] at h

theorem Prog.modifies {b : BitVec 64} {code : Array (BitVec 32)} {W : Footprint}
    {P : List (Nat × Nat)} (hp : Prog b code W P) :
    Modifies ((region b code).sys (aluMachine cfg)) ((region b code).exitTest (aluMachine cfg))
      (Prog.J b code P) (fun s x => s.readCell x) (fun x => W x = true) := by
  intro s t ⟨hr, hpc⟩ hex hst
  rcases hpc with hpc | ⟨p, hmem, hpc⟩
  · rw [exitTest_at b code code.size hpc (Nat.le_refl _) hp.size] at hex
    simp at hex
  · obtain ⟨ws, hv, hw, he⟩ := hp.steps p hmem s hr hpc
    have he' : (region b code).sys (aluMachine cfg) s = .next (issuePost s ws p.2) := he
    rw [he'] at hst
    obtain rfl := RjIsa.Logic.Step.next.inj hst
    refine ⟨⟨ready_post p.2 hr hv, ?_⟩, fun x hx => ?_⟩
    · have ht := post_pc b ws p.2 hpc
      rcases hp.next p hmem with h | ⟨q, hq, hqe⟩
      · exact .inl (by rw [ht, h])
      · exact .inr ⟨q, hq, by rw [ht, hqe]⟩
    · have hx' : W x = false := by simpa using hx
      exact (readCell_issuePost_of s ws p.2 (hw x hx') (ne_of_footprint hx' hp.pc.1)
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

/-- **Exported gfx1250 goal from a V5 theorem.** The V5 equivalence on the cells `cs`, a contract
whose MODE selects VGPR-MSB bank 0 and which has no constraints or input masks, the two sides'
programs, and the live-outs outside both footprints or VGPRs of `rs` (whose lanes `cs` lists) give
the exported goal on the cdna5 issue step. -/
theorem goal_of_v5 {k : Contract} {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {cs : List Cell}
    {rs : List Nat} {W₁ W₂ : Footprint} {P₁ P₂ : List (Nat × Nat)}
    (h : Equiv (aluMachine cfg) Ready (obs cs) (region b₁ c₁) (region b₂ c₂))
    (hc : k.constraints = []) (hm : k.inputMasks = [])
    (hb : ∀ s : WaveState cfg, s.mode = k.mode → s.vgprMsbMode = 0)
    (hcs : ∀ r ∈ rs, ∀ l < waveLanes, Cell.vgpr r l ∈ cs)
    (hp₁ : Prog b₁ c₁ W₁ P₁) (hp₂ : Prog b₂ c₂ W₂ P₂)
    (hok : k.liveOut.all (frameOk W₁ W₂ rs) = true) :
    Equiv machine (Pre k) (Obs k) (Wave.Region.ofRange b₁ c₁ (Pre k))
      (Wave.Region.ofRange b₂ c₂ (Pre k)) :=
  Logic.Cdna5.Equiv.of_alu (equiv_of_lanes (issue := aluStep cfg Exec.Table.forms5) h
    (pre_sat k hc hm) (fun _ hs => ready_of_pre hb hs) hcs hp₁.modifies hp₂.modifies
    (fun _ hs => hp₁.init (ready_of_pre hb hs)) (fun _ hs => hp₂.init (ready_of_pre hb hs))
    hp₁.pc hp₂.pc hok)

/-- Every lane of each VGPR of `ks` is a lane of a VGPR of `rs` (whose lanes `cs` lists) or
outside both footprints. -/
def keepOk (W₁ W₂ : Footprint) (rs ks : List Nat) : Bool :=
  ks.all fun r => rs.contains r || (List.range waveLanes).all fun l => free W₁ W₂ (.vgpr r l)

/-- **The keep-inactive clause from a V5 theorem.** With the data of `goal_of_v5`, the VGPRs `ks`
whose lanes `cs` compares or which neither side writes agree at the two exits on every lane, so
on the lanes outside the entry EXEC. -/
theorem keep_of_v5 {k : Contract} {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {cs : List Cell}
    {rs ks : List Nat} {W₁ W₂ : Footprint} {P₁ P₂ : List (Nat × Nat)}
    (h : Equiv (aluMachine cfg) Ready (obs cs) (region b₁ c₁) (region b₂ c₂))
    (hb : ∀ s : WaveState cfg, s.mode = k.mode → s.vgprMsbMode = 0)
    (hcs : ∀ r ∈ rs, ∀ l < waveLanes, Cell.vgpr r l ∈ cs)
    (hp₁ : Prog b₁ c₁ W₁ P₁) (hp₂ : Prog b₂ c₂ W₂ P₂) (hok : keepOk W₁ W₂ rs ks = true) :
    KeepsInactive machine (Pre k) ks (Wave.Region.ofRange b₁ c₁ (Pre k))
      (Wave.Region.ofRange b₂ c₂ (Pre k)) := by
  intro s hs t₁ t₂ h₁ h₂ r hr l hl _
  have hR := ready_of_pre hb hs
  obtain ⟨u₁, u₂, g₁, g₂, ho⟩ := h.2 s hR
  have g₁' : (Wave.Region.ofRange b₁ c₁ (Pre k)).Reach machine s (.exit u₁) := reach_of_alu g₁
  have g₂' : (Wave.Region.ofRange b₂ c₂ (Pre k)).Reach machine s (.exit u₂) := reach_of_alu g₂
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

end RjIsa.Logic.Export.Cdna5
