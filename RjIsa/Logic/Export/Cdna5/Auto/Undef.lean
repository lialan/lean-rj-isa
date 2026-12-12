-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Undef
import RjIsa.Logic.Export.Cdna5.Auto.Inflight

/-!
# Generated proofs of goals over undefined inactive input lanes

The proofs of `EquivU` goals (`RjIsa/Logic/Export/Cdna5/Undef.lean`) for generated programs.

* `refill U f s` changes only the VGPR file (`refill_vgpr_only`): the wave stays `Ready`
  (`ready_refill`), EXEC is kept (`execOf_refill`), and a VGPR lane reads `f r l` when `r ∈ U`
  and the lane is outside EXEC, else its value in `s` (`readCell_refill_vgpr`).
* `PreInflight` and `Pre` hold of the refill when no constraint and no input mask of the
  contract reads a VGPR of `U` (`preInflight_refill`, `pre_refill`).
* `RefillRuns U F b₁ c₁ b₂ c₂ rs xs`: from every `Ready` state `s`, old runs from
  `refill U (F s) s` and new from `s` to exit states that agree on the lanes in `s`'s EXEC of the
  VGPRs `rs` and on the cells `xs` (`refillRuns_of_progs` for two straight-line programs; the
  generator compares the exit states with `lane_equiv`, given the reads of the refill,
  `refill_reads`). Lanes outside EXEC are not compared: a refilled VGPR differs there.
* `goalU_of_autoI`, `goalU_of_auto`: the exported `EquivU` goal from `RefillRuns`, as
  `goal_of_autoI'` and `goal_of_auto'` do for `Equiv`. `frameOkU` admits a live-out item when the
  generated theorem compares it (a cell of `xs`; a VGPR of `rs` only as an active-lane item, with
  EXEC outside both footprints) or when it is outside both footprints, old's widened by the VGPRs
  of `U` (`undefCell`): the refill changes them.
* `keepsInactive_nil`: the keep-inactive clause with no VGPRs.
-/

namespace RjIsa.Logic.Export.Cdna5.Auto

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Logic.Cdna5.Auto
open RjIsa.Logic.Export (Key Constraint Contract Footprint)
open RjIsa.Logic.Export.Cdna5 (frameOk region_frame PreInflight Pre refill EquivU read holds Obs
  obs_iff KeepsInactive ready_of_pre pre_sat)

/-! ## The refilled state -/

theorem foldl_inv {α β : Type} (P : β → Prop) (g : β → α → β) (hg : ∀ b a, P b → P (g b a)) :
    ∀ (l : List α) (b : β), P b → P (l.foldl g b)
  | [], _, h => h
  | a :: l, b, h => foldl_inv P g hg l (g b a) (hg b a h)

/-- A refill changes only the VGPR file. -/
theorem refill_vgpr_only (U : List Nat) (f : Nat → Nat → BitVec 32) (s : WaveState cfg) :
    ∃ v, refill U f s = { s with vgpr := v } := by
  unfold refill
  refine foldl_inv (fun t => ∃ v, t = { s with vgpr := v }) _ ?_ U s ⟨s.vgpr, rfl⟩
  intro t r ht
  refine foldl_inv (fun t => ∃ v, t = { s with vgpr := v }) _ ?_ _ t ht
  intro u l ⟨v, hv⟩
  subst hv
  split
  · exact ⟨v, rfl⟩
  · exact ⟨_, rfl⟩

@[simp] theorem execOf_refill (U : List Nat) (f : Nat → Nat → BitVec 32) (s : WaveState cfg) :
    execOf (refill U f s) = execOf s := by
  obtain ⟨v, hv⟩ := refill_vgpr_only U f s
  rw [hv, execOf_eq, execOf_eq]
  rfl

theorem execMask_eq_execOf (s : WaveState cfg) : s.execMask = execOf s :=
  (RjIsa.Exec.Vint.execMaskP_readLoc s).symm

/-- A refill keeps `Ready`. -/
theorem ready_refill {U : List Nat} {f : Nat → Nat → BitVec 32} {s : WaveState cfg}
    (h : Ready s) : Ready (refill U f s) := by
  obtain ⟨v, hv⟩ := refill_vgpr_only U f s
  have he := execOf_refill U f s
  rw [hv] at he ⊢
  exact ⟨h.iss, h.bank, fun l hl => h.wm l (he ▸ hl), h.pend⟩

/-- Lane `l'` of VGPR `r'` after one VGPR's lane writes outside `e`. -/
theorem readCell_fold_lanes (r : Nat) (e : BitVec 64) (g : Nat → BitVec 32) (r' l' : Nat) :
    ∀ (ls : List Nat) (t : WaveState cfg),
      (ls.foldl (fun t l => if e.getLsbD l then t else t.writeCell (.vgpr r l) (g l)) t).readCell
          (.vgpr r' l') =
        if r = r' ∧ l' ∈ ls ∧ e.getLsbD l' = false ∧ (Cell.vgpr r' l').InBounds cfg then g l'
        else t.readCell (.vgpr r' l')
  | [], t => by simp
  | l :: ls, t => by
    rw [List.foldl_cons, readCell_fold_lanes r e g r' l' ls]
    by_cases hc : r = r' ∧ l' ∈ ls ∧ e.getLsbD l' = false ∧ (Cell.vgpr r' l').InBounds cfg
    · rw [ite_eq_left hc, ite_eq_left ⟨hc.1, List.mem_cons_of_mem _ hc.2.1, hc.2.2⟩]
    · rw [ite_eq_right hc]
      by_cases he : e.getLsbD l = true
      · rw [ite_eq_left he]
        rw [ite_eq_right]
        rintro ⟨h1, h2, h3, h4⟩
        rcases List.mem_cons.1 h2 with rfl | h2
        · rw [he] at h3; cases h3
        · exact hc ⟨h1, h2, h3, h4⟩
      · rw [ite_eq_right he]
        by_cases hx : Cell.vgpr r l = Cell.vgpr r' l'
        · obtain ⟨rfl, rfl⟩ := Cell.vgpr.inj hx
          by_cases hb : (Cell.vgpr r l).InBounds cfg
          · rw [WaveState.readCell_writeCell_self _ hb _,
              ite_eq_left ⟨rfl, List.mem_cons_self .., by simpa using he, hb⟩]
          · rw [WaveState.writeCell_of_not_inBounds _ hb, ite_eq_right (fun h => hb h.2.2.2)]
        · rw [WaveState.readCell_writeCell_ne _ hx, ite_eq_right]
          rintro ⟨h1, h2, h3, h4⟩
          rcases List.mem_cons.1 h2 with rfl | h2
          · exact hx (by rw [h1])
          · exact hc ⟨h1, h2, h3, h4⟩

/-- Lane `l'` of VGPR `r'` after the refill writes of the VGPRs `V`. -/
theorem readCell_fold_regs (e : BitVec 64) (f : Nat → Nat → BitVec 32) (r' l' : Nat) :
    ∀ (V : List Nat) (t : WaveState cfg),
      (V.foldl (fun t r => (List.range waveLanes).foldl (fun t l =>
          if e.getLsbD l then t else t.writeCell (.vgpr r l) (f r l)) t) t).readCell
          (.vgpr r' l') =
        if r' ∈ V ∧ l' < waveLanes ∧ e.getLsbD l' = false ∧ (Cell.vgpr r' l').InBounds cfg then
          f r' l'
        else t.readCell (.vgpr r' l')
  | [], t => by simp
  | r :: V, t => by
    rw [List.foldl_cons, readCell_fold_regs e f r' l' V, readCell_fold_lanes]
    simp only [List.mem_range, List.mem_cons]
    by_cases hc : r' ∈ V ∧ l' < waveLanes ∧ e.getLsbD l' = false ∧
        (Cell.vgpr r' l').InBounds cfg
    · rw [ite_eq_left hc, ite_eq_left ⟨.inr hc.1, hc.2⟩]
    · rw [ite_eq_right hc]
      by_cases hr : r = r'
      · subst hr
        simp only [true_or, true_and]
      · rw [ite_eq_right (fun h => hr h.1), ite_eq_right]
        rintro ⟨h1 | h1, h2⟩
        · exact hr h1.symm
        · exact hc ⟨h1, h2⟩

/-- **A VGPR lane of the refill**: `f r l` when `r ∈ U` and the lane is outside EXEC, else its
value in `s`. -/
@[simp] theorem readCell_refill_vgpr {U : List Nat} {f : Nat → Nat → BitVec 32}
    {s : WaveState cfg} {r l : Nat} (hr : r < 1024) (hl : l < 32) :
    (refill U f s).readCell (.vgpr r l) =
      if r ∈ U ∧ (execOf s).getLsbD l = false then f r l else s.readCell (.vgpr r l) := by
  have hb : (Cell.vgpr r l).InBounds cfg := ⟨hr, hl⟩
  unfold refill
  rw [readCell_fold_regs, execMask_eq_execOf]
  by_cases h : r ∈ U ∧ (execOf s).getLsbD l = false
  · rw [ite_eq_left ⟨h.1, hl, h.2, hb⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.2.1⟩), ite_eq_right h]

/-- The VGPRs a refill may change. -/
def undefCell (U : List Nat) : Cell → Bool
  | .vgpr r _ => U.contains r
  | _ => false

/-- A cell outside the refill's VGPRs keeps its value. -/
theorem readCell_refill_of {U : List Nat} {f : Nat → Nat → BitVec 32} {s : WaveState cfg}
    {x : Cell} (hx : undefCell U x = false) : (refill U f s).readCell x = s.readCell x := by
  cases x with
  | vgpr r l =>
    have hr : r ∉ U := by simpa [undefCell] using hx
    unfold refill
    rw [readCell_fold_regs, ite_eq_right (fun h => hr h.1)]
  | _ =>
    obtain ⟨v, hv⟩ := refill_vgpr_only U f s
    rw [hv]
    rfl

/-- Every cell but a VGPR keeps its value across a refill. -/
theorem readCell_refill_ne {U : List Nat} {f : Nat → Nat → BitVec 32} {s : WaveState cfg}
    {x : Cell} (hx : ∀ r l, x ≠ .vgpr r l) : (refill U f s).readCell x = s.readCell x :=
  readCell_refill_of (by cases x <;> first | rfl | exact absurd rfl (hx _ _))

@[simp] theorem readCell_refill_sgpr {U : List Nat} {f : Nat → Nat → BitVec 32}
    {s : WaveState cfg} (i : Nat) : (refill U f s).readCell (.sgpr i) = s.readCell (.sgpr i) :=
  readCell_refill_ne (by simp)

@[simp] theorem readCell_refill_vccLo {U : List Nat} {f : Nat → Nat → BitVec 32}
    {s : WaveState cfg} : (refill U f s).readCell .vccLo = s.readCell .vccLo :=
  readCell_refill_ne (by simp)

@[simp] theorem readCell_refill_vccHi {U : List Nat} {f : Nat → Nat → BitVec 32}
    {s : WaveState cfg} : (refill U f s).readCell .vccHi = s.readCell .vccHi :=
  readCell_refill_ne (by simp)

@[simp] theorem readCell_refill_status {U : List Nat} {f : Nat → Nat → BitVec 32}
    {s : WaveState cfg} : (refill U f s).readCell .status = s.readCell .status :=
  readCell_refill_ne (by simp)

@[simp] theorem readCell_refill_m0 {U : List Nat} {f : Nat → Nat → BitVec 32}
    {s : WaveState cfg} : (refill U f s).readCell .m0 = s.readCell .m0 :=
  readCell_refill_ne (by simp)

/-- The reads of a refill the generated comparisons use, as one conjunction (the generator puts
it in the context, where `lane_simp` takes its parts as rewrites). -/
theorem refill_reads (U : List Nat) (f : Nat → Nat → BitVec 32) (s : WaveState cfg) :
    (∀ {r l : Nat}, r < 1024 → l < 32 → (refill U f s).readCell (.vgpr r l) =
      if r ∈ U ∧ (execOf s).getLsbD l = false then f r l else s.readCell (.vgpr r l)) ∧
    execOf (refill U f s) = execOf s ∧
    (∀ i, (refill U f s).readCell (.sgpr i) = s.readCell (.sgpr i)) ∧
    (refill U f s).readCell .vccLo = s.readCell .vccLo ∧
    (refill U f s).readCell .vccHi = s.readCell .vccHi ∧
    (refill U f s).readCell .status = s.readCell .status ∧
    (refill U f s).readCell .m0 = s.readCell .m0 :=
  ⟨fun hr hl => readCell_refill_vgpr hr hl, execOf_refill U f s, readCell_refill_sgpr,
    readCell_refill_vccLo, readCell_refill_vccHi, readCell_refill_status, readCell_refill_m0⟩

/-! ## The precondition of the refill -/

/-- The key is not a VGPR of `U`. -/
def keyFree (U : List Nat) : Key → Bool
  | .cell x => !undefCell U x
  | .scc => true

/-- The constraint reads no VGPR of `U`. -/
def consFree (U : List Nat) : Constraint → Bool
  | .bits x _ _ => keyFree U x
  | .range x _ _ => keyFree U x
  | .eq x y => keyFree U x && keyFree U y

theorem read_refill {U : List Nat} {f : Nat → Nat → BitVec 32} {s : WaveState cfg} {x : Key}
    (hx : keyFree U x = true) : read (refill U f s) x = read s x := by
  cases x with
  | cell c =>
    have hc : undefCell U c = false := by simpa [keyFree] using hx
    exact readCell_refill_of hc
  | scc =>
    obtain ⟨v, hv⟩ := refill_vgpr_only U f s
    rw [hv]
    rfl

theorem holds_refill {U : List Nat} {f : Nat → Nat → BitVec 32} {s : WaveState cfg}
    {c : Constraint} (hc : consFree U c = true) (h : holds s c) : holds (refill U f s) c := by
  cases c with
  | bits x zero one =>
    have hx : keyFree U x = true := hc
    simpa only [holds, read_refill hx] using h
  | range x lo hi =>
    have hx : keyFree U x = true := hc
    simpa only [holds, read_refill hx] using h
  | eq x y =>
    have hxy : keyFree U x = true ∧ keyFree U y = true := by simpa [consFree] using hc
    simpa only [holds, read_refill hxy.1, read_refill hxy.2] using h

theorem masks_refill {U : List Nat} {f : Nat → Nat → BitVec 32} {s : WaveState cfg}
    {ms : List (Nat × BitVec 32)} (hm : ms.all (fun p => !U.contains p.1) = true)
    (h : ∀ p ∈ ms, ∀ l < waveLanes, s.readCell (.vgpr p.1 l) &&& ~~~p.2 = 0) :
    ∀ p ∈ ms, ∀ l < waveLanes, (refill U f s).readCell (.vgpr p.1 l) &&& ~~~p.2 = 0 := by
  intro p hp l hl
  rw [List.all_eq_true] at hm
  have hu : undefCell U (.vgpr p.1 l) = false := by simpa [undefCell] using hm p hp
  rw [readCell_refill_of hu]
  exact h p hp l hl

/-- `PreInflight` holds of a refill when no constraint and no input mask reads a VGPR of `U`. -/
theorem preInflight_refill {k : Contract} {U : List Nat} {f : Nat → Nat → BitVec 32}
    {s : WaveState cfg} (hc : k.constraints.all (consFree U) = true)
    (hm : k.inputMasks.all (fun p => !U.contains p.1) = true) (h : PreInflight k s) :
    PreInflight k (refill U f s) := by
  have hcons : ∀ c ∈ k.constraints, holds (refill U f s) c := by
    rw [List.all_eq_true] at hc
    exact fun c hm' => holds_refill (hc c hm') (h.cons c hm')
  have hmasks := masks_refill (f := f) (s := s) hm h.masks
  obtain ⟨v, hv⟩ := refill_vgpr_only U f s
  rw [hv] at hcons hmasks ⊢
  exact ⟨h.mode, h.issuable, h.noMemTrap, h.writeMask, h.exec, hcons, hmasks⟩

/-- `Pre` holds of a refill when no constraint and no input mask reads a VGPR of `U`. -/
theorem pre_refill {k : Contract} {U : List Nat} {f : Nat → Nat → BitVec 32}
    {s : WaveState cfg} (hc : k.constraints.all (consFree U) = true)
    (hm : k.inputMasks.all (fun p => !U.contains p.1) = true) (h : Pre k s) :
    Pre k (refill U f s) := by
  have hcons : ∀ c ∈ k.constraints, holds (refill U f s) c := by
    rw [List.all_eq_true] at hc
    exact fun c hm' => holds_refill (hc c hm') (h.cons c hm')
  have hmasks := masks_refill (f := f) (s := s) hm h.masks
  obtain ⟨v, hv⟩ := refill_vgpr_only U f s
  rw [hv] at hcons hmasks ⊢
  exact ⟨h.mode, h.issuable, h.idle, h.noMemTrap, h.writeMask, h.exec, hcons, hmasks⟩

/-! ## Runs from a refill -/

/-- From every `Ready` state `s`, old at `b₁` runs from `refill U (F s) s` and new at `b₂` from
`s` to exit states that agree on the lanes in `s`'s EXEC of the VGPRs `rs` and on the cells
`xs`. -/
def RefillRuns (U : List Nat) (F : WaveState cfg → Nat → Nat → BitVec 32) (b₁ : BitVec 64)
    (c₁ : Array (BitVec 32)) (b₂ : BitVec 64) (c₂ : Array (BitVec 32)) (rs : List Nat)
    (xs : List Cell) : Prop :=
  ∀ s, Ready s → ∃ t₁ t₂, (region b₁ c₁).Reach (aluMachine cfg) (refill U (F s) s) (.exit t₁) ∧
    (region b₂ c₂).Reach (aluMachine cfg) s (.exit t₂) ∧
    (∀ r ∈ rs, ∀ l < waveLanes, (execOf s).getLsbD l = true →
      t₁.readCell (.vgpr r l) = t₂.readCell (.vgpr r l)) ∧
    ∀ x ∈ xs, t₁.readCell x = t₂.readCell x

/-- **`RefillRuns` of two straight-line programs** whose exit states, old's from the refill,
agree on the EXEC lanes of `rs` and on the cells `xs`. -/
theorem refillRuns_of_progs {U : List Nat} {F : WaveState cfg → Nat → Nat → BitVec 32}
    {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {P₁ P₂ : RjIsa.Logic.Cdna5.Auto.Prog}
    {rs : List Nat} {xs : List Cell} (hs₁ : c₁.size < 2 ^ 32) (hs₂ : c₂.size < 2 ^ 32)
    (hp₁ : ProgOk b₁ c₁ 0 P₁) (hp₂ : ProgOk b₂ c₂ 0 P₂)
    (hl : ∀ s : WaveState cfg, Ready s → ∀ r ∈ rs, ∀ l < waveLanes,
      (execOf s).getLsbD l = true →
      (runW P₁ ((region b₁ c₁).init (aluMachine cfg) (refill U (F s) s))).readCell (.vgpr r l) =
        (runW P₂ ((region b₂ c₂).init (aluMachine cfg) s)).readCell (.vgpr r l))
    (hx : ∀ s : WaveState cfg, Ready s → ∀ x ∈ xs,
      (runW P₁ ((region b₁ c₁).init (aluMachine cfg) (refill U (F s) s))).readCell x =
        (runW P₂ ((region b₂ c₂).init (aluMachine cfg) s)).readCell x) :
    RefillRuns U F b₁ c₁ b₂ c₂ rs xs := fun s hr =>
  ⟨_, _, run_prog hs₁ P₁ 0 _ hp₁ (ready_init (ready_refill hr)) (init_pc b₁ c₁ _),
    run_prog hs₂ P₂ 0 _ hp₂ (ready_init hr) (init_pc b₂ c₂ s), hl s hr, hx s hr⟩

/-! ## The exported goal -/

/-- A live-out item the refill goal admits: a cell of `xs` (compared), an active-lane VGPR item
of `rs` (compared on the entry EXEC, with EXEC outside both footprints), or an item outside both
footprints, old's widened by the refilled VGPRs. -/
def frameOkU (W₁ W₂ : Footprint) (rs : List Nat) (xs : List Cell) : Export.Item → Bool
  | .key (.cell x) _ => xs.contains x || Export.free W₁ W₂ x
  | .key .scc _ => xs.contains .status || Export.free W₁ W₂ .status
  | .lanes r _ a =>
    (a && rs.contains r || (List.range waveLanes).all fun l => Export.free W₁ W₂ (.vgpr r l)) &&
      (!a || (Export.free W₁ W₂ .execLo && Export.free W₁ W₂ .execHi))

theorem execOf_getLsbD {s : WaveState cfg} {l : Nat} (hl : l < waveLanes) :
    (execOf s).getLsbD l = s.exec.getLsbD l := by
  rw [execOf_eq, BitVec.getLsbD_and]
  have hm : cfg.laneMask.getLsbD l = true := by
    have key : ∀ k < 32, cfg.laneMask.getLsbD k = true := by decide
    exact key l hl
  rw [hm, Bool.and_true]
  show (pack (hi32 s.exec) (lo32 s.exec)).getLsbD l = _
  rw [pack_hi_lo]

/-- The live-out agreement at the exits, old run from the refill. -/
theorem agree_of_refill {U : List Nat} {f : Nat → Nat → BitVec 32} {b₁ b₂ : BitVec 64}
    {c₁ c₂ : Array (BitVec 32)} {rs : List Nat} {xs : List Cell}
    {W₁ W₂ : Footprint} {Q₁ Q₂ : List (Nat × Nat)} {s t₁ t₂ : WaveState cfg} {i : Export.Item}
    (hr : Ready s) (hp₁ : ProgA b₁ c₁ W₁ Q₁) (hp₂ : ProgA b₂ c₂ W₂ Q₂)
    (h₁ : (region b₁ c₁).Reach (aluMachine cfg) (refill U f s) (.exit t₁))
    (h₂ : (region b₂ c₂).Reach (aluMachine cfg) s (.exit t₂))
    (hl : ∀ r ∈ rs, ∀ l < waveLanes, (execOf s).getLsbD l = true →
      t₁.readCell (.vgpr r l) = t₂.readCell (.vgpr r l))
    (hx : ∀ x ∈ xs, t₁.readCell x = t₂.readCell x)
    (hi : frameOkU (fun x => W₁ x || undefCell U x) W₂ rs xs i = true) :
    Export.Cdna5.agree t₁ t₂ i := by
  have f₁ := region_frame (issue := aluStep cfg Exec.Table.forms5) hp₁.modifies hp₁.pc
    (hp₁.init (ready_refill hr)) h₁
  have f₂ := region_frame (issue := aluStep cfg Exec.Table.forms5) hp₂.modifies hp₂.pc
    (hp₂.init hr) h₂
  have g₁ : ∀ x, (W₁ x || undefCell U x) = false → t₁.readCell x = s.readCell x := by
    intro x hx'
    rw [Bool.or_eq_false_iff] at hx'
    rw [f₁ x hx'.1, readCell_refill_of hx'.2]
  have hcell : ∀ x, Export.free (fun x => W₁ x || undefCell U x) W₂ x = true →
      t₁.readCell x = t₂.readCell x := fun x h =>
    (g₁ x (Export.free_left h)).trans (f₂ x (Export.free_right h)).symm
  cases i with
  | key k m =>
    cases k with
    | cell x =>
      simp only [frameOkU, Bool.or_eq_true, List.contains_iff_mem] at hi
      show t₁.readCell x &&& m = t₂.readCell x &&& m
      rcases hi with hi | hi
      · rw [hx x hi]
      · rw [hcell x hi]
    | scc =>
      simp only [frameOkU, Bool.or_eq_true, List.contains_iff_mem] at hi
      have he : t₁.readCell .status = t₂.readCell .status := by
        rcases hi with hi | hi
        · exact hx _ hi
        · exact hcell _ hi
      show (if t₁.readScc then (1 : BitVec 32) else 0) &&& m =
        (if t₂.readScc then (1 : BitVec 32) else 0) &&& m
      have hs : t₁.readScc = t₂.readScc := congrArg (·.getLsbD 0) he
      rw [hs]
  | lanes r m a =>
    unfold frameOkU at hi
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.all_eq_true,
      List.mem_range, Bool.not_eq_true'] at hi
    obtain ⟨hl', he⟩ := hi
    unfold Export.Cdna5.agree
    rcases hl' with ⟨ha, hrs⟩ | hfree
    · subst ha
      have he' : Export.free (fun x => W₁ x || undefCell U x) W₂ .execLo = true ∧
          Export.free (fun x => W₁ x || undefCell U x) W₂ .execHi = true := by
        simpa using he
      have hlo := g₁ _ (Export.free_left he'.1)
      have hhi := g₁ _ (Export.free_left he'.2)
      have ht₁ : t₁.exec = s.exec := exec_eq_of_cells hlo hhi
      refine ⟨fun _ => exec_eq_of_cells (hcell _ he'.1) (hcell _ he'.2), fun l hl'' ha => ?_⟩
      have hact : t₁.exec.getLsbD l = true := by simpa using ha
      rw [ht₁] at hact
      rw [hl r hrs l hl'' (by rw [execOf_getLsbD hl'']; exact hact)]
    · refine ⟨fun ha => ?_, fun l hl'' _ => by rw [hcell _ (hfree l hl'')]⟩
      subst ha
      have he' : Export.free (fun x => W₁ x || undefCell U x) W₂ .execLo = true ∧
          Export.free (fun x => W₁ x || undefCell U x) W₂ .execHi = true := by
        simpa using he
      exact exec_eq_of_cells (hcell _ he'.1) (hcell _ he'.2)

/-- **Exported goal over undefined inactive lanes, memory in flight**: the `EquivU` goal over
`PreInflight` from `RefillRuns`. -/
theorem goalU_of_autoI {k : Contract} {U : List Nat} {F : WaveState cfg → Nat → Nat → BitVec 32}
    {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {rs : List Nat}
    {xs : List Cell} {W₁ W₂ : Footprint} {Q₁ Q₂ : List (Nat × Nat)}
    (h : RefillRuns U F b₁ c₁ b₂ c₂ rs xs) (hsat : ∃ s, PreInflight k s)
    (hb : ∀ s : WaveState cfg, s.mode = k.mode → s.vgprMsbMode = 0)
    (hc : k.constraints.all (consFree U) = true)
    (hm : k.inputMasks.all (fun p => !U.contains p.1) = true)
    (hp₁ : ProgA b₁ c₁ W₁ Q₁) (hp₂ : ProgA b₂ c₂ W₂ Q₂)
    (hok : k.liveOut.all (frameOkU (fun x => W₁ x || undefCell U x) W₂ rs xs) = true) :
    EquivU machine (PreInflight k) (Obs k) U
      (Wave.Region.ofRange b₁ c₁ (PreInflight k)) (Wave.Region.ofRange b₂ c₂ (PreInflight k)) := by
  refine ⟨hsat, fun s hs => ⟨F s, preInflight_refill hc hm hs, ?_⟩⟩
  have hr := ready_of_preInflight hb hs
  obtain ⟨t₁, t₂, h₁, h₂, hl, hx⟩ := h s hr
  rw [List.all_eq_true] at hok
  exact ⟨t₁, t₂, reach_of_alu h₁, reach_of_alu h₂, obs_iff fun i hi =>
    agree_of_refill hr hp₁ hp₂ h₁ h₂ hl hx (hok i hi)⟩

/-- **Exported goal over undefined inactive lanes**: the `EquivU` goal over `Pre` from
`RefillRuns`. -/
theorem goalU_of_auto {k : Contract} {U : List Nat} {F : WaveState cfg → Nat → Nat → BitVec 32}
    {b₁ b₂ : BitVec 64} {c₁ c₂ : Array (BitVec 32)} {rs : List Nat}
    {xs : List Cell} {W₁ W₂ : Footprint} {Q₁ Q₂ : List (Nat × Nat)}
    (h : RefillRuns U F b₁ c₁ b₂ c₂ rs xs) (hcn : k.constraints = []) (hmn : k.inputMasks = [])
    (hb : ∀ s : WaveState cfg, s.mode = k.mode → s.vgprMsbMode = 0)
    (hp₁ : ProgA b₁ c₁ W₁ Q₁) (hp₂ : ProgA b₂ c₂ W₂ Q₂)
    (hok : k.liveOut.all (frameOkU (fun x => W₁ x || undefCell U x) W₂ rs xs) = true) :
    EquivU machine (Pre k) (Obs k) U
      (Wave.Region.ofRange b₁ c₁ (Pre k)) (Wave.Region.ofRange b₂ c₂ (Pre k)) := by
  refine ⟨pre_sat k hcn hmn, fun s hs => ⟨F s, pre_refill (by simp [hcn]) (by simp [hmn]) hs, ?_⟩⟩
  have hr := ready_of_pre hb hs
  obtain ⟨t₁, t₂, h₁, h₂, hl, hx⟩ := h s hr
  rw [List.all_eq_true] at hok
  exact ⟨t₁, t₂, reach_of_alu h₁, reach_of_alu h₂, obs_iff fun i hi =>
    agree_of_refill hr hp₁ hp₂ h₁ h₂ hl hx (hok i hi)⟩

/-- The keep-inactive clause with no VGPRs holds. -/
theorem keepsInactive_nil {κ : Type} {M : Machine κ (WaveState cfg) (BitVec 64)}
    {pre : WaveState cfg → Prop} {r₁ r₂ : Region κ (WaveState cfg) (BitVec 64)} :
    KeepsInactive M pre [] r₁ r₂ := by
  intro _ _ _ _ _ _ r hr
  cases hr

end RjIsa.Logic.Export.Cdna5.Auto
