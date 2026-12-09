-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Guard
import RjIsa.Verify.State

/-!
# Lemmas about the operand layer

* Slices: a read program's result depends only on the locations it reads (`Rd.run_congr`), so
  running it on the projected slice gives the full-state result (`run_project`), for every
  operand read (`readScalar32_slice` ... `readLane64_congr`).
* Write sets: `applyWrites` changes no location outside the write set (`readLoc_applyWrites`,
  `readCell_applyWrites`) and none of the non-register state (`applyWrites_vgprWriteMask` ...).
* Lane writes: `write_lane` over a lane mask touches only lanes in the mask and in the VGPR write
  mask (`writeLanes32_inactive`).
* One execution model: native-order execution equals snapshot reads followed by `applyWrites`
  under the snapshot rule (`Prog.execFull_eq_snap`); effect programs satisfy it
  (`Prog.execFull_ofEff`), and their execution factors through the slice (`exec_eq_slice`).
* Guards: a discarded VALU result changes nothing but the error (`exec_lockedP_discard`); a
  protected TTMP destination keeps SCC (`readScc_exec_lockedP_preserve`).
* Agreement with the state layer: the wave-level read programs and implicit writers equal the
  `WaveState` accessors (`applyGprIdxP_run`, `applyWrites_writeSccW`, ...).
-/

namespace RjIsa.Operand

open WaveState

variable {c : WaveConfig}

/-! ## Words -/

theorem setWidth_64_32 (x : BitVec 32) : (x.setWidth 64).setWidth 32 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp

theorem word_update (x v : BitVec 32) :
    (x &&& ~~~BitVec.allOnes 32) ||| (v &&& BitVec.allOnes 32) = v := by
  rw [BitVec.not_allOnes, BitVec.and_allOnes]
  simp

theorem bitMask_zero : bitMask 0 = 1#32 := by decide

/-! ## Reading cells -/

@[simp] theorem readLoc_cell (s : WaveState c) (x : Cell) :
    readLoc s (.cell x) = (s.readCell x).setWidth 64 := rfl

@[simp] theorem getCell_run (s : WaveState c) (x : Cell) :
    (getCell x).run (readLoc s) = s.readCell x := by
  simp [getCell, Rd.run]

@[simp] theorem get64_run (g : Loc → BitVec 64) (x : Loc) : (get64 x).run g = g x := rfl

@[simp] theorem getFlag_inTrapHandler_run (s : WaveState c) :
    (getFlag .inTrapHandler).run (readLoc s) = s.trap.inTrapHandler := by
  simp only [getFlag, Rd.run, readLoc]
  cases s.trap.inTrapHandler <;> decide

/-! ## Slices -/

theorem lookup_map_self {f : Loc → BitVec 64} {x : Loc} :
    ∀ {l : List Loc}, x ∈ l → (l.map fun y => (y, f y)).lookup x = some (f x)
  | y :: ys, h => by
    simp only [List.map_cons, List.lookup]
    by_cases hxy : x = y
    · subst hxy; simp
    · have : x ∈ ys := by simpa [hxy] using h
      have hb : (x == y) = false := by simp [hxy]
      simp [hb, lookup_map_self this]

/-- Running a program on its projected slice gives the full-state result. -/
theorem run_project {α : Type} (s : WaveState c) (p : Rd α) :
    p.run (project s p).get = p.run (readLoc s) :=
  (Rd.run_congr p fun x hx => by simp [Slice.get, project, lookup_map_self hx]).1

/-- The four operand reads depend only on their slices. -/
theorem readScalar32_slice (s : WaveState c) (o : Opnd) :
    (readScalar32P c o).run (project s (readScalar32P c o)).get =
      (readScalar32P c o).run (readLoc s) := run_project s _

theorem readScalar64_slice (s : WaveState c) (o : Opnd) :
    (readScalar64P c o).run (project s (readScalar64P c o)).get =
      (readScalar64P c o).run (readLoc s) := run_project s _

theorem readLane32_slice (s : WaveState c) (o : Opnd) (lane : Nat) :
    (readLane32P c o lane).run (project s (readLane32P c o lane)).get =
      (readLane32P c o lane).run (readLoc s) := run_project s _

theorem readLane64_slice (s : WaveState c) (o : Opnd) (lane : Nat) :
    (readLane64P c o lane).run (project s (readLane64P c o lane)).get =
      (readLane64P c o lane).run (readLoc s) := run_project s _

/-- Two states that agree on the locations a read touches give the same value and writes. -/
theorem readScalar32_congr {s t : WaveState c} (o : Opnd)
    (h : ∀ x ∈ (readScalar32P c o).trace (readLoc s), readLoc s x = readLoc t x) :
    (readScalar32P c o).run (readLoc t) = (readScalar32P c o).run (readLoc s) :=
  (Rd.run_congr _ h).1

theorem readScalar64_congr {s t : WaveState c} (o : Opnd)
    (h : ∀ x ∈ (readScalar64P c o).trace (readLoc s), readLoc s x = readLoc t x) :
    (readScalar64P c o).run (readLoc t) = (readScalar64P c o).run (readLoc s) :=
  (Rd.run_congr _ h).1

theorem readLane32_congr {s t : WaveState c} (o : Opnd) (lane : Nat)
    (h : ∀ x ∈ (readLane32P c o lane).trace (readLoc s), readLoc s x = readLoc t x) :
    (readLane32P c o lane).run (readLoc t) = (readLane32P c o lane).run (readLoc s) :=
  (Rd.run_congr _ h).1

theorem readLane64_congr {s t : WaveState c} (o : Opnd) (lane : Nat)
    (h : ∀ x ∈ (readLane64P c o lane).trace (readLoc s), readLoc s x = readLoc t x) :
    (readLane64P c o lane).run (readLoc t) = (readLane64P c o lane).run (readLoc s) :=
  (Rd.run_congr _ h).1

/-! ## Write sets -/

@[simp] theorem readCell_reportExecError (s : WaveState c) (e : ExecError) (x : Cell) :
    (s.reportExecError e).readCell x = s.readCell x := by cases x <;> rfl

@[simp] theorem readCell_clearExecError (s : WaveState c) (x : Cell) :
    s.clearExecError.readCell x = s.readCell x := by cases x <;> rfl

theorem readCell_applyWrite {s : WaveState c} {w : Write} {x : Cell} (h : Loc.cell x ∉ w.locs) :
    (applyWrite s w).readCell x = s.readCell x := by
  cases w with
  | bits y mask v =>
    simp only [Write.locs, List.mem_singleton, Loc.cell.injEq] at h
    exact readCell_writeCell_ne s (Ne.symm h) _
  | error e => exact readCell_reportExecError s e x
  | clearError => exact readCell_clearExecError s x

/-- A whole-word write stores the word. -/
@[simp] theorem applyWrite_word (s : WaveState c) (x : Cell) (v : BitVec 32) :
    applyWrite s (.word x v) = s.writeCell x v := by
  show s.writeCell x ((s.readCell x &&& ~~~BitVec.allOnes 32) ||| (v &&& BitVec.allOnes 32)) = _
  rw [word_update]

@[simp] theorem applyWrites_nil (s : WaveState c) : applyWrites s [] = s := rfl

@[simp] theorem applyWrites_cons (s : WaveState c) (w : Write) (ws : List Write) :
    applyWrites s (w :: ws) = applyWrites (applyWrite s w) ws := rfl

theorem applyWrites_append (s : WaveState c) (ws ws' : List Write) :
    applyWrites s (ws ++ ws') = applyWrites (applyWrites s ws) ws' := by
  simp [applyWrites, List.foldl_append]

@[simp] theorem writeSet_nil : writeSet [] = [] := rfl

@[simp] theorem writeSet_cons (w : Write) (ws : List Write) :
    writeSet (w :: ws) = w.locs ++ writeSet ws := rfl

/-- `applyWrites` leaves every cell outside the write set alone. -/
theorem readCell_applyWrites {s : WaveState c} {ws : List Write} {x : Cell}
    (h : Loc.cell x ∉ writeSet ws) : (applyWrites s ws).readCell x = s.readCell x := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    simp only [writeSet_cons, List.mem_append, not_or] at h
    rw [applyWrites_cons, ih h.2, readCell_applyWrite h.1]

/-- The non-register state `applyWrite` keeps. -/
theorem applyWrite_frame (s : WaveState c) (w : Write) :
    (applyWrite s w).trap = s.trap ∧ (applyWrite s w).vgprWriteMask = s.vgprWriteMask ∧
      (applyWrite s w).lds = s.lds ∧ (applyWrite s w).ident = s.ident ∧
      (applyWrite s w).wait = s.wait ∧ (applyWrite s w).run = s.run ∧
      (applyWrite s w).ext = s.ext ∧
      (applyWrite s w).scratch.sharedApertureBase = s.scratch.sharedApertureBase ∧
      (applyWrite s w).scratch.sharedApertureLimit = s.scratch.sharedApertureLimit ∧
      (applyWrite s w).scratch.privateApertureBase = s.scratch.privateApertureBase ∧
      (applyWrite s w).scratch.privateApertureLimit = s.scratch.privateApertureLimit := by
  cases w with
  | bits x mask v => cases x <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | error e => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | clearError => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `applyWrite` keeps the CU view. -/
theorem cu_applyWrite (s : WaveState c) (w : Write) : (applyWrite s w).cu = s.cu := by
  cases w with
  | bits x mask v => cases x <;> rfl
  | error e => rfl
  | clearError => rfl

/-- `applyWrites` keeps the CU view. -/
theorem cu_applyWrites (s : WaveState c) (ws : List Write) : (applyWrites s ws).cu = s.cu := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih => rw [applyWrites_cons, ih, cu_applyWrite]

/-- `applyWrites` keeps the trap state, the write mask, the LDS window, the identity, the wait
counters, the run state, the later-target registers and the apertures. -/
theorem applyWrites_frame (s : WaveState c) (ws : List Write) :
    (applyWrites s ws).trap = s.trap ∧ (applyWrites s ws).vgprWriteMask = s.vgprWriteMask ∧
      (applyWrites s ws).lds = s.lds ∧ (applyWrites s ws).ident = s.ident ∧
      (applyWrites s ws).wait = s.wait ∧ (applyWrites s ws).run = s.run ∧
      (applyWrites s ws).ext = s.ext ∧
      (applyWrites s ws).scratch.sharedApertureBase = s.scratch.sharedApertureBase ∧
      (applyWrites s ws).scratch.sharedApertureLimit = s.scratch.sharedApertureLimit ∧
      (applyWrites s ws).scratch.privateApertureBase = s.scratch.privateApertureBase ∧
      (applyWrites s ws).scratch.privateApertureLimit = s.scratch.privateApertureLimit := by
  induction ws generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons w ws ih =>
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := applyWrite_frame s w
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := ih (applyWrite s w)
    simp only [applyWrites_cons]
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
      b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11⟩

theorem readLoc_applyWrite {s : WaveState c} {w : Write} {y : Loc} (h : y ∉ w.locs) :
    readLoc (applyWrite s w) y = readLoc s y := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h8, h9, h10, h11⟩ := applyWrite_frame s w
  have hcu := cu_applyWrite s w
  cases y with
  | cell x => simp only [readLoc_cell, readCell_applyWrite h]
  | trapField f => cases f <;> simp [readLoc, h1]
  | cu f => cases f <;> simp [readLoc, hcu]
  | _ => simp [readLoc, h1, h2, h3, h4, h5, h6, h8, h9, h10, h11]

/-- `applyWrites` leaves every location outside the write set alone. -/
theorem readLoc_applyWrites {s : WaveState c} {ws : List Write} {y : Loc}
    (h : y ∉ writeSet ws) : readLoc (applyWrites s ws) y = readLoc s y := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    simp only [writeSet_cons, List.mem_append, not_or] at h
    rw [applyWrites_cons, ih h.2, readLoc_applyWrite h.1]

/-! ## One execution model -/

namespace Prog

variable {α : Type}

/-- Native-order execution equals snapshot execution followed by `applyWrites`, when no read
sees a write of the program (and the state agrees with the snapshot outside the locations
written before). -/
theorem execFull_eq_snap_aux (p : Prog α) (s0 : WaveState c) :
    ∀ (s : WaveState c) (W : List Loc), (∀ y, y ∉ W → readLoc s y = readLoc s0 y) →
      p.NoRaw (readLoc s0) W →
      p.execFull s = (applyWrites s (p.snap (readLoc s0)).1, (p.snap (readLoc s0)).2) := by
  induction p with
  | done a => intro s W _ _; rfl
  | get x k ih =>
    intro s W hs h
    simp only [NoRaw] at h
    simp only [execFull, snap, hs x h.1]
    exact ih _ s W hs h.2
  | put w k ih =>
    intro s W hs h
    simp only [NoRaw] at h
    simp only [execFull, snap, applyWrites_cons]
    refine ih (applyWrite s w) (W ++ w.locs) (fun y hy => ?_) h
    simp only [List.mem_append, not_or] at hy
    rw [readLoc_applyWrite hy.2, hs y hy.1]

/-- The snapshot rule: a native-order program none of whose reads observes its own writes runs
as "read the pre-state, then apply the writes in order". -/
theorem execFull_eq_snap (p : Prog α) (s : WaveState c) (h : p.NoRaw (readLoc s) []) :
    p.execFull s = (applyWrites s (p.snap (readLoc s)).1, (p.snap (readLoc s)).2) :=
  execFull_eq_snap_aux p s s [] (fun _ _ => rfl) h

theorem puts_noRaw (g : Loc → BitVec 64) (ws : List Write) (W : List Loc) :
    (ws.foldr (fun w k => Prog.put w k) (Prog.done ())).NoRaw g W := by
  induction ws generalizing W with
  | nil => trivial
  | cons w ws ih => exact ih _

theorem puts_snap (g : Loc → BitVec 64) (ws : List Write) :
    (ws.foldr (fun w k => Prog.put w k) (Prog.done ())).snap g = (ws, ()) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [List.foldr_cons, snap, ih]

theorem ofEff_noRaw (g : Loc → BitVec 64) (p : Eff) : (ofEff p).NoRaw g [] := by
  induction p with
  | pure ws => exact puts_noRaw g ws []
  | get x k ih => exact ⟨List.not_mem_nil, ih (g x)⟩

theorem ofEff_snap (g : Loc → BitVec 64) (p : Eff) : (ofEff p).snap g = (p.run g, ()) := by
  induction p with
  | pure ws => exact puts_snap g ws
  | get x k ih => exact ih (g x)

/-- An effect program run in native order (all reads, then all writes) is `exec`. -/
theorem execFull_ofEff (p : Eff) (s : WaveState c) : (ofEff p).execFull s = (exec p s, ()) := by
  rw [execFull_eq_snap _ s (ofEff_noRaw _ p), ofEff_snap]
  rfl

end Prog

/-- Full-state execution factors through the slice: project, run on the slice, apply. -/
theorem exec_eq_slice (p : Eff) (s : WaveState c) :
    exec p s = applyWrites s (execSlice p (project s p)) := by
  simp only [exec, execSlice, run_project]

/-! ## Lane writes -/

/-- Every location a write touches is lane `lane` of some VGPR, and that lane is in the VGPR
write mask of the valuation `g`. -/
def LaneW (c : WaveConfig) (g : Loc → BitVec 64) (lane : Nat) (w : Write) : Prop :=
  ∀ x ∈ w.locs, ∃ r, x = .cell (.vgpr r lane) ∧
    (g .vgprWriteMask &&& c.laneMask).getLsbD lane = true

@[simp] theorem vgprWriteMaskP_run (g : Loc → BitVec 64) :
    (vgprWriteMaskP c).run g = g .vgprWriteMask &&& c.laneMask := by
  simp [vgprWriteMaskP]

theorem LaneW.error (g : Loc → BitVec 64) (lane : Nat) (e : ExecError) :
    LaneW c g lane (.error e) := by
  intro x hx; simp [Write.locs] at hx

theorem writeVgprP_lane (g : Loc → BitVec 64) (reg lane : Nat) (v : BitVec 32) :
    ∀ w ∈ (writeVgprP c reg lane v).run g, LaneW c g lane w := by
  intro w hw x hx
  simp only [writeVgprP, Rd.run_bind, vgprWriteMaskP_run, Rd.run_pure'] at hw
  split at hw
  · rename_i hc
    simp only [List.mem_singleton] at hw
    subst hw
    simp only [Write.word, Write.locs, List.mem_singleton] at hx
    simp only [Bool.and_eq_true] at hc
    exact ⟨reg, hx, hc.1⟩
  · simp at hw

theorem writeLaneExecP_lane (g : Loc → BitVec 64) (o : Opnd) (lane : Nat) (v : BitVec 32) :
    ∀ w ∈ (writeLaneExecP c o lane v).run g, LaneW c g lane w := by
  intro w hw
  simp only [writeLaneExecP] at hw
  split at hw
  · simp at hw
  · split at hw
    · simp only [Rd.run_bind] at hw
      exact writeVgprP_lane g _ lane v w hw
    · simp only [Rd.run_pure', List.mem_singleton] at hw
      subst hw; exact LaneW.error g lane _

theorem writeLaneMaskedP_lane (g : Loc → BitVec 64) (o : Opnd) (lane : Nat) (v : BitVec 32)
    (bm : BitVec 4) : ∀ w ∈ (writeLaneMaskedP c o lane v bm).run g, LaneW c g lane w := by
  intro w hw x hx
  simp only [writeLaneMaskedP, Rd.run_bind] at hw
  split at hw
  · simp at hw
  · rename_i b _
    split at hw
    · simp at hw
    · simp only [Rd.run_bind, vgprWriteMaskP_run, Rd.run_pure'] at hw
      split at hw
      · rename_i hc
        simp only [List.mem_singleton] at hw
        subst hw
        simp only [Write.locs, List.mem_singleton] at hx
        exact ⟨b, hx, hc⟩
      · simp at hw

theorem writeLane32P_lane (g : Loc → BitVec 64) (o : Opnd) (lane : Nat) (v : BitVec 32) :
    ∀ w ∈ (writeLane32P c o lane v).run g, LaneW c g lane w := by
  intro w hw
  simp only [writeLane32P] at hw
  split at hw
  · exact writeLaneMaskedP_lane g o lane v _ w hw
  · simp only [Rd.run_bind] at hw
    split at hw
    · split at hw
      · simp at hw
      · simp only [Rd.run_bind, vgprWriteMaskP_run] at hw
        split at hw
        · simp at hw
        · exact writeLaneExecP_lane g o lane v w hw
    · exact writeLaneExecP_lane g o lane v w hw

theorem writeLanesAux_lane (g : Loc → BitVec 64) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) : ∀ (ls : List Nat),
      ∀ w ∈ (writeLanesAux c o lanes vals ls).run g, ∀ x ∈ w.locs,
        ∃ l ∈ ls, lanes.getLsbD l = true ∧
          ∃ r, x = .cell (.vgpr r l) ∧ (g .vgprWriteMask &&& c.laneMask).getLsbD l = true
  | [] => by intro w hw; simp [writeLanesAux] at hw
  | l :: ls => by
    intro w hw x hx
    simp only [writeLanesAux] at hw
    split at hw
    · rename_i hl
      simp only [Rd.run_bind, Rd.run_pure', List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨r, hr, hm⟩ := writeLane32P_lane g o l (vals l) w hw x hx
        exact ⟨l, List.mem_cons.2 (Or.inl rfl), hl, r, hr, hm⟩
      · obtain ⟨l', hl', h1, h2⟩ := writeLanesAux_lane g o lanes vals ls w hw x hx
        exact ⟨l', List.mem_cons.2 (Or.inr hl'), h1, h2⟩
    · simp only [Rd.run_bind, Rd.run_pure', List.nil_append] at hw
      obtain ⟨l', hl', h1, h2⟩ := writeLanesAux_lane g o lanes vals ls w hw x hx
      exact ⟨l', List.mem_cons.2 (Or.inr hl'), h1, h2⟩

/-- Masked lane writes leave inactive lanes unchanged: a lane outside the lane mask (EXEC) or
outside the VGPR write mask keeps its value in every VGPR. -/
theorem writeLanes32_inactive (s : WaveState c) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) {l : Nat}
    (hl : ¬ (lanes.getLsbD l = true ∧ s.vgprWriteMaskView.getLsbD l = true)) (r : Nat) :
    (writeLanes32 s o lanes vals).readCell (.vgpr r l) = s.readCell (.vgpr r l) := by
  apply readCell_applyWrites
  intro hm
  simp only [writeSet, List.mem_flatMap] at hm
  obtain ⟨w, hw, hx⟩ := hm
  obtain ⟨l', -, h1, r', hr, h2⟩ := writeLanesAux_lane (readLoc s) o lanes vals _ w hw _ hx
  simp only [Loc.cell.injEq, Cell.vgpr.injEq] at hr
  obtain ⟨-, rfl⟩ := hr
  exact hl ⟨h1, h2⟩

/-! ## Guards -/

/-- A discarded VALU result: the instruction only clears the execution error. -/
theorem exec_lockedP_discard {s : WaveState c} {isValu isSalu : Bool} {dsts : List Opnd}
    (body : Eff) (h : (discardsValuResultP c isValu dsts).run (readLoc s) = true) :
    exec (lockedP c isValu isSalu dsts body) s = s.clearExecError := by
  simp [exec, lockedP, h, applyWrite]

@[simp] theorem sccP_run (s : WaveState c) : sccP.run (readLoc s) = s.readScc := by
  simp [sccP, readScc]; rfl

theorem readScc_applyWrite_writeScc (t : WaveState c) (b : Bool) :
    (applyWrite t (.bits .status (bitMask 0) (if b then 1 else 0))).readScc = b := by
  simp only [applyWrite, readScc, bitMask_zero]
  show ((t.readCell .status &&& ~~~1#32) ||| ((if b then 1#32 else 0#32) &&& 1#32)).getLsbD 0 = b
  cases b <;> simp

/-- A SALU instruction with a protected TTMP destination keeps SCC. -/
theorem readScc_exec_lockedP_preserve {s : WaveState c} {isValu isSalu : Bool}
    {dsts : List Opnd} (body : Eff)
    (hd : (discardsValuResultP c isValu dsts).run (readLoc s) = false)
    (hp : (preserveSccP isSalu dsts).run (readLoc s) = true) :
    (exec (lockedP c isValu isSalu dsts body) s).readScc = s.readScc := by
  simp only [exec, lockedP, Rd.run_bind, hd, hp, sccP_run, Rd.run_pure', Bool.false_eq_true,
    ↓reduceIte, writeSccW]
  rw [applyWrites_append, applyWrites_cons, applyWrites_nil]
  exact readScc_applyWrite_writeScc _ _

/-! ## Agreement with the state layer -/

theorem execRawP_run (s : WaveState c) : execRawP.run (readLoc s) = s.execRaw := by
  simp [execRawP, readCell, execRaw]

theorem vccRawP_run (s : WaveState c) : (vccRawP c).run (readLoc s) = s.vccRaw := by
  simp [vccRawP, vccRaw]

theorem flatScratchP_run (s : WaveState c) : (flatScratchP c).run (readLoc s) = s.flatScratch := by
  simp [flatScratchP, flatScratch]

theorem shaderCanWriteTtmpP_run (s : WaveState c) :
    shaderCanWriteTtmpP.run (readLoc s) = s.shaderCanWriteTtmp := by
  simp [shaderCanWriteTtmpP, shaderCanWriteTtmp]; rfl

theorem shaderCanAccessTtmpP_run (s : WaveState c) :
    (shaderCanAccessTtmpP c).run (readLoc s) = s.shaderCanAccessTtmp := by
  simp [shaderCanAccessTtmpP, shaderCanAccessTtmp]; rfl

theorem vgprWriteMaskP_run_state (s : WaveState c) :
    (vgprWriteMaskP c).run (readLoc s) = s.vgprWriteMaskView := rfl

/-- The GPR-index read program is `WaveState.applyGprIdx`. -/
theorem applyGprIdxP_run (s : WaveState c) (off : Nat) (role : VgprMsbRole) :
    (applyGprIdxP c off role).run (readLoc s) = s.applyGprIdx off role := by
  simp only [applyGprIdxP, applyGprIdx, gprIdxEn, gprIdxMode, gprIdxOffset]
  split <;> simp [readCell]

theorem applyWrites_writeSccW (s : WaveState c) (b : Bool) :
    applyWrites s (writeSccW b) = s.writeScc b := by
  simp only [writeSccW, applyWrites_cons, applyWrites_nil, applyWrite, writeScc, setStatusRaw]
  congr 1
  apply BitVec.eq_of_getElem_eq
  intro i hi
  have hm : (bitMask 0)[i] = decide (i = 0) := by
    have h := getLsbD_fieldMask32 0 1 i
    rw [BitVec.getLsbD_eq_getElem hi] at h
    show (fieldMask32 0 1)[i] = _
    rw [h]
    by_cases h0 : i = 0 <;> simp [h0, hi] <;> omega
  cases b <;> by_cases h0 : i = 0 <;>
    simp only [readCell, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not, hm,
      ↓reduceIte, Bool.false_eq_true] <;>
    simp [h0]

theorem applyWrites_setM0W (s : WaveState c) (v : BitVec 32) :
    applyWrites s (setM0W v) = s.setM0 v := by
  simp only [setM0W, applyWrites_cons, applyWrites_nil, applyWrite_word]; rfl

theorem applyWrites_setVccRawW (s : WaveState c) (v : BitVec 64) :
    applyWrites s (setVccRawW c v) = s.setVccRaw v := by
  simp only [setVccRawW, applyWrites_cons, applyWrites_nil, applyWrite_word]; rfl

theorem applyWrites_setFlatScratchW (s : WaveState c) (v : BitVec 64) :
    applyWrites s (setFlatScratchW c v) = s.setFlatScratch v := by
  simp only [setFlatScratchW, applyWrites_cons, applyWrites_nil, applyWrite_word]; rfl

theorem applyWrites_writeExecW (s : WaveState c) (v : BitVec 64) :
    applyWrites s (writeExecW v) = s.writeExec v := by
  simp only [writeExecW, applyWrites_cons, applyWrites_nil, applyWrite_word, writeCell, writeExec,
    setHi_setLo]

theorem lo32_maskedUpdate (x v m : BitVec 64) :
    lo32 (maskedUpdate x v m) = (lo32 x &&& ~~~lo32 m) ||| (lo32 v &&& lo32 m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h64 : i < 64 := by omega
  simp only [maskedUpdate, getLsbD_lo32, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, hi, h64, decide_true, Bool.true_and]

theorem hi32_maskedUpdate (x v m : BitVec 64) :
    hi32 (maskedUpdate x v m) = (hi32 x &&& ~~~hi32 m) ||| (hi32 v &&& hi32 m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h64 : 32 + i < 64 := by omega
  simp only [maskedUpdate, getLsbD_hi32, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, hi, h64, decide_true, Bool.true_and]

theorem writeCell_execLo_execHi (s : WaveState c) (a b : BitVec 32) :
    (s.writeCell .execLo a).writeCell .execHi b = s.writeExec (pack b a) := by
  show { s with exec := setHi (setLo s.exec a) b } = { s with exec := pack b a }
  rw [setHi_eq, setLo_eq, lo32_pack]

theorem applyWrites_setExecW (s : WaveState c) (v : BitVec 64) :
    applyWrites s (setExecW c v) = s.setExec v := by
  simp only [setExecW, applyWrites_cons, applyWrites_nil, applyWrite]
  rw [readCell_writeCell_ne _ (by decide : Cell.execLo ≠ .execHi), writeCell_execLo_execHi]
  have h : pack ((s.readCell .execHi &&& ~~~hi32 c.laneMask) ||| (hi32 v &&& hi32 c.laneMask))
      ((s.readCell .execLo &&& ~~~lo32 c.laneMask) ||| (lo32 v &&& lo32 c.laneMask)) =
      maskedUpdate s.exec v c.laneMask := by
    rw [← pack_hi_lo (maskedUpdate s.exec v c.laneMask), lo32_maskedUpdate, hi32_maskedUpdate]
    rfl
  rw [h]
  rfl

theorem applyWrites_setVccW (s : WaveState c) (v : BitVec 64) :
    applyWrites s (setVccW c v) = s.setVcc v := by
  cases hw : c.waveSize with
  | w64 => simp only [setVccW, setVcc, hw]; exact applyWrites_setVccRawW s v
  | w32 =>
    simp only [setVccW, setVcc, hw, setVccRaw, applyWrites_cons, applyWrites_nil, applyWrite,
      readCell_writeCell_ne _ (WaveConfig.vccCell_lo_ne_hi c), vccRaw, lo32_maskedUpdate,
      hi32_maskedUpdate, lo32_pack, hi32_pack]

end RjIsa.Operand
