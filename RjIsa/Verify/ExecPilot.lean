-- SPDX-License-Identifier: MIT
import RjIsa.Step
import RjIsa.Verify.Operand

/-!
# Lemmas about the pilot bodies (`docs/pilot.md`)

* One execution model: a body that does not end in a gap runs as its effect program
  (`runBody_ok`), so full-state execution factors through the slice (`runBody_eq_slice`,
  instantiating `exec_eq_slice`); at the callback boundary, for every covered class
  (`executeInstruction_eq_slice`).
* Operand reads write nothing (`readScalar32P_locs`, `vectorInput32P_locs`, ...).
* Frames: `execute_unary32` and `v_mov_b32` write only VGPR words of EXEC lanes in the VGPR
  write mask (`executeUnary32_frame`, `vMovB32Vop1_frame`); `execute_float_binary32` and both
  `v_add_f32` forms write only VGPR words of `EXEC & vgpr_write_mask` lanes and TRAPSTS
  (`executeFloatBinary32_frame`, `vAddF32Vop2_frame`, `vAddF32Vop3_frame`); `s_add_u32` writes
  only its destination and STATUS (`sAddU32Sop2_frame`); `execute_instruction_locked` adds at
  most STATUS (`lockedX_frame`).
* Inactive lanes: for the three VALU forms at the callback boundary, a lane outside
  `EXEC & vgpr_write_mask` keeps its value in every VGPR (`vMovB32Vop1_inactive`,
  `vAddF32Vop2_inactive`, `vAddF32Vop3_inactive`).
* `s_add_u32`: the destination receives `a + b` and SCC the carry-out `BitVec.uaddOverflow a b`
  (`addCoU32_spec`, `sAddU32Sop2_spec`).
* `v_mov_b32`: without modifiers, the destination is written over EXEC with the source value of
  each lane (`moveWave64_plain`, `vMovB32Vop1_copies`).
-/

namespace RjIsa.Exec

open RjIsa.Operand

variable {c : WaveConfig}

/-! ## Bodies over `Rd` -/

@[simp] theorem run_liftRd {α : Type} (g : Loc → BitVec 64) (p : Rd α) :
    (ExceptT.run (liftRd p)).run g = .ok (p.run g) := by
  simp [liftRd, ExceptT.lift, ExceptT.run, ExceptT.mk]

@[simp] theorem run_pureX {α : Type} (g : Loc → BitVec 64) (a : α) :
    (ExceptT.run (pure a : BodyM α)).run g = .ok a := rfl

@[simp] theorem run_gap {α : Type} (g : Loc → BitVec 64) (r : String) :
    (ExceptT.run (gap r : BodyM α)).run g = .error { reason := r } := rfl

@[simp] theorem run_bindX {α β : Type} (g : Loc → BitVec 64) (x : BodyM α) (f : α → BodyM β) :
    (ExceptT.run (x >>= f)).run g =
      match (ExceptT.run x).run g with
      | .ok a => (ExceptT.run (f a)).run g
      | .error e => .error e := by
  show (ExceptT.run x >>= _).run g = _
  rw [Rd.run_bind]
  cases (ExceptT.run x).run g <;> rfl

/-- The effect program of a body on a valuation. -/
theorem eff_run (b : Body) (g : Loc → BitVec 64) :
    b.eff.run g = match (ExceptT.run b).run g with
      | .ok r => r.writes
      | .error _ => [] := by
  rw [Body.eff, Rd.run_map]
  cases (ExceptT.run b).run g <;> rfl

/-- A body that ends in a result runs as its effect program. -/
theorem runBody_ok {b : Body} {s : WaveState c} {r : Result}
    (h : (ExceptT.run b).run (readLoc s) = .ok r) : runBody b s = .ok (exec b.eff s, r) := by
  simp only [runBody, h, exec, eff_run]

/-- Full-state execution of a body factors through its slice (`exec_eq_slice`). -/
theorem runBody_eq_slice {b : Body} {s : WaveState c} {r : Result}
    (h : (ExceptT.run b).run (readLoc s) = .ok r) :
    runBody b s = .ok (applyWrites s (execSlice b.eff (project s b.eff)), r) := by
  rw [runBody_ok h, exec_eq_slice]

/-- The result (or gap) of a body depends only on its slice. -/
theorem body_run_project (b : Body) (s : WaveState c) :
    (ExceptT.run b).run (project s (ExceptT.run b)).get = (ExceptT.run b).run (readLoc s) :=
  run_project s _

/-! ## Reads write no location

Every operand read returns its value with error reports only (`noW`, `invalidEncoding`). -/

theorem writeSet_eq_nil {ws : List Write} : writeSet ws = [] ↔ ∀ w ∈ ws, w.locs = [] := by
  simp [writeSet, List.flatMap_eq_nil_iff]

@[simp] theorem noW_run {α : Type} (g : Loc → BitVec 64) (p : Rd α) :
    (noW p).run g = (p.run g, []) := by
  simp [noW]

theorem run_ite {α : Type} (g : Loc → BitVec 64) (p : Prop) [Decidable p] (a b : Rd α) :
    (if p then a else b).run g = if p then a.run g else b.run g := by
  by_cases h : p <;> simp [h]

theorem snd_ite {α β : Type} (p : Prop) [Decidable p] (a b : α × β) :
    (if p then a else b).2 = if p then a.2 else b.2 := by
  by_cases h : p <;> simp [h]

theorem writeSet_ite (p : Prop) [Decidable p] (a b : List Write) :
    writeSet (if p then a else b) = if p then writeSet a else writeSet b := by
  by_cases h : p <;> simp [h]

@[simp] theorem writeSet_nil : writeSet [] = [] := rfl

@[simp] theorem writeSet_error (e : ExecError) : writeSet [.error e] = [] := rfl

@[simp] theorem writeSet_append (a b : List Write) : writeSet (a ++ b) = writeSet a ++ writeSet b := by
  simp [writeSet]

@[simp] theorem writeSet_cons (w : Write) (ws : List Write) :
    writeSet (w :: ws) = w.locs ++ writeSet ws := by
  simp [writeSet]

theorem runX_ite {α : Type} (g : Loc → BitVec 64) (p : Prop) [Decidable p] (a b : BodyM α) :
    (ExceptT.run (if p then a else b)).run g =
      if p then (ExceptT.run a).run g else (ExceptT.run b).run g := by
  by_cases h : p <;> simp [h]

/-! ## Diagnostics around a body (`Glue.Diag`) -/

/-- `Diag.addEvents` changes only the events of the body's result. -/
theorem run_addEvents (g : Loc → BitVec 64) (es : List Event) (b : Body) :
    (ExceptT.run (Glue.Diag.addEvents es b)).run g =
      match (ExceptT.run b).run g with
      | .ok r => .ok { r with events := es ++ r.events }
      | .error e => .error e := by
  unfold Glue.Diag.addEvents
  rw [run_bindX]
  cases (ExceptT.run b).run g <;> rfl

/-- `Diag.withEvents` changes only the events of the body's result. -/
theorem run_withEvents (g : Loc → BitVec 64) (pre : Rd (List Event))
    (post : Result → Rd (List Event)) (b : Body) :
    (ExceptT.run (Glue.Diag.withEvents pre post b)).run g =
      match (ExceptT.run b).run g with
      | .ok r => .ok { r with events := pre.run g ++ r.events ++
          (if failed r.writes then (pure [] : Rd (List Event)) else post r).run g }
      | .error e => .error e := by
  unfold Glue.Diag.withEvents
  rw [run_bindX, run_liftRd]
  dsimp only
  rw [run_bindX]
  cases (ExceptT.run b).run g with
  | error e => rfl
  | ok r =>
    dsimp only
    rw [run_bindX, run_liftRd]
    rfl

/-- A result of `Diag.addEvents es b` is a result of `b` with other events. -/
theorem addEvents_ok {g : Loc → BitVec 64} {es : List Event} {b : Body} {r : Result}
    (h : (ExceptT.run (Glue.Diag.addEvents es b)).run g = .ok r) :
    ∃ r0, (ExceptT.run b).run g = .ok r0 ∧ r = { r0 with events := es ++ r0.events } := by
  rw [run_addEvents] at h
  split at h
  · rename_i r0 h0
    exact ⟨r0, h0, (Except.ok.inj h).symm⟩
  · cases h

/-- A result of `Diag.withEvents pre post b` is a result of `b` with other events. -/
theorem withEvents_ok {g : Loc → BitVec 64} {pre : Rd (List Event)}
    {post : Result → Rd (List Event)} {b : Body} {r : Result}
    (h : (ExceptT.run (Glue.Diag.withEvents pre post b)).run g = .ok r) :
    ∃ r0, (ExceptT.run b).run g = .ok r0 ∧ ∃ es, r = { r0 with events := es } := by
  rw [run_withEvents] at h
  split at h
  · rename_i r0 h0
    exact ⟨r0, h0, _, (Except.ok.inj h).symm⟩
  · cases h

/-- The writes of `Diag.addEvents es b` are those of `b`. -/
theorem addEvents_writes {g : Loc → BitVec 64} {es : List Event} {b : Body} {r : Result}
    (h : (ExceptT.run (Glue.Diag.addEvents es b)).run g = .ok r) :
    ∃ r0, (ExceptT.run b).run g = .ok r0 ∧ r.writes = r0.writes := by
  obtain ⟨r0, h0, rfl⟩ := addEvents_ok h
  exact ⟨r0, h0, rfl⟩

/-- The writes of `Diag.withEvents pre post b` are those of `b`. -/
theorem withEvents_writes {g : Loc → BitVec 64} {pre : Rd (List Event)}
    {post : Result → Rd (List Event)} {b : Body} {r : Result}
    (h : (ExceptT.run (Glue.Diag.withEvents pre post b)).run g = .ok r) :
    ∃ r0, (ExceptT.run b).run g = .ok r0 ∧ r.writes = r0.writes := by
  obtain ⟨r0, h0, es, rfl⟩ := withEvents_ok h
  exact ⟨r0, h0, rfl⟩

/-- The writes of `Diag.withEventsIf c ops pre post b` are those of `b`. -/
theorem withEventsIf_writes {c : WaveConfig} {ops : List Opnd} {g : Loc → BitVec 64}
    {pre : Rd (List Event)} {post : Result → Rd (List Event)} {b : Body} {r : Result}
    (h : (ExceptT.run (Glue.Diag.withEventsIf c ops pre post b)).run g = .ok r) :
    ∃ r0, (ExceptT.run b).run g = .ok r0 ∧ r.writes = r0.writes := by
  unfold Glue.Diag.withEventsIf at h
  cases hb : ops.any (fun o => scalarPairCrossesRegion c o.ev)
  · simp only [hb, Bool.cond_false] at h
    exact ⟨r, h, rfl⟩
  · simp only [hb, Bool.cond_true] at h
    exact withEvents_writes h

theorem resolveSrcScalarP_locs (c : WaveConfig) (ev m0 : Nat) (g : Loc → BitVec 64) :
    writeSet ((resolveSrcScalarP c ev m0).run g).2 = [] := by
  unfold resolveSrcScalarP
  dsimp only
  simp only [run_ite, snd_ite, writeSet_ite, noW_run, invalidEncoding, Rd.run_pure',
    writeSet_nil, writeSet_error, ite_self]

theorem readScalarExecP_locs (c : WaveConfig) (o : Opnd) (g : Loc → BitVec 64) :
    writeSet ((readScalarExecP c o).run g).2 = [] := by
  unfold readScalarExecP
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact resolveSrcScalarP_locs c o.ev _ g

theorem readLaneExecP_locs (c : WaveConfig) (o : Opnd) (lane : Nat) (g : Loc → BitVec 64) :
    writeSet ((readLaneExecP c o lane).run g).2 = [] := by
  unfold readLaneExecP
  split
  · rfl
  · split
    · rfl
    · split
      · simp
      · split
        · rfl
        · split
          · unfold resolveSrcScalar16P
            split
            · rfl
            · exact resolveSrcScalarP_locs c o.ev _ g
          · exact resolveSrcScalarP_locs c o.ev _ g

theorem readScalar32P_locs (c : WaveConfig) (o : Opnd) (g : Loc → BitVec 64) :
    writeSet ((readScalar32P c o).run g).2 = [] := by
  unfold readScalar32P
  split
  · simp only [Rd.run_bind]
    split
    · split
      · simp
      · split
        · simp
        · exact readScalarExecP_locs c o g
    · exact readScalarExecP_locs c o g
  · exact readScalarExecP_locs c o g

theorem readLane32P_locs (c : WaveConfig) (o : Opnd) (lane : Nat) (g : Loc → BitVec 64) :
    writeSet ((readLane32P c o lane).run g).2 = [] := by
  unfold readLane32P
  simp only [Rd.run_bind]
  split
  · split
    · simp
    · split
      · simp
      · exact readLaneExecP_locs c o lane g
  · exact readLaneExecP_locs c o lane g

theorem readLanesP_locs (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (g : Loc → BitVec 64) :
    ∀ ls, writeSet ((Glue.readLanesP c o lanes ls).run g).2 = []
  | [] => rfl
  | l :: ls => by
    simp only [Glue.readLanesP, Rd.run_bind, Rd.run_pure', run_ite, snd_ite, writeSet_ite,
      writeSet_append, List.nil_append, readLanesP_locs c o lanes g ls, List.append_nil,
      readLane32P_locs, ite_self]

theorem vectorInput32P_locs (c : WaveConfig) (o : Opnd) (exec : BitVec 64) (g : Loc → BitVec 64) :
    writeSet ((Glue.vectorInput32P c o exec).run g).2 = [] := by
  unfold Glue.vectorInput32P
  split
  · rfl
  · exact readLanesP_locs c o exec g _

/-! ## Frames -/

/-- A VGPR word of a lane in both the lane mask and the VGPR write mask of `g`. -/
def LaneCell (c : WaveConfig) (g : Loc → BitVec 64) (lanes : BitVec 64) (x : Loc) : Prop :=
  ∃ r l, x = .cell (.vgpr r l) ∧ lanes.getLsbD l = true ∧
    (g .vgprWriteMask &&& c.laneMask).getLsbD l = true

theorem writeLanes32P_frame (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 32)
    (g : Loc → BitVec 64) : ∀ x ∈ writeSet ((writeLanes32P c o lanes vals).run g), LaneCell c g lanes x := by
  intro x hx
  simp only [writeSet, List.mem_flatMap] at hx
  obtain ⟨w, hw, hxw⟩ := hx
  obtain ⟨l, -, h1, r, hr, h2⟩ := writeLanesAux_lane g o lanes vals _ w hw x hxw
  exact ⟨r, l, hr, h1, h2⟩

/-- `execute_unary32` writes only VGPR words of EXEC lanes in the VGPR write mask. -/
theorem executeUnary32_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst src : Opnd) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.executeUnary32 c name m flags mods dst src)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  simp only [Glue.executeUnary32, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
  · split at hr
    · simp only [Except.ok.injEq] at hr; subst hr
      rw [vectorInput32P_locs] at hx; simp at hx
    · split at hr
      · rename_i out? _
        cases out? with
        | none =>
          simp only [run_pureX, Except.ok.injEq] at hr; subst hr
          simp [vectorInput32P_locs, Write.locs] at hx
        | some out =>
          simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr; subst hr
          simp only [writeSet_append, vectorInput32P_locs, List.nil_append] at hx
          exact writeLanes32P_frame c dst _ _ g x hx
      · cases hr

/-- `execute_float_binary32` writes only VGPR words of lanes of `lanes (EXEC & vgpr_write_mask)`
in the VGPR write mask, and TRAPSTS. -/
theorem executeFloatBinary32_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst lhs rhs : Opnd) (rdna3 : Bool) (lanes : BitVec 64 → BitVec 64)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.executeFloatBinary32 c name m flags mods dst lhs rhs rdna3 lanes)).run g
      = .ok r) :
    ∀ x ∈ writeSet r.writes,
      LaneCell c g (lanes ((execMaskP c).run g &&& (vgprWriteMaskP c).run g)) x ∨
        x = .cell .trapsts := by
  simp only [Glue.executeFloatBinary32, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
  · split at hr
    · simp only [Except.ok.injEq] at hr; subst hr
      simp [vectorInput32P_locs] at hx
    · split at hr
      · rename_i out? _
        cases out? with
        | none =>
          simp only [run_pureX, Except.ok.injEq] at hr; subst hr
          simp [vectorInput32P_locs, Write.locs] at hx
        | some out =>
          simp only [run_bindX, run_liftRd, runX_ite, run_pureX] at hr
          split at hr
          · simp only [Except.ok.injEq] at hr; subst hr
            simp only [writeSet_append, vectorInput32P_locs, List.nil_append] at hx
            exact .inl (writeLanes32P_frame c dst _ _ g x hx)
          · simp only [Except.ok.injEq] at hr; subst hr
            simp only [writeSet_append, vectorInput32P_locs, List.nil_append, List.mem_append] at hx
            rcases hx with hx | hx
            · exact .inl (writeLanes32P_frame c dst _ _ g x hx)
            · split at hx
              · simp at hx
              · simp [Write.locs] at hx; exact .inr hx
      · cases hr

/-! ## The pilot forms -/

open RjIsa.Exec.Hand.Cdna4 in
/-- `v_mov_b32` (VOP1) writes only VGPR words of EXEC lanes in the VGPR write mask. -/
theorem vMovB32Vop1_frame (c : WaveConfig) (src0Field : Nat) (vdst src0 : Opnd)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (vMovB32Vop1 c src0Field vdst src0)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold vMovB32Vop1 Glue.executeMove32 at hr
  split at hr
  · cases hr
  · exact executeUnary32_frame c _ _ _ _ vdst src0 g r hr

open RjIsa.Exec.Hand.Cdna4 in
/-- `v_add_f32` (VOP2) writes only VGPR words of lanes in EXEC and the VGPR write mask, and
TRAPSTS. -/
theorem vAddF32Vop2_frame (c : WaveConfig) (src0Field : Nat) (vdst src0 vsrc1 : Opnd)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (vAddF32Vop2 c src0Field vdst src0 vsrc1)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes,
      LaneCell c g ((execMaskP c).run g &&& (vgprWriteMaskP c).run g) x ∨ x = .cell .trapsts := by
  unfold vAddF32Vop2 at hr
  simp only [run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · cases hr
  · split at hr
    · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
    · split at hr
      · simp only [Except.ok.injEq] at hr; subst hr; simp [Write.locs] at hx
      · exact executeFloatBinary32_frame c _ _ _ _ vdst src0 vsrc1 true id g r hr x hx

open RjIsa.Exec.Hand.Cdna4 in
/-- `v_add_f32` (VOP3) writes only VGPR words of lanes in EXEC and the VGPR write mask, and
TRAPSTS. -/
theorem vAddF32Vop3_frame (c : WaveConfig) (abs neg omod clamp : Nat) (vdst src0 src1 : Opnd)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (vAddF32Vop3 c abs neg omod clamp vdst src0 src1)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes,
      LaneCell c g ((execMaskP c).run g &&& (vgprWriteMaskP c).run g) x ∨ x = .cell .trapsts := by
  unfold vAddF32Vop3 at hr
  simp only [run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
  · split at hr
    · simp only [Except.ok.injEq] at hr; subst hr; simp [Write.locs] at hx
    · exact executeFloatBinary32_frame c _ _ _ _ vdst src0 src1 true id g r hr x hx

/-! ## The locked body and the callback boundary -/

/-- `execute_instruction_locked` adds at most an SCC (STATUS) write to its body's writes. -/
theorem lockedX_frame (c : WaveConfig) (isValu isSalu : Bool) (dsts : List Opnd) (body : Body)
    (g : Loc → BitVec 64) (P : Loc → Prop) (r : Result)
    (hb : ∀ r', (ExceptT.run body).run g = .ok r' → ∀ x ∈ writeSet r'.writes, P x)
    (h : (ExceptT.run (Step.lockedX c isValu isSalu dsts body)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, P x ∨ x = .cell .status := by
  simp only [Step.lockedX, run_bindX, run_liftRd, runX_ite, run_pureX] at h
  intro x hx
  split at h
  · simp only [Except.ok.injEq] at h; subst h; simp [Write.locs] at hx
  · split at h
    · rename_i r' hr'
      simp only [Except.ok.injEq] at h; subst h
      simp only [writeSet_cons, writeSet_append, List.mem_append, Write.locs,
        List.nil_append] at hx
      rcases hx with hx | hx
      · exact .inl (hb r' hr' x hx)
      · split at hx
        · simp [writeSccW, Write.locs] at hx; exact .inr hx
        · simp at hx
    · cases h

theorem runBody_ok_iff {b : Body} {s t : WaveState c} {r : Result} :
    runBody b s = .ok (t, r) ↔
      (ExceptT.run b).run (readLoc s) = .ok r ∧ t = applyWrites s r.writes := by
  unfold runBody
  split <;> rename_i h
  · simp only [h, Except.ok.injEq, Prod.mk.injEq]
    constructor <;> rintro ⟨rfl, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · simp [h]

theorem readCell_raiseAluCauses (t : WaveState c) (causes : BitVec 32) (x : Cell) :
    (Step.raiseAluCauses t causes).readCell x = t.readCell x := by
  cases x <;> rfl

/-- Cells outside a VALU frame keep their values. -/
theorem inactive_of_frame {s : WaveState c} {ws : List Write} (lanes : BitVec 64)
    (hf : ∀ x ∈ writeSet ws, (LaneCell c (readLoc s) lanes x ∨ x = .cell .trapsts) ∨
      x = .cell .status)
    {l : Nat} (hl : lanes.getLsbD l = false) (reg : Nat) :
    (applyWrites s ws).readCell (.vgpr reg l) = s.readCell (.vgpr reg l) := by
  apply readCell_applyWrites
  intro hm
  rcases hf _ hm with (⟨r', l', hx, h1, -⟩ | hx) | hx
  · simp only [Loc.cell.injEq, Cell.vgpr.injEq] at hx
    obtain ⟨-, rfl⟩ := hx
    rw [hl] at h1; cases h1
  · cases hx
  · cases hx

/-- The callback boundary through the slice: for every covered class, the post-state of
`executeInstruction` is the slice execution of the locked body (`exec_eq_slice`), with the
reported ALU causes raised and the events applied. -/
theorem executeInstruction_eq_slice {i : Decode.DecodedInst} {s t : WaveState c}
    {e : Effects} {al : List Allow} (h : Step.executeInstruction c i s = .done t e al) :
    ∃ (f : Cdna4.Form) (r : Result), Table.forms i.cls = some f ∧
      t = Step.afterBody (applyWrites s (execSlice (Step.lockedBody c f i).eff
        (project s (Step.lockedBody c f i).eff))) r := by
  unfold Step.executeInstruction at h
  split at h
  · cases h
  · rename_i f hf
    split at h
    · cases h
    · rename_i t' r hrun
      simp only [Outcome.done.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      obtain ⟨hr, -⟩ := runBody_ok_iff.1 hrun
      have := runBody_eq_slice hr
      rw [hrun, Except.ok.injEq, Prod.mk.injEq] at this
      exact ⟨f, r, hf, by rw [this.1]⟩

/-- A covered form whose class callback writes only VGPR words of lanes of `EXEC &
vgpr_write_mask` and TRAPSTS: at the callback boundary, a lane outside that mask keeps its value
in every VGPR. -/
theorem executeInstruction_inactive_of {table : Nat → Option Cdna4.Form}
    {i : Decode.DecodedInst} {s t : WaveState c}
    {e : Effects} {al : List Allow} {f : Cdna4.Form} (hf : table i.cls = some f)
    (hframe : ∀ r, (ExceptT.run (f.callback c i)).run (readLoc s) = .ok r →
      ∀ x ∈ writeSet r.writes,
        LaneCell c (readLoc s) ((execMaskP c).run (readLoc s) &&&
          (vgprWriteMaskP c).run (readLoc s)) x ∨ x = .cell .trapsts)
    (h : Step.executeInstruction c i s table = .done t e al) {l : Nat}
    (hl : ((execMaskP c).run (readLoc s) &&& (vgprWriteMaskP c).run (readLoc s)).getLsbD l = false)
    (reg : Nat) : t.readCell (.vgpr reg l) = s.readCell (.vgpr reg l) := by
  unfold Step.executeInstruction at h
  rw [hf] at h
  dsimp only at h
  split at h
  · cases h
  · rename_i t' r hrun
    simp only [Outcome.done.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    obtain ⟨hr, rfl⟩ := runBody_ok_iff.1 hrun
    rw [Step.afterBody, readCell_applyEvents, readCell_raiseAluCauses]
    exact inactive_of_frame _ (lockedX_frame c _ _ _ _ _ _ r hframe hr) hl reg

/-- `v_mov_b32` (VOP1, class 265) at the callback boundary: a lane outside `EXEC &
vgpr_write_mask` keeps its value in every VGPR. -/
theorem vMovB32Vop1_inactive {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} (hc : i.cls = 265)
    (h : Step.executeInstruction c i s Cdna4.forms = .done t e al)
    {l : Nat}
    (hl : ((execMaskP c).run (readLoc s) &&& (vgprWriteMaskP c).run (readLoc s)).getLsbD l = false)
    (reg : Nat) : t.readCell (.vgpr reg l) = s.readCell (.vgpr reg l) := by
  cases hfs : Cdna4.forms i.cls with
  | none => rw [hc] at hfs; cases hfs
  | some f =>
    refine executeInstruction_inactive_of hfs ?_ h hl reg
    rw [hc] at hfs
    simp only [Cdna4.forms, Cdna4.formsWith, Option.some.injEq] at hfs
    subst hfs
    intro r hr x hx
    simp only [Cdna4.Form.callback] at hr
    obtain ⟨r1, l1, h1, h2, h3⟩ := vMovB32Vop1_frame c _ _ _ _ r hr x hx
    refine .inl ⟨r1, l1, h1, ?_, h3⟩
    simp only [vgprWriteMaskP_run, BitVec.getLsbD_and] at h2 h3 ⊢
    simp only [h2, Bool.true_and]
    exact h3

/-- `v_add_f32` (VOP2, class 551) at the callback boundary: a lane outside `EXEC &
vgpr_write_mask` keeps its value in every VGPR. -/
theorem vAddF32Vop2_inactive {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} (hc : i.cls = 551)
    (h : Step.executeInstruction c i s Cdna4.forms = .done t e al)
    {l : Nat}
    (hl : ((execMaskP c).run (readLoc s) &&& (vgprWriteMaskP c).run (readLoc s)).getLsbD l = false)
    (reg : Nat) : t.readCell (.vgpr reg l) = s.readCell (.vgpr reg l) := by
  cases hfs : Cdna4.forms i.cls with
  | none => rw [hc] at hfs; cases hfs
  | some f =>
    refine executeInstruction_inactive_of hfs ?_ h hl reg
    rw [hc] at hfs
    simp only [Cdna4.forms, Cdna4.formsWith, Option.some.injEq] at hfs
    subst hfs
    intro r hr x hx
    simp only [Cdna4.Form.callback, Option.getD_none] at hr
    exact vAddF32Vop2_frame c _ _ _ _ _ r hr x hx

/-- `v_add_f32` (VOP3, class 805) at the callback boundary: a lane outside `EXEC &
vgpr_write_mask` keeps its value in every VGPR. -/
theorem vAddF32Vop3_inactive {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} (hc : i.cls = 805)
    (h : Step.executeInstruction c i s Cdna4.forms = .done t e al)
    {l : Nat}
    (hl : ((execMaskP c).run (readLoc s) &&& (vgprWriteMaskP c).run (readLoc s)).getLsbD l = false)
    (reg : Nat) : t.readCell (.vgpr reg l) = s.readCell (.vgpr reg l) := by
  cases hfs : Cdna4.forms i.cls with
  | none => rw [hc] at hfs; cases hfs
  | some f =>
    refine executeInstruction_inactive_of hfs ?_ h hl reg
    rw [hc] at hfs
    simp only [Cdna4.forms, Cdna4.formsWith, Option.some.injEq] at hfs
    subst hfs
    intro r hr x hx
    simp only [Cdna4.Form.callback] at hr
    exact vAddF32Vop3_frame c _ _ _ _ _ _ _ _ r hr x hx

/-! ## `s_add_u32` -/

/-- `addCoU32` is the wrapped sum and the unsigned carry-out (`BitVec.uaddOverflow`). -/
theorem addCoU32_spec (a b : BitVec 32) :
    RjArith.Scalar.addCoU32 a b = (a + b, if BitVec.uaddOverflow a b then 1 else 0) := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [RjArith.Scalar.addCoU32, Prod.mk.injEq]
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
    omega
  · simp only [BitVec.uaddOverflow]
    apply BitVec.eq_of_toNat_eq
    have h1 : (1 : BitVec 32).toNat = 1 := rfl
    have h0 : (0 : BitVec 32).toNat = 0 := rfl
    by_cases h : a.toNat + b.toNat ≥ 2 ^ 32 <;>
      simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, h0, h1,
        BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add,
        Nat.shiftRight_eq_div_pow] <;>
      omega

theorem outWord_scalar_mask (x y : BitVec 32) :
    outWord (RjArith.Scalar.out [.mask "d" x, .mask "scc" y]) "d" = x ∧
      outWord (RjArith.Scalar.out [.mask "d" x, .mask "scc" y]) "scc" = y := by
  constructor <;> simp [outWord, RjArith.Scalar.out, RjArith.Output.mask, List.findSome?]

open RjIsa.Exec.Hand.Cdna4 in
/-- `s_add_u32` with successful source reads and a prologue that accepts the CU flags: the
destination receives `a + b` and SCC the carry-out. -/
theorem sAddU32Sop2_spec (c : WaveConfig) (ssrc0 ssrc1 sdst : Opnd) (g : Loc → BitVec 64)
    {a b : BitVec 32} {wa wb : List Write}
    (ha : (readScalar32P c ssrc0).run g = (a, wa)) (hb : (readScalar32P c ssrc1).run g = (b, wb))
    (hf : failed (wa ++ wb) = false)
    (hp : RjArith.Scalar.prologue c.arithmeticFlags 0 = .ok ()) :
    (ExceptT.run (sAddU32Sop2 c ssrc0 ssrc1 sdst)).run g =
      .ok { writes := wa ++ wb ++ (writeScalar32P c sdst (a + b)).run g ++
              writeSccW (BitVec.uaddOverflow a b) } := by
  unfold sAddU32Sop2
  simp only [run_bindX, run_liftRd, ha, hb, hf, Bool.false_eq_true, ↓reduceIte]
  rw [show callMirror "rj_arith_s_add_u32" RjArith.Api.rj_arith_s_add_u32 _ =
      pure (some (RjArith.Scalar.out [.mask "d" (a + b),
        .mask "scc" (if BitVec.uaddOverflow a b then 1 else 0 : BitVec 32)])) by
    simp only [callMirror, RjArith.Api.rj_arith_s_add_u32_eq, hp, addCoU32_spec]
    rfl]
  simp only [run_pureX, run_bindX, run_liftRd, (outWord_scalar_mask _ _).1,
    (outWord_scalar_mask _ _).2]
  cases BitVec.uaddOverflow a b <;> rfl

open RjIsa.Exec.Hand.Cdna4 in
/-- `s_add_u32` writes only its destination (the cells `write_scalar` of `sdst` writes) and
STATUS (SCC). -/
theorem sAddU32Sop2_frame (c : WaveConfig) (ssrc0 ssrc1 sdst : Opnd) (g : Loc → BitVec 64)
    (r : Result) (hr : (ExceptT.run (sAddU32Sop2 c ssrc0 ssrc1 sdst)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes,
      (∃ v, x ∈ writeSet ((writeScalar32P c sdst v).run g)) ∨ x = .cell .status := by
  simp only [sAddU32Sop2, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr
    simp [readScalar32P_locs] at hx
  · split at hr
    · rename_i out? _
      cases out? with
      | none =>
        simp only [run_pureX, Except.ok.injEq] at hr; subst hr
        simp [readScalar32P_locs, Write.locs] at hx
      | some out =>
        simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr; subst hr
        simp only [writeSet_append, readScalar32P_locs, List.nil_append, List.mem_append] at hx
        rcases hx with hx | hx
        · exact .inl ⟨_, hx⟩
        · simp [writeSccW, Write.locs] at hx; exact .inr hx
    · cases hr

/-! ## `v_mov_b32` -/

theorem movB32Word_zero' (x : BitVec 32) : RjArith.Lane.movB32Word 0 x = x := by
  have h : (4294967295#32) = BitVec.allOnes 32 := by decide
  simp [RjArith.Lane.movB32Word]
  rw [h, BitVec.and_allOnes]

theorem halfWaveFlags_zero (h : Nat) : RjArith.Dpp.halfWaveFlags 0 h = 0 := by
  simp [RjArith.Dpp.halfWaveFlags]

/-- Without modifiers and with flags the entry accepts, `move_wave64<false>` copies the source
into the EXEC lanes and keeps the destination elsewhere. -/
theorem moveWave64_plain (f exec : BitVec 64) (d a : RjArith.Vgpr 64)
    (hval : RjArith.validate f 0 = .ok ()) (hexec : exec ≠ 0) :
    RjArith.Lane.moveWave64 false f 0 exec d a = .ok (RjArith.Vgpr.mapExec exec d fun i => a[i]) := by
  have hv : RjArith.validate f (0 &&& ~~~(RjArith.aluAbsA ||| RjArith.aluNegA)) = .ok () := by
    simpa using hval
  have hd : (0 : BitVec 64) >>> 32 = 0 := by simp
  unfold RjArith.Lane.moveWave64 RjArith.Dpp.wave64Halves
  simp only [Bool.false_eq_true, ↓reduceIte, halfWaveFlags_zero,
    RjArith.Lane.vMovB32_lift _ _ _ _ _ hd hv, hexec, beq_iff_eq]
  simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
  apply Vector.ext
  intro i hi
  simp only [RjArith.Vgpr.ofHalves, RjArith.Vgpr.mapExec, RjArith.Vgpr.half, RjArith.Vgpr.lane,
    RjArith.execHalf, Vector.getElem_ofFn, movB32Word_zero', BitVec.getElem_extractLsb']
  by_cases h : i < 32
  · simp [h, hi]
  · have h1 : i - 32 < 32 := by omega
    have h2 : 32 * 1 + (i - 32) = i := by omega
    simp [h, h1, h2, hi]

theorem outLane_out1 (v : RjArith.Vgpr 64) (l : Nat) :
    outLane (RjArith.Lane.out1 "d" v) "d" l = v.lane l := by
  simp [outLane, outVgpr?, RjArith.Lane.out1, RjArith.MirrorOut.vgpr, RjArith.MirrorOut.single,
    RjArith.Output.vgpr, RjArith.OutOperand.exact]

theorem writeLanesAux_congr (c : WaveConfig) (o : Opnd) (lanes : BitVec 64)
    (f f' : Nat → BitVec 32) : ∀ ls : List Nat,
      (∀ l ∈ ls, lanes.getLsbD l = true → f l = f' l) →
        writeLanesAux c o lanes f ls = writeLanesAux c o lanes f' ls
  | [] => fun _ => rfl
  | l :: ls => fun h => by
    simp only [writeLanesAux]
    rw [writeLanesAux_congr c o lanes f f' ls fun k hk => h k (List.mem_cons_of_mem _ hk)]
    by_cases hl : lanes.getLsbD l = true
    · rw [h l (List.mem_cons_self ..) hl]
    · simp [hl]

open RjIsa.Exec.Hand.Cdna4 in
/-- `v_mov_b32` (VOP1) without a DPP/SDWA `src0`, with a non-empty EXEC, successful source reads
and CU flags the entry accepts: the destination is written, lane by lane over EXEC, with the
source value read in that lane (`writeLanes32P` narrows by the VGPR write mask). -/
theorem vMovB32Vop1_copies (c : WaveConfig) (src0Field : Nat) (vdst src0 : Opnd)
    (g : Loc → BitVec 64) {f : BitVec 64} {a : Nat → BitVec 32} {wa : List Write}
    (hmod : isModifierSrc0 src0Field = false) (hexec : (execMaskP c).run g ≠ 0)
    (hread : (Glue.vectorInput32P c src0 ((execMaskP c).run g)).run g = (a, wa))
    (hf : failed wa = false)
    (hv : RjArith.resolveAndValidate c.arithmeticFlags RjArith.semStrict = .ok f)
    (hval : RjArith.validate f 0 = .ok ()) :
    ∃ r, (ExceptT.run (vMovB32Vop1 c src0Field vdst src0)).run g = .ok r ∧
      r.writes = wa ++ (writeLanes32P c vdst ((execMaskP c).run g) a).run g := by
  have hexec' : ((execMaskP c).run g == 0) = false := by simpa using hexec
  simp only [vMovB32Vop1, hmod, Bool.false_eq_true, ↓reduceIte, Glue.executeMove32,
    Glue.executeUnary32, run_bindX, run_liftRd, hexec', hread, hf]
  rw [show callMirror _ RjArith.Api.rj_arith_v_mov_b32_w64 _ =
      pure (some (RjArith.Lane.out1 "d"
        (RjArith.Vgpr.mapExec ((execMaskP c).run g) (vgprOf fun _ => 0) fun i => (vgprOf a)[i]))) by
    simp only [callMirror, RjArith.Api.rj_arith_v_mov_b32_w64_eq, hv, bind, Except.bind,
      moveWave64_plain _ _ _ _ hval hexec, Functor.map, Except.map]]
  simp only [run_pureX, run_bindX, run_liftRd]
  refine ⟨_, rfl, ?_⟩
  dsimp only
  rw [writeLanes32P, writeLanes32P, writeLanesAux_congr c vdst _ _ a (List.range 64)]
  intro l hl hlane
  have hl64 : l < 64 := List.mem_range.1 hl
  simp [outLane_out1, RjArith.Vgpr.lane, hl64, RjArith.Vgpr.mapExec, vgprOf,
    ← BitVec.getLsbD_eq_getElem, hlane]

end RjIsa.Exec
