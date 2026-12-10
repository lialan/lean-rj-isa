-- SPDX-License-Identifier: MIT
import RjIsa.Verify.ExecSctrl
import RjIsa.Exec.Families.Cdna5Step

/-!
# Lemmas about the cdna5 SALU family (p8-scalar)

V1 lemmas per glue shape for the forms of `RjIsa.Exec.Families.Cdna5.Salu.table`: the cdna5
`entry:scalar` body `RjIsa.Glue.Cdna5.Scalar.run` (every generated form,
`RjIsa.Exec.Gen.Cdna5.Salu.entries`), the S_MOVREL bodies and the MODE bodies of
`RjIsa.Glue.Cdna5.ScalarHand`, instantiated for every form of the family table; and the cdna5
callback boundary the SCTRL and BARRIER lemmas share (`RjIsa.Verify.Cdna5ScalarCtrl`).

* The cdna5 operand layer: scalar reads write nothing (`readScalar32P_locs5`,
  `readScalar64P_locs5`, `readF16CarrierP_locs`, `readIns_locs`); scalar destinations write only
  scalar cells (`writeScalar32P_scalar5`, `writeScalar64P_scalar5`, through the selector
  resolvers shared with cdna4, `RjIsa.Verify.Scalar`).
* Writes ⊆ the ExecSpec write set: `run` writes only what its `outs` name (`run_frame`,
  `OutCell`): the cells a destination operand's `write_scalar`/`write_scalar64` write, EXEC for
  `write_exec`, EXEC_LO for `write_exec_lo`, STATUS for `write_scc`; `runForm` writes what `run`
  writes (`runForm_frame`).
* SCC, VCC and EXEC unchanged unless declared: STATUS only with a `write_scc` (`run_status`), EXEC
  only with a `write_exec`/`write_exec_lo` or through a destination operand (`run_exec`), VCC only
  through a destination operand (`run_vcc`).
* Lanes outside the write mask unchanged: a SALU form writes only scalar cells and STATUS, and
  S_ROUND_MODE / S_DENORM_MODE only MODE (`SaluCell5`, `table_frame`); at the callback boundary
  every other cell keeps its value (`salu_unchanged`), every VGPR lane among them
  (`salu_vgpr_unchanged`).
* Slice factoring: at the callback boundary, a SALU class runs as the slice execution of its
  locked body (`salu_eq_slice`, from `executeLocked_eq_slice`, instantiating `exec_eq_slice`).
* Coverage: every listed class has a form (`table_covers`, `classes_frame`), and it is the form of
  `RjIsa.Exec.Table.forms5` (`forms5_of_salu`).

The cdna5 callback boundary (`Step.Cdna5.executeInstruction`): a form whose kernel changes no
cell outside `D` (`KFrame`) changes none at the boundary (`executeInstruction5_unchanged`): the
error clear and the hazard latch touch no cell, and the TTMP SCC rule writes back the SCC it read
(`lockedBody_unchanged`, `fullKFrame`). A body kernel inherits its body's frame (`bodyKFrame`).
-/

namespace RjIsa.Verify.Cdna5Scalar

open RjIsa.Operand RjIsa.Exec
open RjIsa.Exec.Sctrl (Frames frames_nil restore_scc)
open RjIsa.Exec.Cdna5.Salu (In Out Spec Entry Slot opAt)

variable {c : WaveConfig}

/-! ## The cdna5 scalar operand layer -/

theorem readScalarExecP_locs5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (g : Loc → BitVec 64) :
    writeSet ((Operand.Cdna5.readScalarExecP c o).run g).2 = [] := by
  unfold Operand.Cdna5.readScalarExecP
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact resolveSrcScalarP_locs c o.ev _ g

theorem readScalar32P_locs5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (g : Loc → BitVec 64) :
    writeSet ((Operand.Cdna5.readScalar32P c o).run g).2 = [] := by
  unfold Operand.Cdna5.readScalar32P
  split
  · simp only [Rd.run_bind]
    split
    · split
      · simp
      · exact readScalarExecP_locs5 c o g
    · exact readScalarExecP_locs5 c o g
  · exact readScalarExecP_locs5 c o g

theorem readScalar64ExecP_locs5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (g : Loc → BitVec 64) :
    writeSet ((Operand.Cdna5.readScalar64ExecP c o).run g).2 = [] := by
  unfold Operand.Cdna5.readScalar64ExecP
  split
  · rfl
  · split
    · rfl
    · rfl
    · split
      · rfl
      · exact resolveSrcScalar64P_locs c o.ev _ g

theorem readScalar64P_locs5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (g : Loc → BitVec 64) :
    writeSet ((Operand.Cdna5.readScalar64P c o).run g).2 = [] := by
  unfold Operand.Cdna5.readScalar64P
  simp only [Rd.run_bind]
  split
  · split
    · simp
    · exact readScalar64ExecP_locs5 c o g
  · exact readScalar64ExecP_locs5 c o g

theorem writeScalar32P_scalar5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (v : BitVec 32)
    (g : Loc → BitVec 64) : AllScalar ((Operand.Cdna5.writeScalar32P c o v).run g) := by
  have he : AllScalar ((Operand.Cdna5.writeScalarExecP c o v).run g) := by
    unfold Operand.Cdna5.writeScalarExecP
    split
    · exact .nil
    · exact resolveDstWriteP_scalar c _ _ _ g
  unfold Operand.Cdna5.writeScalar32P
  split
  · simp only [Rd.run_bind]
    split
    · split
      · exact .nil
      · exact he
    · exact he
  · exact he

theorem writeScalar64P_scalar5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (v : BitVec 64)
    (g : Loc → BitVec 64) : AllScalar ((Operand.Cdna5.writeScalar64P c o v).run g) := by
  have he : AllScalar ((Operand.Cdna5.writeScalar64ExecP c o v).run g) := by
    unfold Operand.Cdna5.writeScalar64ExecP
    split
    · exact .nil
    · exact resolveDstWrite64P_scalar c _ _ g
  unfold Operand.Cdna5.writeScalar64P
  simp only [Rd.run_bind]
  split
  · split
    · exact .nil
    · exact he
  · exact he

theorem readF16CarrierP_locs (c : WaveConfig) (o : Operand.Cdna5.Opnd) (hi : Bool)
    (g : Loc → BitVec 64) :
    writeSet ((Glue.Cdna5.Scalar.readF16CarrierP c o hi).run g).2 = [] := by
  unfold Glue.Cdna5.Scalar.readF16CarrierP
  split
  · rfl
  · exact readScalar32P_locs5 c o g

/-! ## Reads write nothing -/

theorem readIn_locs (c : WaveConfig) (ops : List Operand.Cdna5.Opnd) (g : Loc → BitVec 64)
    (i : In) : writeSet ((Glue.Cdna5.Scalar.readIn c ops i).run g).2 = [] := by
  cases i <;>
    simp [Glue.Cdna5.Scalar.readIn, Rd.run_bind, run_ite, snd_ite, writeSet_ite,
      readScalar32P_locs5, readScalar64P_locs5, readF16CarrierP_locs]

theorem readIns_locs (c : WaveConfig) (ops : List Operand.Cdna5.Opnd) (g : Loc → BitVec 64) :
    ∀ is, writeSet ((Glue.Cdna5.Scalar.readIns c ops is).run g).2 = []
  | [] => rfl
  | i :: is => by
    simp only [Glue.Cdna5.Scalar.readIns, Rd.run_bind, Rd.run_pure', writeSet_append,
      readIn_locs, readIns_locs c ops g is, List.append_nil]

/-! ## Writes ⊆ the ExecSpec write set -/

/-- The cells the writes `outs` of a body may change on a valuation `g`: the cells
`write_scalar`/`write_scalar64` of a destination operand write (for some value), EXEC for a
`write_exec`, EXEC_LO for a `write_exec_lo`, STATUS for a `write_scc`. -/
def OutCell (c : WaveConfig) (ops : List Operand.Cdna5.Opnd) (g : Loc → BitVec 64)
    (outs : List Out) (x : Loc) : Prop :=
  (∃ k n v, Out.scalar32 k n ∈ outs ∧
    x ∈ writeSet ((Operand.Cdna5.writeScalar32P c (opAt ops k) v).run g)) ∨
  (∃ k n v, Out.scalar64 k n ∈ outs ∧
    x ∈ writeSet ((Operand.Cdna5.writeScalar64P c (opAt ops k) v).run g)) ∨
  ((∃ n, Out.exec n ∈ outs) ∧ (x = .cell .execLo ∨ x = .cell .execHi)) ∨
  ((∃ n, Out.execLo n ∈ outs) ∧ x = .cell .execLo) ∨
  ((∃ n, Out.scc n ∈ outs) ∧ x = .cell .status)

theorem OutCell.mono {ops : List Operand.Cdna5.Opnd} {g : Loc → BitVec 64} {outs outs' : List Out}
    (h : ∀ o ∈ outs, o ∈ outs') {x : Loc} (hx : OutCell c ops g outs x) :
    OutCell c ops g outs' x := by
  rcases hx with ⟨k, n, v, ho, hx⟩ | ⟨k, n, v, ho, hx⟩ | ⟨⟨n, ho⟩, hx⟩ | ⟨⟨n, ho⟩, hx⟩ |
      ⟨⟨n, ho⟩, hx⟩
  · exact .inl ⟨k, n, v, h _ ho, hx⟩
  · exact .inr (.inl ⟨k, n, v, h _ ho, hx⟩)
  · exact .inr (.inr (.inl ⟨⟨n, h _ ho⟩, hx⟩))
  · exact .inr (.inr (.inr (.inl ⟨⟨n, h _ ho⟩, hx⟩)))
  · exact .inr (.inr (.inr (.inr ⟨⟨n, h _ ho⟩, hx⟩)))

theorem writeOut_frame (c : WaveConfig) (ops : List Operand.Cdna5.Opnd) (v : String → BitVec 64)
    (g : Loc → BitVec 64) (o : Out) :
    ∀ x ∈ writeSet ((Glue.Cdna5.Scalar.writeOut c ops v o).run g), OutCell c ops g [o] x := by
  intro x hx
  cases o with
  | scalar32 k n => exact .inl ⟨k, n, _, List.mem_singleton_self _, hx⟩
  | scalar64 k n => exact .inr (.inl ⟨k, n, _, List.mem_singleton_self _, hx⟩)
  | exec n =>
    simp only [Glue.Cdna5.Scalar.writeOut, Rd.run_pure', writeExecW, Write.word, Exec.writeSet_cons,
      Write.locs, Exec.writeSet_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    exact .inr (.inr (.inl ⟨⟨n, List.mem_singleton_self _⟩, hx⟩))
  | execLo n =>
    simp only [Glue.Cdna5.Scalar.writeOut, Rd.run_pure', Write.word, Exec.writeSet_cons, Write.locs,
      Exec.writeSet_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    exact .inr (.inr (.inr (.inl ⟨⟨n, List.mem_singleton_self _⟩, hx⟩)))
  | scc n =>
    simp only [Glue.Cdna5.Scalar.writeOut, Rd.run_pure', writeSccW, Exec.writeSet_cons, Write.locs,
      Exec.writeSet_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    exact .inr (.inr (.inr (.inr ⟨⟨n, List.mem_singleton_self _⟩, hx⟩)))

theorem writeOuts_frame (c : WaveConfig) (ops : List Operand.Cdna5.Opnd) (v : String → BitVec 64)
    (g : Loc → BitVec 64) :
    ∀ outs, ∀ x ∈ writeSet ((Glue.Cdna5.Scalar.writeOuts c ops v outs).run g),
      OutCell c ops g outs x
  | [] => by simp [Glue.Cdna5.Scalar.writeOuts]
  | o :: os => by
    intro x hx
    simp only [Glue.Cdna5.Scalar.writeOuts, Rd.run_bind, Rd.run_pure', writeSet_append,
      List.mem_append] at hx
    rcases hx with hx | hx
    · exact OutCell.mono (fun o' h => by simp_all) (writeOut_frame c ops v g o x hx)
    · exact OutCell.mono (fun o' h => List.mem_cons_of_mem _ h)
        (writeOuts_frame c ops v g os x hx)

/-- The cdna5 `entry:scalar` body writes only its ExecSpec write set. -/
theorem run_frame (c : WaveConfig) (sp : Spec) (ops : List Operand.Cdna5.Opnd)
    (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (Glue.Cdna5.Scalar.run c sp ops)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, OutCell c ops g sp.outs x := by
  intro x hx
  unfold Glue.Cdna5.Scalar.run at h
  simp only [run_bindX, run_liftRd, runX_ite, run_pureX] at h
  have hwr := readIns_locs c ops g sp.ins
  generalize (Glue.Cdna5.Scalar.readIns c ops sp.ins).run g = rd at h hwr
  repeat' split at h
  all_goals
    first
    | (cases h; done)
    | (simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at h
       subst h
       first
       | (simp [hwr, Write.locs] at hx; done)
       | (simp only [writeSet_append, hwr, List.nil_append] at hx
          exact writeOuts_frame c ops _ g sp.outs x hx))

/-- `runForm` (the body with its diagnostics) writes what `run` writes. -/
theorem runForm_writes {c : WaveConfig} {sp : Spec} {ops : List Operand.Cdna5.Opnd}
    {g : Loc → BitVec 64} {r : Result}
    (h : (ExceptT.run (Glue.Cdna5.Scalar.runForm c sp ops)).run g = .ok r) :
    ∃ r0, (ExceptT.run (Glue.Cdna5.Scalar.run c sp ops)).run g = .ok r0 ∧
      r.writes = r0.writes := by
  unfold Glue.Cdna5.Scalar.runForm at h
  cases hb : ops.any (fun o => scalarPairCrossesRegion c o.ev) with
  | false =>
    simp only [hb, Bool.cond_false] at h
    exact ⟨r, h, rfl⟩
  | true =>
    simp only [hb, Bool.cond_true, Glue.Cdna5.Scalar.runUb] at h
    exact withEvents_writes h

/-- `runForm` writes only `run`'s write set (`run_frame`). -/
theorem runForm_frame (c : WaveConfig) (sp : Spec) (ops : List Operand.Cdna5.Opnd)
    (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (Glue.Cdna5.Scalar.runForm c sp ops)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, OutCell c ops g sp.outs x := by
  obtain ⟨r0, h0, hw⟩ := runForm_writes h
  rw [hw]
  exact run_frame c sp ops g r0 h0

/-! ## SCC, VCC and EXEC change only when declared -/

theorem OutCell.salu {ops : List Operand.Cdna5.Opnd} {g : Loc → BitVec 64} {outs : List Out}
    {x : Loc} (h : OutCell c ops g outs x) : Salu.SaluCell x := by
  rcases h with ⟨k, n, v, -, hx⟩ | ⟨k, n, v, -, hx⟩ | ⟨-, hx | hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩
  · exact .inl (writeScalar32P_scalar5 c _ v g x hx)
  · exact .inl (writeScalar64P_scalar5 c _ v g x hx)
  · subst hx; exact .inl True.intro
  · subst hx; exact .inl True.intro
  · subst hx; exact .inl True.intro
  · exact .inr hx

/-- STATUS (SCC) changes only when the body has a `write_scc`. -/
theorem run_status (c : WaveConfig) (sp : Spec) (ops : List Operand.Cdna5.Opnd)
    (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (Glue.Cdna5.Scalar.run c sp ops)).run g = .ok r)
    (hs : Loc.cell .status ∈ writeSet r.writes) : sp.writesScc = true := by
  rcases run_frame c sp ops g r h _ hs with ⟨k, n, v, -, hx⟩ | ⟨k, n, v, -, hx⟩ | ⟨-, hx | hx⟩ |
      ⟨-, hx⟩ | ⟨⟨n, hn⟩, -⟩
  · exact absurd (writeScalar32P_scalar5 c _ v g _ hx) id
  · exact absurd (writeScalar64P_scalar5 c _ v g _ hx) id
  · cases hx
  · cases hx
  · cases hx
  · simp only [Exec.Cdna5.Salu.Spec.writesScc, List.any_eq_true]
    exact ⟨_, hn, rfl⟩

/-- EXEC changes only through a `write_exec`, a `write_exec_lo` or a destination operand. -/
theorem run_exec (c : WaveConfig) (sp : Spec) (ops : List Operand.Cdna5.Opnd)
    (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (Glue.Cdna5.Scalar.run c sp ops)).run g = .ok r) {x : Loc}
    (hx : x = .cell .execLo ∨ x = .cell .execHi) (hw : x ∈ writeSet r.writes) :
    sp.writesExec = true ∨
      (∃ k n v, Out.scalar32 k n ∈ sp.outs ∧
        x ∈ writeSet ((Operand.Cdna5.writeScalar32P c (opAt ops k) v).run g)) ∨
      (∃ k n v, Out.scalar64 k n ∈ sp.outs ∧
        x ∈ writeSet ((Operand.Cdna5.writeScalar64P c (opAt ops k) v).run g)) := by
  rcases run_frame c sp ops g r h x hw with h1 | h1 | ⟨⟨n, hn⟩, -⟩ | ⟨⟨n, hn⟩, -⟩ | ⟨-, rfl⟩
  · exact .inr (.inl h1)
  · exact .inr (.inr h1)
  · simp only [Exec.Cdna5.Salu.Spec.writesExec, List.any_eq_true]
    exact .inl ⟨_, hn, rfl⟩
  · simp only [Exec.Cdna5.Salu.Spec.writesExec, List.any_eq_true]
    exact .inl ⟨_, hn, rfl⟩
  · rcases hx with hx | hx <;> cases hx

/-- VCC changes only through a destination operand. -/
theorem run_vcc (c : WaveConfig) (sp : Spec) (ops : List Operand.Cdna5.Opnd)
    (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (Glue.Cdna5.Scalar.run c sp ops)).run g = .ok r) {x : Loc}
    (hx : x = .cell .vccLo ∨ x = .cell .vccHi) (hw : x ∈ writeSet r.writes) :
    (∃ k n v, Out.scalar32 k n ∈ sp.outs ∧
        x ∈ writeSet ((Operand.Cdna5.writeScalar32P c (opAt ops k) v).run g)) ∨
      (∃ k n v, Out.scalar64 k n ∈ sp.outs ∧
        x ∈ writeSet ((Operand.Cdna5.writeScalar64P c (opAt ops k) v).run g)) := by
  rcases run_frame c sp ops g r h x hw with h1 | h1 | ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact .inl h1
  · exact .inr h1
  all_goals rcases hx with hx | hx <;> cases hx

/-! ## The hand-written bodies -/

open Glue.Cdna5.ScalarHand in
/-- S_MOVRELS writes only scalar cells and STATUS (the move's outputs). -/
theorem movrels_frame (c : WaveConfig) (sp : Spec) (width : Nat)
    (ssrc0 sdst : Operand.Cdna5.Opnd) : Frames (movrels c sp width ssrc0 sdst) Salu.SaluCell := by
  intro g r h x hx
  unfold movrels at h
  simp only [run_bindX, run_liftRd] at h
  exact (runForm_frame c sp _ g r h x hx).salu

open Glue.Cdna5.ScalarHand in
/-- S_MOVRELD writes only scalar cells and STATUS (nothing when its destination does not
resolve). -/
theorem movreld_frame (c : WaveConfig) (sp : Spec) (width : Nat)
    (sdst ssrc0 : Operand.Cdna5.Opnd) : Frames (movreld c sp width sdst ssrc0) Salu.SaluCell := by
  intro g r h x hx
  unfold movreld at h
  simp only [run_bindX, run_liftRd] at h
  split at h
  · simp only [run_pureX, Except.ok.injEq] at h; subst h; simp at hx
  · exact (runForm_frame c sp _ g r h x hx).salu

open Glue.Cdna5.ScalarHand in
/-- S_MOVRELSD_2_B32 writes only scalar cells and STATUS. -/
theorem sMovrelsd2B32Sop1_frame (c : WaveConfig) (sdst ssrc0 : Operand.Cdna5.Opnd) :
    Frames (sMovrelsd2B32Sop1 c sdst ssrc0) Salu.SaluCell := by
  intro g r h x hx
  unfold sMovrelsd2B32Sop1 at h
  simp only [run_bindX, run_liftRd] at h
  split at h
  · simp only [run_pureX, Except.ok.injEq] at h; subst h; simp at hx
  · exact (runForm_frame c _ _ g r h x hx).salu

open Glue.Cdna5.ScalarHand in
/-- S_ROUND_MODE and S_DENORM_MODE write only MODE. -/
theorem modeEntry_frame (c : WaveConfig) (entry : String) (m : RjArith.Mirror)
    (simm16 : Operand.Cdna5.Opnd) : Frames (modeEntry c entry m simm16) (· = .cell .mode) := by
  intro g r h x hx
  simp only [modeEntry, run_bindX, run_liftRd] at h
  repeat' split at h
  all_goals
    first
    | (cases h; done)
    | (simp only [run_pureX, Except.ok.injEq] at h
       subst h
       first
       | (simp [Write.locs] at hx; done)
       | (simp only [Write.word, Write.locs, Exec.writeSet_cons, Exec.writeSet_nil,
            List.append_nil, List.mem_singleton] at hx
          exact hx))

/-! ## Every form of the family table -/

/-- The cells a SALU class may write: scalar cells and STATUS, and MODE for S_ROUND_MODE (147)
and S_DENORM_MODE (148). -/
def SaluCell5 (k : Nat) (x : Loc) : Prop :=
  Salu.SaluCell x ∨ ((k = 147 ∨ k = 148) ∧ x = .cell .mode)

open Families.Cdna5.Salu in
/-- A form of the family table is a hand-written form or a generated entry's form. -/
theorem table_cases {k : Nat} {f : Cdna5.Form} (h : table k = some f) :
    hand k = some f ∨ ∃ e ∈ Gen.Cdna5.Salu.entries, e.cls = k ∧ f = genForm e := by
  unfold table at h
  split at h
  · rename_i f' hf
    simp only [Option.some.injEq] at h
    subst h
    exact .inl hf
  · right
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨e, he, rfl⟩ := h
    exact ⟨e, List.mem_of_find?_eq_some he, by simpa using List.find?_some he, rfl⟩

open Families.Cdna5.Salu Glue.Cdna5.ScalarHand in
/-- Every SALU form has a body kernel, is not `S_SET_VGPR_MSB`, and its body writes only the
class's SALU cells. -/
theorem table_frame {k : Nat} {f : Cdna5.Form} (hf : table k = some f) :
    ∃ b, f.kernel = .body b ∧ f.setVgprMsb = false ∧
      ∀ c i, Frames (b c i) (SaluCell5 k) := by
  rcases table_cases hf with hh | ⟨e, -, -, rfl⟩
  · unfold hand at hh
    split at hh <;> simp only [Option.some.injEq, reduceCtorEq] at hh <;> subst hh
    · exact ⟨_, rfl, rfl, fun c i => (movrels_frame c _ _ _ _).mono fun _ h => .inl h⟩
    · exact ⟨_, rfl, rfl, fun c i => (movrels_frame c _ _ _ _).mono fun _ h => .inl h⟩
    · exact ⟨_, rfl, rfl, fun c i => (movreld_frame c _ _ _ _).mono fun _ h => .inl h⟩
    · exact ⟨_, rfl, rfl, fun c i => (movreld_frame c _ _ _ _).mono fun _ h => .inl h⟩
    · exact ⟨_, rfl, rfl, fun c i => (sMovrelsd2B32Sop1_frame c _ _).mono fun _ h => .inl h⟩
    · exact ⟨_, rfl, rfl, fun c i =>
        (modeEntry_frame c _ _ _).mono fun _ h => .inr ⟨.inl rfl, h⟩⟩
    · exact ⟨_, rfl, rfl, fun c i =>
        (modeEntry_frame c _ _ _).mono fun _ h => .inr ⟨.inr rfl, h⟩⟩
  · exact ⟨_, rfl, rfl, fun c i g r hr x hx => .inl (runForm_frame c _ _ g r hr x hx).salu⟩

open Families.Cdna5.Salu in
/-- A form of the family table belongs to a listed class. -/
theorem table_mem {k : Nat} {f : Cdna5.Form} (h : table k = some f) : k ∈ classes := by
  rcases table_cases h with hh | ⟨e, he, rfl, -⟩
  · unfold hand at hh
    split at hh <;>
      first | (simp only [reduceCtorEq] at hh; done) | exact List.mem_append_left _ (by decide)
  · exact List.mem_append_right _ (List.mem_map_of_mem he)

/-- The family is one of `RjIsa.Exec.Table.families5`. -/
theorem mem_families5 :
    (Families.Cdna5.Salu.table, Families.Cdna5.Salu.classes) ∈ Table.families5 := by
  simp [Table.families5]

/-- A class of the family table has the same form in `RjIsa.Exec.Table.forms5`. -/
theorem forms5_of_salu {k : Nat} {f : Cdna5.Form} (h : Families.Cdna5.Salu.table k = some f) :
    Table.forms5 k = some f := by
  rw [Table.forms5_of_family mem_families5 (table_mem h), h]

/-- Every listed class has a form. -/
theorem table_covers :
    ∀ k ∈ Families.Cdna5.Salu.classes, (Families.Cdna5.Salu.table k).isSome = true :=
  fun _ hk => Table.family_covers5 mem_families5 hk

/-! ## The cdna5 callback boundary -/

@[simp] theorem readCell_clearSetregVgprMsbHazard (s : WaveState c) (x : Cell) :
    s.clearSetregVgprMsbHazard.readCell x = s.readCell x := by
  cases x <;> rfl

/-- A form's kernel, run under the TTMP SCC rule (`Step.Cdna5.runKernel`), changes no cell
outside `D`. -/
def KFrame (f : Cdna5.Form) (D : Loc → Prop) : Prop :=
  ∀ (c : WaveConfig) (i : Cdna5.Inst) (s t : WaveState c) (r : Result),
    Step.Cdna5.runKernel c f i s = .ok (t, r) → ∀ x : Cell, ¬ D (.cell x) →
      t.readCell x = s.readCell x

/-- The TTMP SCC rule around a body changes no cell its body does not write: the restore writes
back the SCC it read. -/
theorem lockedBody_unchanged (f : Cdna5.Form) (i : Cdna5.Inst) (body : Body) (D : Loc → Prop)
    (s : WaveState c) (r : Result)
    (hb : ∀ r', (ExceptT.run body).run (readLoc s) = .ok r' → ∀ x ∈ writeSet r'.writes, D x)
    (h : (ExceptT.run (Step.Cdna5.lockedBody f i body)).run (readLoc s) = .ok r)
    {x : Cell} (hx : ¬ D (.cell x)) : (applyWrites s r.writes).readCell x = s.readCell x := by
  simp only [Step.Cdna5.lockedBody, run_bindX, run_liftRd, run_pureX, run_ite,
    Rd.run_pure'] at h
  split at h
  · rename_i r' hr'
    simp only [Except.ok.injEq] at h
    subst h
    have hn : Loc.cell x ∉ writeSet r'.writes := fun hm => hx (hb r' hr' _ hm)
    by_cases hp : (Operand.Cdna5.preserveSccP f.isSalu i.dsts).run (readLoc s) = true
    · simp only [hp, ↓reduceIte, writeSccW, sccP_run, applyWrites_append, applyWrites_cons,
        applyWrites_nil]
      by_cases hxs : x = .status
      · subst hxs
        show (WaveState.writeCell _ .status _).readCell .status = _
        rw [WaveState.readCell_writeCell_self _ (by trivial), readCell_applyWrites hn]
        exact restore_scc _
      · rw [readCell_applyWrite (by simp [Write.locs, hxs]), readCell_applyWrites hn]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact readCell_applyWrites hn
  · cases h

/-- A body kernel whose bodies write only within `D` is a `KFrame`. -/
theorem bodyKFrame {f : Cdna5.Form} {b : WaveConfig → Cdna5.Inst → Body}
    (hk : f.kernel = .body b) {D : Loc → Prop} (hb : ∀ c i, Frames (b c i) D) : KFrame f D := by
  intro c i s t r h x hx
  simp only [Step.Cdna5.runKernel, hk] at h
  obtain ⟨hr, rfl⟩ := runBody_ok_iff.1 h
  exact lockedBody_unchanged f i (b c i) D s r (fun r' hr' => hb c i _ r' hr') hr hx

/-- A full kernel that changes no cell outside `D` is a `KFrame`: the TTMP SCC rule writes back
the SCC the wave had before the kernel. -/
theorem fullKFrame {f : Cdna5.Form}
    {k : (c : WaveConfig) → Cdna5.Inst → WaveState c → Except Gap (WaveState c × Result)}
    (hk : f.kernel = .full k) {D : Loc → Prop}
    (hD : ∀ (c : WaveConfig) (i : Cdna5.Inst) (s t : WaveState c) (r : Result),
      k c i s = .ok (t, r) → ∀ x : Cell, ¬ D (.cell x) → t.readCell x = s.readCell x) :
    KFrame f D := by
  intro c i s t r h x hx
  simp only [Step.Cdna5.runKernel, hk] at h
  cases hks : k c i s with
  | error g => rw [hks] at h; cases h
  | ok p =>
    obtain ⟨t0, r0⟩ := p
    rw [hks] at h
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h0 := hD c i s t0 r0 hks x hx
    split
    · by_cases hxs : x = .status
      · subst hxs
        simp only [writeSccW, applyWrites_cons, applyWrites_nil, sccP_run]
        show (WaveState.writeCell _ .status _).readCell .status = _
        rw [WaveState.readCell_writeCell_self _ (by trivial), h0]
        exact restore_scc _
      · simp only [writeSccW, applyWrites_cons, applyWrites_nil]
        rw [readCell_applyWrite (by simp [Write.locs, hxs]), h0]
    · exact h0

/-- `executeLocked` of a `KFrame` changes no cell outside `D`: the error clear, the hazard latch
and the dropped `S_SET_VGPR_MSB` touch no cell. -/
theorem executeLocked_unchanged {f : Cdna5.Form} {D : Loc → Prop} (hk : KFrame f D)
    {i : Cdna5.Inst} {s t : WaveState c} {r : Result}
    (h : Step.Cdna5.executeLocked c f i s = .ok (t, r)) {x : Cell} (hx : ¬ D (.cell x)) :
    t.readCell x = s.readCell x := by
  by_cases ha : (s.ext.setregVgprMsbHazard && f.setVgprMsb) = true
  · rw [Bool.and_eq_true] at ha
    rw [Step.Cdna5.executeLocked_drop f i s ha.2 ha.1] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    simp
  · rw [Step.Cdna5.executeLocked_run f i s (by simpa using ha)] at h
    rw [hk c i _ t r h x hx]
    simp

/-- A finished cdna5 callback ran `executeLocked` on the class's form; the state is its result
with the causes and events applied. -/
theorem executeInstruction5_done {table : Nat → Option Cdna5.Form} {i : Cdna5.Inst}
    {s t : WaveState c} {e : Effects} {al : List Allow} {f : Cdna5.Form}
    (hf : table i.cls = some f) (h : Step.Cdna5.executeInstruction c i s table = .done t e al) :
    ∃ t' r, Step.Cdna5.executeLocked c f i s = .ok (t', r) ∧ t = Step.afterBody t' r := by
  unfold Step.Cdna5.executeInstruction at h
  rw [hf] at h
  split at h
  · cases h
  · rename_i hw heq
    cases heq
  · rename_i f' hw heq
    cases heq
    split at h
    · cases h
    · rename_i t' r hl
      simp only [Outcome.done.injEq] at h
      exact ⟨t', r, hl, h.1.symm⟩

/-- At the cdna5 callback boundary, a form whose kernel is a `KFrame` for `D` changes no cell
outside `D`. -/
theorem executeInstruction5_unchanged {table : Nat → Option Cdna5.Form} {i : Cdna5.Inst}
    {s t : WaveState c} {e : Effects} {al : List Allow} {f : Cdna5.Form} {D : Loc → Prop}
    (hf : table i.cls = some f) (hk : KFrame f D)
    (h : Step.Cdna5.executeInstruction c i s table = .done t e al) {x : Cell}
    (hx : ¬ D (.cell x)) : t.readCell x = s.readCell x := by
  obtain ⟨t', r, hl, rfl⟩ := executeInstruction5_done hf h
  rw [Step.afterBody, readCell_applyEvents, readCell_raiseAluCauses]
  exact executeLocked_unchanged hk hl hx

/-- Slice factoring at the locked step: a body kernel runs as the slice execution of its locked
body on the state with the error and the hazard latch cleared (an armed latch instead drops an
`S_SET_VGPR_MSB`, which changes nothing). -/
theorem executeLocked_eq_slice {f : Cdna5.Form} {b : WaveConfig → Cdna5.Inst → Body}
    (hk : f.kernel = .body b) {i : Cdna5.Inst} {s t : WaveState c} {r : Result}
    (h : Step.Cdna5.executeLocked c f i s = .ok (t, r)) :
    (f.setVgprMsb = true ∧ t = s.clearExecError.clearSetregVgprMsbHazard ∧ r = { writes := [] }) ∨
      t = applyWrites s.clearExecError.clearSetregVgprMsbHazard
        (execSlice (Step.Cdna5.lockedBody f i (b c i)).eff
          (project s.clearExecError.clearSetregVgprMsbHazard
            (Step.Cdna5.lockedBody f i (b c i)).eff)) := by
  by_cases ha : (s.ext.setregVgprMsbHazard && f.setVgprMsb) = true
  · rw [Bool.and_eq_true] at ha
    rw [Step.Cdna5.executeLocked_drop f i s ha.2 ha.1] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact .inl ⟨ha.2, h.1.symm, h.2.symm⟩
  · rw [Step.Cdna5.executeLocked_run f i s (by simpa using ha)] at h
    simp only [Step.Cdna5.runKernel, hk] at h
    obtain ⟨hr, -⟩ := runBody_ok_iff.1 h
    have := runBody_eq_slice hr
    rw [h, Except.ok.injEq, Prod.mk.injEq] at this
    exact .inr this.1

/-! ## The SALU classes at the callback boundary -/

/-- At the callback boundary of `Table.forms5`, a SALU class changes only its SALU cells: every
other cell (each VGPR lane, MODE outside S_ROUND_MODE / S_DENORM_MODE, TRAPSTS, the PC) keeps its
value. -/
theorem salu_unchanged {i : Cdna5.Inst} {s t : WaveState c} {e : Effects} {al : List Allow}
    {f : Cdna5.Form} (hf : Families.Cdna5.Salu.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) {x : Cell}
    (hx : ¬ SaluCell5 i.cls (.cell x)) : t.readCell x = s.readCell x := by
  obtain ⟨b, hk, -, hb⟩ := table_frame hf
  exact executeInstruction5_unchanged (forms5_of_salu hf) (bodyKFrame hk hb) h hx

/-- At the callback boundary, a SALU class keeps every VGPR lane (its write mask is empty). -/
theorem salu_vgpr_unchanged {i : Cdna5.Inst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna5.Form} (hf : Families.Cdna5.Salu.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) (reg lane : Nat) :
    t.readCell (.vgpr reg lane) = s.readCell (.vgpr reg lane) :=
  salu_unchanged hf h (by rintro ((h | h) | ⟨-, h⟩) <;> cases h)

/-- Slice factoring: a SALU class at the callback boundary of `Table.forms5` runs as the slice
execution of its locked body on the state with the error and the hazard latch cleared. -/
theorem salu_eq_slice {i : Cdna5.Inst} {s t : WaveState c} {e : Effects} {al : List Allow}
    {f : Cdna5.Form} (hf : Families.Cdna5.Salu.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s = .done t e al) :
    ∃ b r, f.kernel = .body b ∧
      t = Step.afterBody (applyWrites s.clearExecError.clearSetregVgprMsbHazard
        (execSlice (Step.Cdna5.lockedBody f i (b c i)).eff
          (project s.clearExecError.clearSetregVgprMsbHazard
            (Step.Cdna5.lockedBody f i (b c i)).eff))) r := by
  obtain ⟨b, hk, hm, -⟩ := table_frame hf
  obtain ⟨t', r, hl, rfl⟩ := executeInstruction5_done (forms5_of_salu hf) h
  rcases executeLocked_eq_slice hk hl with ⟨h1, -⟩ | h1
  · rw [hm] at h1; cases h1
  · exact ⟨b, r, hk, by rw [h1]⟩

/-- The V1 frame instantiated for every class of the family: its form exists, has a body kernel,
and its body writes only the class's SALU cells. -/
theorem classes_frame : ∀ k ∈ Families.Cdna5.Salu.classes, ∃ f b,
    Families.Cdna5.Salu.table k = some f ∧ f.kernel = .body b ∧
      ∀ c i, Frames (b c i) (SaluCell5 k) := by
  intro k hk
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (table_covers k hk)
  obtain ⟨b, hb, -, hfr⟩ := table_frame hf
  exact ⟨f, b, hf, hb, hfr⟩

end RjIsa.Verify.Cdna5Scalar
