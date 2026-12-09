-- SPDX-License-Identifier: MIT
import RjIsa.Verify.ExecPilot
import RjIsa.Exec.Table

/-!
# Lemmas about the SALU family (U-SALU)

V1 lemmas per glue shape: the `entry:scalar` body `RjIsa.Glue.Salu.run` (every generated form,
`RjIsa.Exec.Gen.Cdna4.Salu.entries`) and the hand-written S_MOVREL bodies, instantiated for every
form of `RjIsa.Exec.Families.Salu.table`.

* Reads write nothing (`readIns_locs`).
* Writes ⊆ the ExecSpec write set: a body writes only what its `outs` name: the cells
  `write_scalar`/`write_scalar64` of a destination operand write, EXEC for `write_exec`, STATUS
  for `write_scc` (`run_frame`, `OutCell`); S_MOVRELS writes only its `sdst`, S_MOVRELD only its
  M0-relative destination (`movrels_frame`, `movreld_frame`).
* SCC, VCC and EXEC unchanged unless declared: STATUS only with a `write_scc` (`run_status`), EXEC
  only with a `write_exec` or through a destination operand (`run_exec`), VCC only through a
  destination operand (`run_vcc`).
* Lanes outside the write mask unchanged: a SALU body writes only scalar cells and STATUS
  (`ScalarCell`, `writeScalar32P_scalar`, `writeScalar64P_scalar`, `table_frame`), so at the
  callback boundary every other cell (each VGPR lane, MODE, TRAPSTS, PC) keeps its value
  (`salu_unchanged`, `salu_vgpr_unchanged`).
* Slice factoring: at the callback boundary of `RjIsa.Exec.Table.forms`, a SALU class runs as its
  slice (`salu_eq_slice`, instantiating `exec_eq_slice`).
* Functional specs: `s_and_saveexec_b64` (`sAndSaveexecB64_spec`), `s_cselect_b32`
  (`sCselectB32_spec`), `s_addc_u32` (`sAddcU32_spec`); S_MOVRELD with an M0-relative destination
  that does not resolve writes nothing (`movreld_none`).
-/

namespace RjIsa.Exec.Salu

open RjIsa.Operand RjIsa.Exec

variable {c : WaveConfig}

/-! ## Reads write nothing -/

theorem resolveSrcScalar64P_locs (c : WaveConfig) (ev m0 : Nat) (g : Loc → BitVec 64) :
    writeSet ((resolveSrcScalar64P c ev m0).run g).2 = [] := by
  unfold resolveSrcScalar64P
  dsimp only
  simp only [run_ite, snd_ite, writeSet_ite, noW_run, invalidEncoding, Rd.run_pure', Rd.run_map,
    resolveSrcScalarP_locs, writeSet_nil, writeSet_error, ite_self]

theorem readScalar64ExecP_locs (c : WaveConfig) (o : Opnd) (g : Loc → BitVec 64) :
    writeSet ((readScalar64ExecP c o).run g).2 = [] := by
  unfold readScalar64ExecP
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · exact resolveSrcScalar64P_locs c o.ev _ g

theorem readScalar64P_locs (c : WaveConfig) (o : Opnd) (g : Loc → BitVec 64) :
    writeSet ((readScalar64P c o).run g).2 = [] := by
  unfold readScalar64P
  simp only [Rd.run_bind]
  split
  · split
    · simp
    · split
      · simp
      · exact readScalar64ExecP_locs c o g
  · exact readScalar64ExecP_locs c o g

theorem readIn_locs (c : WaveConfig) (ops : List Opnd) (g : Loc → BitVec 64) (i : In) :
    writeSet ((Glue.Salu.readIn c ops i).run g).2 = [] := by
  cases i <;>
    simp [Glue.Salu.readIn, Rd.run_bind, run_ite, snd_ite, writeSet_ite, readScalar32P_locs,
      readScalar64P_locs]

theorem readIns_locs (c : WaveConfig) (ops : List Opnd) (g : Loc → BitVec 64) :
    ∀ is, writeSet ((Glue.Salu.readIns c ops is).run g).2 = []
  | [] => rfl
  | i :: is => by
    simp only [Glue.Salu.readIns, Rd.run_bind, Rd.run_pure', writeSet_append, readIn_locs,
      readIns_locs c ops g is, List.append_nil]

/-! ## Writes ⊆ the ExecSpec write set -/

/-- The cells the writes `outs` of a body may change on a valuation `g`: the cells
`write_scalar`/`write_scalar64` of a destination operand write (for some value), EXEC for a
`write_exec`, STATUS for a `write_scc`. -/
def OutCell (c : WaveConfig) (ops : List Opnd) (g : Loc → BitVec 64) (outs : List Out)
    (x : Loc) : Prop :=
  (∃ k n v, Out.scalar32 k n ∈ outs ∧ x ∈ writeSet ((writeScalar32P c (opAt ops k) v).run g)) ∨
  (∃ k n v, Out.scalar64 k n ∈ outs ∧ x ∈ writeSet ((writeScalar64P c (opAt ops k) v).run g)) ∨
  ((∃ n, Out.exec n ∈ outs) ∧ (x = .cell .execLo ∨ x = .cell .execHi)) ∨
  ((∃ n, Out.scc n ∈ outs) ∧ x = .cell .status)

theorem OutCell.mono {ops : List Opnd} {g : Loc → BitVec 64} {outs outs' : List Out}
    (h : ∀ o ∈ outs, o ∈ outs') {x : Loc} (hx : OutCell c ops g outs x) :
    OutCell c ops g outs' x := by
  rcases hx with ⟨k, n, v, ho, hx⟩ | ⟨k, n, v, ho, hx⟩ | ⟨⟨n, ho⟩, hx⟩ | ⟨⟨n, ho⟩, hx⟩
  · exact .inl ⟨k, n, v, h _ ho, hx⟩
  · exact .inr (.inl ⟨k, n, v, h _ ho, hx⟩)
  · exact .inr (.inr (.inl ⟨⟨n, h _ ho⟩, hx⟩))
  · exact .inr (.inr (.inr ⟨⟨n, h _ ho⟩, hx⟩))

theorem writeOut_frame (c : WaveConfig) (ops : List Opnd) (v : String → BitVec 64)
    (g : Loc → BitVec 64) (o : Out) :
    ∀ x ∈ writeSet ((Glue.Salu.writeOut c ops v o).run g), OutCell c ops g [o] x := by
  intro x hx
  cases o with
  | scalar32 k n => exact .inl ⟨k, n, _, List.mem_singleton_self _, hx⟩
  | scalar64 k n => exact .inr (.inl ⟨k, n, _, List.mem_singleton_self _, hx⟩)
  | exec n =>
    simp only [Glue.Salu.writeOut, Rd.run_pure', writeExecW, Write.word, writeSet_cons,
      Write.locs, writeSet_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    exact .inr (.inr (.inl ⟨⟨n, List.mem_singleton_self _⟩, hx⟩))
  | scc n =>
    simp only [Glue.Salu.writeOut, Rd.run_pure', writeSccW, writeSet_cons, Write.locs,
      writeSet_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    exact .inr (.inr (.inr ⟨⟨n, List.mem_singleton_self _⟩, hx⟩))

theorem writeOuts_frame (c : WaveConfig) (ops : List Opnd) (v : String → BitVec 64)
    (g : Loc → BitVec 64) :
    ∀ outs, ∀ x ∈ writeSet ((Glue.Salu.writeOuts c ops v outs).run g), OutCell c ops g outs x
  | [] => by simp [Glue.Salu.writeOuts]
  | o :: os => by
    intro x hx
    simp only [Glue.Salu.writeOuts, Rd.run_bind, Rd.run_pure', writeSet_append,
      List.mem_append] at hx
    rcases hx with hx | hx
    · exact OutCell.mono (fun o' h => by simp_all) (writeOut_frame c ops v g o x hx)
    · exact OutCell.mono (fun o' h => List.mem_cons_of_mem _ h) (writeOuts_frame c ops v g os x hx)

/-- The `entry:scalar` body writes only its ExecSpec write set. -/
theorem run_frame (c : WaveConfig) (sp : Spec) (ops : List Opnd) (g : Loc → BitVec 64)
    (r : Result) (h : (ExceptT.run (Glue.Salu.run c sp ops)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, OutCell c ops g sp.outs x := by
  intro x hx
  unfold Glue.Salu.run at h
  simp only [run_bindX, run_liftRd, runX_ite, run_pureX] at h
  have hwr := readIns_locs c ops g sp.ins
  generalize (Glue.Salu.readIns c ops sp.ins).run g = rd at h hwr
  generalize (ExceptT.run (callMirror sp.entry sp.mirror
    (frameOf c.arithmeticFlags sp rd.1))).run g = m at h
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

/-! ## SCC, VCC and EXEC change only when declared -/

/-- The scalar cells a destination operand can write: SGPRs, TTMPs, VCC, EXEC, M0 and
FLAT_SCRATCH. -/
def ScalarCell : Loc → Prop
  | .cell (.sgpr _) | .cell (.ttmp _) | .cell .vccLo | .cell .vccHi | .cell .execLo
  | .cell .execHi | .cell .m0 | .cell .flatScratchLo | .cell .flatScratchHi => True
  | _ => False

theorem scalarCell_vccCell (c : WaveConfig) (hi : Bool) : ScalarCell (.cell (c.vccCell hi)) := by
  unfold WaveConfig.vccCell
  split
  · exact True.intro
  · split <;> exact True.intro

theorem scalarCell_flatScratchCell (c : WaveConfig) (hi : Bool) :
    ScalarCell (.cell (c.flatScratchCell hi)) := by
  unfold WaveConfig.flatScratchCell
  split
  · exact True.intro
  · split <;> exact True.intro

/-- `resolve_dst_write` writes only scalar cells. -/
theorem resolveDstWriteP_scalar (c : WaveConfig) (ev : Nat) (v : BitVec 32) (m0 : Nat)
    (g : Loc → BitVec 64) : ∀ x ∈ writeSet ((resolveDstWriteP c ev v m0).run g), ScalarCell x := by
  intro x hx
  unfold resolveDstWriteP at hx
  simp only [run_ite, Rd.run_bind, Rd.run_pure', writeTtmpP, writeSgprW, setFlatScratchW,
    setVccRawW, setM0W] at hx
  repeat' split at hx
  all_goals
    simp only [writeSet_cons, writeSet_nil, Write.word, Write.locs,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  all_goals
    first
    | (rcases hx with rfl | rfl <;>
        first | exact True.intro | exact scalarCell_vccCell c _ | exact scalarCell_flatScratchCell c _)
    | (subst hx; exact True.intro)

/-- `resolve_dst_write64` writes only scalar cells. -/
theorem resolveDstWrite64P_scalar (c : WaveConfig) (ev : Nat) (v : BitVec 64)
    (g : Loc → BitVec 64) : ∀ x ∈ writeSet ((resolveDstWrite64P c ev v).run g), ScalarCell x := by
  intro x hx
  unfold resolveDstWrite64P at hx
  simp only [run_ite, Rd.run_bind, Rd.run_pure', writeTtmp64P, writeSgpr64W, setFlatScratchW,
    setVccRawW, writeExecW] at hx
  repeat' split at hx
  all_goals
    simp only [writeSet_cons, writeSet_nil, Write.word, Write.locs,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  all_goals
    first
    | (rcases hx with rfl | rfl <;>
        first | exact True.intro | exact scalarCell_vccCell c _ | exact scalarCell_flatScratchCell c _)
    | (subst hx; exact True.intro)

/-- `RegisterAccess::write_scalar` writes only scalar cells. -/
theorem writeScalar32P_scalar (c : WaveConfig) (o : Opnd) (v : BitVec 32) (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((writeScalar32P c o v).run g), ScalarCell x := by
  intro x hx
  unfold writeScalar32P writeScalarExecP at hx
  simp only [run_ite, Rd.run_bind] at hx
  repeat' split at hx
  all_goals first
    | (simp at hx; done)
    | exact resolveDstWriteP_scalar c o.ev v _ g x hx

/-- `RegisterAccess::write_scalar64` writes only scalar cells. -/
theorem writeScalar64P_scalar (c : WaveConfig) (o : Opnd) (v : BitVec 64) (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((writeScalar64P c o v).run g), ScalarCell x := by
  intro x hx
  unfold writeScalar64P writeScalar64ExecP at hx
  simp only [Rd.run_bind] at hx
  repeat' split at hx
  all_goals first
    | (simp at hx; done)
    | exact resolveDstWrite64P_scalar c o.ev v g x hx

/-- A SALU body's cells: scalar cells and STATUS. -/
def SaluCell (x : Loc) : Prop := ScalarCell x ∨ x = .cell .status

theorem OutCell.salu {ops : List Opnd} {g : Loc → BitVec 64} {outs : List Out} {x : Loc}
    (h : OutCell c ops g outs x) : SaluCell x := by
  rcases h with ⟨k, n, v, -, hx⟩ | ⟨k, n, v, -, hx⟩ | ⟨-, hx | hx⟩ | ⟨-, hx⟩
  · exact .inl (writeScalar32P_scalar c _ v g x hx)
  · exact .inl (writeScalar64P_scalar c _ v g x hx)
  · subst hx; exact .inl True.intro
  · subst hx; exact .inl True.intro
  · exact .inr hx

/-- STATUS (SCC) changes only when the body has a `write_scc`. -/
theorem run_status (c : WaveConfig) (sp : Spec) (ops : List Opnd) (g : Loc → BitVec 64)
    (r : Result) (h : (ExceptT.run (Glue.Salu.run c sp ops)).run g = .ok r)
    (hs : Loc.cell .status ∈ writeSet r.writes) : sp.writesScc = true := by
  rcases run_frame c sp ops g r h _ hs with ⟨k, n, v, -, hx⟩ | ⟨k, n, v, -, hx⟩ | ⟨-, hx | hx⟩ |
      ⟨⟨n, hn⟩, -⟩
  · exact absurd (writeScalar32P_scalar c _ v g _ hx) id
  · exact absurd (writeScalar64P_scalar c _ v g _ hx) id
  · cases hx
  · cases hx
  · simp only [Spec.writesScc, List.any_eq_true]
    exact ⟨_, hn, rfl⟩

/-- EXEC changes only through a `write_exec` or a destination operand. -/
theorem run_exec (c : WaveConfig) (sp : Spec) (ops : List Opnd) (g : Loc → BitVec 64)
    (r : Result) (h : (ExceptT.run (Glue.Salu.run c sp ops)).run g = .ok r) {x : Loc}
    (hx : x = .cell .execLo ∨ x = .cell .execHi) (hw : x ∈ writeSet r.writes) :
    sp.writesExec = true ∨
      (∃ k n v, Out.scalar32 k n ∈ sp.outs ∧ x ∈ writeSet ((writeScalar32P c (opAt ops k) v).run g)) ∨
      (∃ k n v, Out.scalar64 k n ∈ sp.outs ∧ x ∈ writeSet ((writeScalar64P c (opAt ops k) v).run g)) := by
  rcases run_frame c sp ops g r h x hw with h1 | h1 | ⟨⟨n, hn⟩, -⟩ | ⟨-, rfl⟩
  · exact .inr (.inl h1)
  · exact .inr (.inr h1)
  · simp only [Spec.writesExec, List.any_eq_true]
    exact .inl ⟨_, hn, rfl⟩
  · rcases hx with hx | hx <;> cases hx

/-- VCC changes only through a destination operand. -/
theorem run_vcc (c : WaveConfig) (sp : Spec) (ops : List Opnd) (g : Loc → BitVec 64)
    (r : Result) (h : (ExceptT.run (Glue.Salu.run c sp ops)).run g = .ok r) {x : Loc}
    (hx : x = .cell .vccLo ∨ x = .cell .vccHi) (hw : x ∈ writeSet r.writes) :
    (∃ k n v, Out.scalar32 k n ∈ sp.outs ∧ x ∈ writeSet ((writeScalar32P c (opAt ops k) v).run g)) ∨
      (∃ k n v, Out.scalar64 k n ∈ sp.outs ∧ x ∈ writeSet ((writeScalar64P c (opAt ops k) v).run g)) := by
  rcases run_frame c sp ops g r h x hw with h1 | h1 | ⟨-, rfl | rfl⟩ | ⟨-, rfl⟩
  · exact .inl h1
  · exact .inr h1
  all_goals rcases hx with hx | hx <;> cases hx

/-! ## S_MOVREL -/

open Hand.Cdna4.Salu in
/-- S_MOVRELS writes only what the move's outputs name, with the M0-relative source. -/
theorem movrels_frame (c : WaveConfig) (sp : Spec) (width : Nat) (ssrc0 sdst : Opnd)
    (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (movrels c sp width ssrc0 sdst)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, ∃ sel, OutCell c [Opnd.reg .ssrc (32 * width) sel, sdst] g sp.outs x := by
  unfold movrels at h
  simp only [run_bindX, run_liftRd] at h
  exact fun x hx => ⟨_, run_frame c sp _ g r h x hx⟩

open Hand.Cdna4.Salu in
/-- S_MOVRELD writes only what the move's outputs name, with the M0-relative destination. -/
theorem movreld_frame (c : WaveConfig) (sp : Spec) (width : Nat) (sdst ssrc0 : Opnd)
    (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (movreld c sp width sdst ssrc0)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, ∃ sel, OutCell c [ssrc0, Opnd.reg .sdst (32 * width) sel] g sp.outs x := by
  unfold movreld at h
  simp only [run_bindX, run_liftRd] at h
  split at h
  · simp only [run_pureX, Except.ok.injEq] at h; subst h; simp
  · exact fun x hx => ⟨_, run_frame c sp _ g r h x hx⟩

open Hand.Cdna4.Salu in
/-- S_MOVRELD whose M0-relative destination does not resolve writes nothing. -/
theorem movreld_none (c : WaveConfig) (sp : Spec) (width : Nat) (sdst ssrc0 : Opnd)
    (g : Loc → BitVec 64)
    (hn : Glue.Salu.relativeScalarSelector c sdst.ev ((getCell .m0).run g) width true false = none) :
    (ExceptT.run (movreld c sp width sdst ssrc0)).run g = .ok { writes := [] } := by
  unfold movreld
  simp only [run_bindX, run_liftRd, hn, run_pureX]

/-! ## Every form of the family table -/

open Families.Salu in
/-- A form of the family table is a hand-written S_MOVREL form or a generated entry's form. -/
theorem table_cases {k : Nat} {f : Cdna4.Form} (h : table k = some f) :
    hand k = some f ∨ ∃ e ∈ Gen.Cdna4.Salu.entries, e.cls = k ∧ f = genForm e := by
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

open Families.Salu in
/-- The callback of a generated form is `Glue.Salu.run` on the decoder operands it lists. -/
theorem genForm_callback (e : Entry) (c : WaveConfig) (i : Decode.DecodedInst) :
    (genForm e).callback c i =
      Glue.Salu.run c e.spec (e.ops.map (Slot.pick (srcOperandsMeta i) (dstOperandsMeta i))) :=
  rfl

open Families.Salu Hand.Cdna4.Salu in
/-- Every SALU form's callback writes only scalar cells and STATUS. -/
theorem table_frame {k : Nat} {f : Cdna4.Form} (hf : table k = some f) (c : WaveConfig)
    (i : Decode.DecodedInst) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (f.callback c i)).run g = .ok r) : ∀ x ∈ writeSet r.writes, SaluCell x := by
  intro x hx
  rcases table_cases hf with hh | ⟨e, -, -, rfl⟩
  · unfold hand at hh
    split at hh <;> simp only [Option.some.injEq, reduceCtorEq] at hh <;> subst hh <;>
      simp only [Cdna4.Form.callback, handForm] at hr
    · obtain ⟨_, h1⟩ := movrels_frame c _ _ _ _ g r hr x hx; exact h1.salu
    · obtain ⟨_, h1⟩ := movrels_frame c _ _ _ _ g r hr x hx; exact h1.salu
    · obtain ⟨_, h1⟩ := movreld_frame c _ _ _ _ g r hr x hx; exact h1.salu
    · obtain ⟨_, h1⟩ := movreld_frame c _ _ _ _ g r hr x hx; exact h1.salu
  · rw [genForm_callback] at hr
    exact (run_frame c _ _ g r hr x hx).salu

open Families.Salu in
/-- A form of the family table belongs to a listed class. -/
theorem table_mem {k : Nat} {f : Cdna4.Form} (h : table k = some f) : k ∈ classes := by
  rcases table_cases h with hh | ⟨e, he, rfl, -⟩
  · unfold hand at hh
    split at hh <;> first | (simp only [reduceCtorEq] at hh; done) | decide
  · exact List.mem_append_right _ (List.mem_map_of_mem he)

/-- The family is one of `RjIsa.Exec.Table.families`. -/
theorem mem_families :
    (Families.Salu.table, Families.Salu.classes) ∈ Table.families ++ Table.memFamilies := by
  simp [Table.families]

/-- A class of the family table has the same form in `RjIsa.Exec.Table.forms`. -/
theorem forms_of_salu {k : Nat} {f : Cdna4.Form} (h : Families.Salu.table k = some f) :
    Table.forms k = some f := by
  rw [Table.forms_of_family (t := Families.Salu.table) (by simp [Table.families])
    (table_mem h), h]

/-! ## The callback boundary -/

/-- The callback boundary through the slice, for any execution table: the post-state of
`executeInstruction` is the slice execution of the locked body (`exec_eq_slice`), with the
reported ALU causes raised and the events applied (`Step.afterBody`). -/
theorem executeInstruction_eq_slice_table {table : Nat → Option Cdna4.Form}
    {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects} {al : List Allow}
    (h : Step.executeInstruction c i s table = .done t e al) :
    ∃ (f : Cdna4.Form) (r : Result), table i.cls = some f ∧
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

/-- Slice factoring: a SALU class at the callback boundary of `Table.forms` runs as the slice
execution of its locked body. -/
theorem salu_eq_slice {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna4.Form} (hf : Families.Salu.table i.cls = some f)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) :
    ∃ r : Result, t = Step.afterBody (applyWrites s (execSlice (Step.lockedBody c f i).eff
      (project s (Step.lockedBody c f i).eff))) r := by
  obtain ⟨f', r, hf', ht⟩ := executeInstruction_eq_slice_table h
  rw [forms_of_salu hf, Option.some.injEq] at hf'
  subst hf'
  exact ⟨r, ht⟩

/-- At the callback boundary of `Table.forms`, a SALU class changes only scalar cells and
STATUS: every other cell (each VGPR lane, MODE, TRAPSTS, PC) keeps its value. -/
theorem salu_unchanged {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna4.Form} (hf : Families.Salu.table i.cls = some f)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) {x : Cell}
    (hx : ¬ SaluCell (.cell x)) : t.readCell x = s.readCell x := by
  unfold Step.executeInstruction at h
  rw [forms_of_salu hf] at h
  dsimp only at h
  split at h
  · cases h
  · rename_i t' r hrun
    simp only [Outcome.done.injEq] at h
    obtain ⟨rfl, -, -⟩ := h
    obtain ⟨hr, rfl⟩ := runBody_ok_iff.1 hrun
    rw [Step.afterBody, readCell_applyEvents, readCell_raiseAluCauses]
    apply readCell_applyWrites
    intro hm
    rcases lockedX_frame c _ _ _ _ _ SaluCell r
        (fun r' hr' => table_frame hf c i _ r' hr') hr _ hm with h1 | h1
    · exact hx h1
    · exact hx (.inr h1)

/-- At the callback boundary, a SALU class keeps every VGPR lane (its write mask is empty). -/
theorem salu_vgpr_unchanged {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna4.Form} (hf : Families.Salu.table i.cls = some f)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) (reg lane : Nat) :
    t.readCell (.vgpr reg lane) = s.readCell (.vgpr reg lane) :=
  salu_unchanged hf h (by rintro (h | h) <;> cases h)

/-- Every listed class has a form. -/
theorem table_covers : ∀ k ∈ Families.Salu.classes, (Families.Salu.table k).isSome = true :=
  fun _ hk => Table.family_covers mem_families hk

/-- The V1 frame instantiated for every class of the family: its form exists, and its callback
writes only scalar cells and STATUS. -/
theorem classes_frame : ∀ k ∈ Families.Salu.classes, ∃ f, Families.Salu.table k = some f ∧
    ∀ (c : WaveConfig) (i : Decode.DecodedInst) (g : Loc → BitVec 64) (r : Result),
      (ExceptT.run (f.callback c i)).run g = .ok r → ∀ x ∈ writeSet r.writes, SaluCell x := by
  intro k hk
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (table_covers k hk)
  exact ⟨f, hf, fun c i g r hr => table_frame hf c i g r hr⟩

/-! ## Functional specs -/

/-- `run` once the S_CMOV guard passes, the reads succeed and the entry returns `out`: the read
reports, then the outputs written in order. -/
theorem run_ok_out (c : WaveConfig) (sp : Spec) (ops : List Opnd) (g : Loc → BitVec 64)
    {vals : List (BitVec 64)} {wr : List Write} {out : RjArith.MirrorOut}
    (hg : (if sp.sccGuard then sccP else pure true).run g = true)
    (hr : (Glue.Salu.readIns c ops sp.ins).run g = (vals, wr)) (hf : failed wr = false)
    (hm : sp.mirror (frameOf c.arithmeticFlags sp vals) = .ok out) :
    (ExceptT.run (Glue.Salu.run c sp ops)).run g =
      .ok { writes := wr ++ (Glue.Salu.writeOuts c ops (outVal out sp vals) sp.outs).run g } := by
  unfold Glue.Salu.run
  simp only [run_bindX, run_liftRd, hg, hr, hf, callMirror, hm, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, run_pureX]

theorem scc_ne_zero (b : Bool) : (BitVec.setWidth 64 (RjArith.Scalar.scc b) != 0#64) = b := by
  cases b <;> rfl

open Gen.Cdna4.Salu in
/-- `s_and_saveexec_b64` (class 32) with a successful source read and a prologue that accepts
the CU flags: `sdst` receives the incoming EXEC, EXEC becomes `EXEC & a`, SCC is
`EXEC & a != 0`. -/
theorem sAndSaveexecB64_spec (c : WaveConfig) (ssrc0 sdst : Opnd) (g : Loc → BitVec 64)
    {a : BitVec 64} {wa : List Write}
    (ha : (readScalar64P c ssrc0).run g = (a, wa)) (hf : failed wa = false)
    (hp : RjArith.Scalar.prologue c.arithmeticFlags 0 = .ok ()) :
    (ExceptT.run (Glue.Salu.run c sAndSaveexecB64Sop1 [ssrc0, sdst])).run g =
      .ok { writes := wa ++ ((writeScalar64P c sdst (execRawP.run g)).run g ++
        (writeExecW (execRawP.run g &&& a) ++ writeSccW (execRawP.run g &&& a != 0))) } := by
  have hr : (Glue.Salu.readIns c [ssrc0, sdst] sAndSaveexecB64Sop1.ins).run g =
      ([a, execRawP.run g, 0, 0, 0], wa) := by
    simp [sAndSaveexecB64Sop1, Glue.Salu.readIns, Glue.Salu.readIn, Rd.run_bind, opAt, ha]
  rw [run_ok_out c _ _ g (by rfl) hr hf (out := RjArith.Scalar.out
      [.mask "d" (execRawP.run g), .mask "exec" (execRawP.run g &&& a),
       .mask "scc" (RjArith.Scalar.scc (execRawP.run g &&& a != 0))])]
  · simp [sAndSaveexecB64Sop1, Glue.Salu.writeOuts, Glue.Salu.writeOut, Rd.run_bind, opAt,
      outVal, outNat?, RjArith.Scalar.out, RjArith.Output.mask, scc_ne_zero]
  · have hfr : frameOf c.arithmeticFlags sAndSaveexecB64Sop1 [a, execRawP.run g, 0, 0, 0] =
        .complete c.arithmeticFlags (some 0) (some (execRawP.run g).toNat)
          [("d", .ofWord (0 : BitVec 64)), ("a", .ofWord a), ("exec", .ofWord (0 : BitVec 64)),
           ("scc", .ofWord (0 : BitVec 32))] := by
      have ha64 : a.toNat % 18446744073709551616 = a.toNat :=
        Nat.mod_eq_of_lt (by simpa using a.isLt)
      simp [frameOf, sAndSaveexecB64Sop1, argNat, val, RjArith.Operand.ofWord, ha64]
    rw [hfr]
    simp only [sAndSaveexecB64Sop1, RjArith.Api.rj_arith_s_and_saveexec_b64_eq, hp]
    rfl

open Gen.Cdna4.Salu in
/-- Class 32 runs `s_and_saveexec_b64`'s spec on `ssrc0` and `sdst` (by `rfl`). -/
theorem callback_32 (c : WaveConfig) (i : Decode.DecodedInst) :
    ∃ f, Families.Salu.table 32 = some f ∧ f.callback c i =
      Glue.Salu.run c sAndSaveexecB64Sop1 [opAt (srcOperandsMeta i) 0, opAt (dstOperandsMeta i) 0] :=
  ⟨_, rfl, rfl⟩

open Gen.Cdna4.Salu in
/-- `s_cselect_b32` (class 137) with a successful read of the selected source and a prologue
that accepts the CU flags: only the source SCC selects is read, and `sdst` receives it. -/
theorem sCselectB32_spec (c : WaveConfig) (ssrc0 ssrc1 sdst : Opnd) (g : Loc → BitVec 64)
    {a b : BitVec 32} {wa wb : List Write}
    (ha : (readScalar32P c ssrc0).run g = (a, wa)) (hb : (readScalar32P c ssrc1).run g = (b, wb))
    (hf : failed (if sccP.run g then wa else wb) = false)
    (hp : RjArith.Scalar.prologue c.arithmeticFlags 0 RjArith.Scalar.packFpFlags = .ok ()) :
    (ExceptT.run (Glue.Salu.run c sCselectB32Sop2 [ssrc0, ssrc1, sdst])).run g =
      .ok { writes := (if sccP.run g then wa else wb) ++
        (writeScalar32P c sdst (if sccP.run g then a else b)).run g } := by
  cases hs : sccP.run g
  · have hr : (Glue.Salu.readIns c [ssrc0, ssrc1, sdst] sCselectB32Sop2.ins).run g =
        ([0, 0, b.setWidth 64, 0], wb) := by
      simp [sCselectB32Sop2, Glue.Salu.readIns, Glue.Salu.readIn, Rd.run_bind, opAt, hb, hs]
    simp only [hs] at hf
    rw [run_ok_out c _ _ g (by rfl) hr hf (out := RjArith.Scalar.out [.mask "d" b])]
    · simp [sCselectB32Sop2, Glue.Salu.writeOuts, Glue.Salu.writeOut, Rd.run_bind, opAt,
        outVal, outNat?, RjArith.Scalar.out, RjArith.Output.mask]
    · have hfr : frameOf c.arithmeticFlags sCselectB32Sop2 [0, 0, b.setWidth 64, 0] =
          .complete c.arithmeticFlags (some 0) none
            [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord (0 : BitVec 32)), ("b", .ofWord b),
             ("input_scc", .ofWord (0 : BitVec 32))] := by
        have hb32 : b.toNat % 4294967296 = b.toNat := Nat.mod_eq_of_lt (by simpa using b.isLt)
        simp [frameOf, sCselectB32Sop2, argNat, val, RjArith.Operand.ofWord, hb32]
      rw [hfr]
      simp only [sCselectB32Sop2, RjArith.Api.rj_arith_s_cselect_b32_eq, hp]
      rfl
  · have hr : (Glue.Salu.readIns c [ssrc0, ssrc1, sdst] sCselectB32Sop2.ins).run g =
        ([1, a.setWidth 64, 0, 0], wa) := by
      simp [sCselectB32Sop2, Glue.Salu.readIns, Glue.Salu.readIn, Rd.run_bind, opAt, ha, hs]
    simp only [hs] at hf
    rw [run_ok_out c _ _ g (by rfl) hr hf (out := RjArith.Scalar.out [.mask "d" a])]
    · simp [sCselectB32Sop2, Glue.Salu.writeOuts, Glue.Salu.writeOut, Rd.run_bind, opAt,
        outVal, outNat?, RjArith.Scalar.out, RjArith.Output.mask]
    · have hfr : frameOf c.arithmeticFlags sCselectB32Sop2 [1, a.setWidth 64, 0, 0] =
          .complete c.arithmeticFlags (some 0) none
            [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord a), ("b", .ofWord (0 : BitVec 32)),
             ("input_scc", .ofWord (1 : BitVec 32))] := by
        have ha32 : a.toNat % 4294967296 = a.toNat := Nat.mod_eq_of_lt (by simpa using a.isLt)
        simp [frameOf, sCselectB32Sop2, argNat, val, RjArith.Operand.ofWord, ha32]
      rw [hfr]
      simp only [sCselectB32Sop2, RjArith.Api.rj_arith_s_cselect_b32_eq, hp]
      rfl

/-- `addCoCiU32` with SCC as carry-in: the wrapped sum and the unsigned carry-out. -/
theorem addCoCiU32_spec (a b : BitVec 32) (s : Bool) :
    RjArith.Scalar.addCoCiU32 a b (if s then 1 else 0) =
      (a + b + (if s then 1 else 0),
       if a.toNat + b.toNat + s.toNat ≥ 2 ^ 32 then 1 else 0) := by
  have ha := a.isLt
  have hb := b.isLt
  cases s <;>
  · simp only [RjArith.Scalar.addCoCiU32, Prod.mk.injEq, Bool.toNat_true, Bool.toNat_false,
      Bool.false_eq_true, ↓reduceIte]
    constructor
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_and]
      simp
    · apply BitVec.eq_of_toNat_eq
      split <;>
        simp_all [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_add,
          Nat.shiftRight_eq_div_pow] <;>
        omega

open Gen.Cdna4.Salu in
/-- `s_addc_u32` (class 131) with successful source reads and a prologue that accepts the CU
flags: SCC is the carry-in; `sdst` receives `a + b + SCC` and SCC the carry-out. -/
theorem sAddcU32_spec (c : WaveConfig) (ssrc0 ssrc1 sdst : Opnd) (g : Loc → BitVec 64)
    {a b : BitVec 32} {wa wb : List Write}
    (ha : (readScalar32P c ssrc0).run g = (a, wa)) (hb : (readScalar32P c ssrc1).run g = (b, wb))
    (hf : failed (wa ++ wb) = false)
    (hp : RjArith.Scalar.prologue c.arithmeticFlags 0 = .ok ()) :
    (ExceptT.run (Glue.Salu.run c sAddcU32Sop2 [ssrc0, ssrc1, sdst])).run g =
      .ok { writes := wa ++ wb ++
        ((writeScalar32P c sdst (a + b + (if sccP.run g then 1 else 0))).run g ++
          writeSccW (decide (a.toNat + b.toNat + (sccP.run g).toNat ≥ 2 ^ 32))) } := by
  have ha32 : a.toNat % 4294967296 = a.toNat := Nat.mod_eq_of_lt (by simpa using a.isLt)
  have hb32 : b.toNat % 4294967296 = b.toNat := Nat.mod_eq_of_lt (by simpa using b.isLt)
  generalize hs : sccP.run g = s
  have hr : (Glue.Salu.readIns c [ssrc0, ssrc1, sdst] sAddcU32Sop2.ins).run g =
      ([if s then 1 else 0, a.setWidth 64, b.setWidth 64, 0, 0], wa ++ wb) := by
    cases s <;>
      simp [sAddcU32Sop2, Glue.Salu.readIns, Glue.Salu.readIn, Rd.run_bind, opAt, ha, hb, hs,
        ha32, hb32]
  rw [run_ok_out c _ _ g (by rfl) hr hf (out := RjArith.Scalar.out
      [.mask "d" (RjArith.Scalar.addCoCiU32 a b (if s then 1 else 0)).1,
       .mask "scc" (RjArith.Scalar.addCoCiU32 a b (if s then 1 else 0)).2])]
  · rw [addCoCiU32_spec]
    have hd : BitVec.ofNat 32
        ((a.toNat + b.toNat + (if s = true then 1#32 else 0#32).toNat) % 4294967296) =
        a + b + (if s then 1 else 0) := by
      apply BitVec.eq_of_toNat_eq
      cases s <;> simp [BitVec.toNat_add] <;> omega
    by_cases hc : a.toNat + b.toNat + s.toNat ≥ 2 ^ 32 <;>
      simp [sAddcU32Sop2, Glue.Salu.writeOuts, Glue.Salu.writeOut, Rd.run_bind, opAt, outVal,
        outNat?, RjArith.Scalar.out, RjArith.Output.mask, hc, hd]
  · have hfr : frameOf c.arithmeticFlags sAddcU32Sop2
        [if s then 1 else 0, a.setWidth 64, b.setWidth 64, 0, 0] =
        .complete c.arithmeticFlags (some 0) none
          [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord a), ("b", .ofWord b),
           ("input_scc", .ofWord (if s then 1 else 0 : BitVec 32)),
           ("scc", .ofWord (0 : BitVec 32))] := by
      cases s <;> simp [frameOf, sAddcU32Sop2, argNat, val, RjArith.Operand.ofWord, ha32, hb32]
    rw [hfr]
    simp only [sAddcU32Sop2, RjArith.Api.rj_arith_s_addc_u32_eq, hp]
    rfl

end RjIsa.Exec.Salu
