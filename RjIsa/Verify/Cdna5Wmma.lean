-- SPDX-License-Identifier: MIT
import RjIsa.Verify.ExecPilot
import RjIsa.Verify.Scalar
import RjIsa.Verify.ExecCdna5Pilot
import RjIsa.Exec.Table

/-!
# Lemmas about the cdna5 WMMA family (p8-wmma)

V1 lemmas for the glue shapes of `RjIsa.Glue.Cdna5.Wmma`: the dense template `denseBody` and the
sparse template `sparseBody` (39 generated forms, `Gen.Wmma`), and the hand bodies `f64Body` (1259)
and `scaleBody` (1260), instantiated for every form of `RjIsa.Exec.Families.Cdna5.Wmma.table`.

* Reads write nothing: the cdna5 scalar and lane reads the bodies make report errors only
  (`readScalar32P_locs5`, `readScalar64P_locs5`, `readLane32P_locs5`, `readLane64P_locs5`,
  `scalesP_locs`).
* Writes ⊆ the destination region: a matrix body writes only words of registers `dst + r` (`r`
  below the published register count) in lanes `l < 32` of the VGPR write mask, `dst` the resolved
  VGPR offset of `vdst` (`DstCell`; `publish_frame`, `execDense_frame`, `execSparse_frame`,
  `denseBody_frame`, `sparseBody_frame`, `f64Body_frame`, `scaleBody_frame`, `form_frame`,
  `classes_frame`).
* The callback boundary of `Table.forms5` (`Step.Cdna5.executeInstruction`): slice factoring
  (`boundary_slice` for every cdna5 body form, `wmma_eq_slice`); a WMMA class changes only VGPR
  words of lanes in the VGPR write mask (`wmma_unchanged`), so lanes outside it (`wmma_inactive`),
  every non-VGPR cell (`wmma_scalar_unchanged`), and SCC, VCC and EXEC (`wmma_scc_vcc_exec`) keep
  their values.
* Register counts: for every legal F8F6F4 format pair, the A/B registers the dense mixed body,
  the FP4 32x16 body and the block-scaled body read are the counts of the lean-rj-arith mirror
  frame (`regsMixed_eq_mixedRegs`, `regsF4_eq_mixedRegs`, `scale_regs_eq_mixedRegs`,
  `scale_wide_regs_eq_mixedRegs`).
* Guards: the IU8 static diagnostic (one report, none without EXEC), the packed inline constant
  words, and issued WMMA forms.
-/

namespace RjIsa.Verify.Cdna5Wmma

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Cdna5.Wmma RjIsa.Glue.Cdna5.Wmma

variable {c : WaveConfig}

/-! ## cdna5 reads write nothing -/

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

theorem readLaneExecP_locs5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (lane : Nat)
    (g : Loc → BitVec 64) :
    writeSet ((Operand.Cdna5.readLaneExecP c o lane).run g).2 = [] := by
  unfold Operand.Cdna5.readLaneExecP
  split
  · rfl
  · split
    · simp
    · simp only [Rd.run_bind]
      split
      · simp
      · split
        · rfl
        · split
          · unfold resolveSrcScalar16P
            split
            · rfl
            · exact resolveSrcScalarP_locs c o.ev _ g
          · exact resolveSrcScalarP_locs c o.ev _ g

theorem readLane32P_locs5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (lane : Nat)
    (g : Loc → BitVec 64) :
    writeSet ((Operand.Cdna5.readLane32P c o lane).run g).2 = [] := by
  unfold Operand.Cdna5.readLane32P
  simp only [Rd.run_bind]
  split
  · split
    · simp
    · exact readLaneExecP_locs5 c o lane g
  · exact readLaneExecP_locs5 c o lane g

theorem readLane64ExecP_locs5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (lane : Nat)
    (g : Loc → BitVec 64) :
    writeSet ((Operand.Cdna5.readLane64ExecP c o lane).run g).2 = [] := by
  unfold Operand.Cdna5.readLane64ExecP
  split
  · rfl
  · simp only [Rd.run_bind]
    split
    · simp
    · split
      · rfl
      · rfl
      · split
        · rfl
        · exact resolveSrcScalar64P_locs c o.ev _ g

theorem readLane64P_locs5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (lane : Nat)
    (g : Loc → BitVec 64) :
    writeSet ((Operand.Cdna5.readLane64P c o lane).run g).2 = [] := by
  unfold Operand.Cdna5.readLane64P
  simp only [Rd.run_bind]
  split
  · split
    · simp
    · exact readLane64ExecP_locs5 c o lane g
  · exact readLane64ExecP_locs5 c o lane g

theorem scaleWordP_locs (c : WaveConfig) (o : Operand.Cdna5.Opnd) (scale16 : Bool) (l : Nat)
    (g : Loc → BitVec 64) : writeSet ((scaleWordP c o scale16 l).run g).2 = [] := by
  unfold scaleWordP
  split
  · rfl
  · split
    · simp only [Rd.run_bind, Rd.run_pure']
      exact readLane32P_locs5 c o l g
    · split
      · exact readLane64P_locs5 c o l g
      · simp only [Rd.run_bind, Rd.run_pure']
        exact readLane32P_locs5 c o l g

theorem scalesP_go_locs (c : WaveConfig) (o : Operand.Cdna5.Opnd) (scale16 : Bool)
    (use : Nat → Bool) (g : Loc → BitVec 64) :
    ∀ ls, writeSet ((scalesP.go c o scale16 use ls).run g).2 = []
  | [] => rfl
  | l :: ls => by
    have ih := scalesP_go_locs c o scale16 use g ls
    rw [scalesP.go]
    split
    · simp only [Rd.run_bind, Rd.run_pure', writeSet_append, ih, scaleWordP_locs, List.append_nil]
    · simp only [Rd.run_bind, Rd.run_pure', writeSet_append, ih, Exec.writeSet_nil, List.append_nil]

theorem scalesP_locs (c : WaveConfig) (o : Operand.Cdna5.Opnd) (scale16 : Bool)
    (use : Nat → Bool) (g : Loc → BitVec 64) : writeSet ((scalesP c o scale16 use).run g).2 = [] :=
  scalesP_go_locs c o scale16 use g _

/-! ## The destination region -/

/-- A word of a destination region: register `dst + r` (`r < count`), lane `l < 32` in the VGPR
write mask of `g`. -/
def DstCell (c : WaveConfig) (g : Loc → BitVec 64) (dst count : Nat) (x : Loc) : Prop :=
  ∃ r l, r < count ∧ l < 32 ∧ x = .cell (.vgpr (dst + r) l) ∧
    ((vgprWriteMaskP c).run g).getLsbD l = true

/-- The cells a Wave32 matrix result writes: register `r` below the count and lane `l < 32` of
the write mask, when the region is the wave's. -/
theorem resultCells_mem {wm : BitVec 64} {dst count r l : Nat} :
    (r, l) ∈ resultCells c wm dst count ↔
      ownsVgpr c dst count = true ∧ r < count ∧ l < 32 ∧ wm.getLsbD l = true := by
  unfold resultCells
  by_cases h : ownsVgpr c dst count = true
  · simp only [h, ↓reduceIte, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
      Prod.mk.injEq, true_and]
    constructor
    · rintro ⟨r', hr, l', ⟨hl, hw⟩, rfl, rfl⟩
      exact ⟨hr, hl, hw⟩
    · rintro ⟨hr, hl, hw⟩
      exact ⟨r, hr, l, ⟨hl, hw⟩, rfl, rfl⟩
  · simp [h]

/-- Publishing writes output register `r`, lane `l` to VGPR `dst + r`, lane `l`, for the cells
of `resultCells`, after the read reports. -/
theorem publish_writes (c : WaveConfig) (name : String) (out : RjArith.MirrorOut) (dst count : Nat)
    (pre : List Write) (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (publish c name out dst count pre)).run g = .ok r) :
    ∃ v : RjArith.OutOperand out.lanes, outVgpr? out "d" = some v ∧
      r.writes = pre ++ (resultCells c ((vgprWriteMaskP c).run g) dst count).map
        fun (q, l) => Write.word (.vgpr (dst + q) l) (outRegLane v q l) := by
  unfold publish at h
  split at h
  · simp at h
  · rename_i v hv
    simp only [runX_ite, run_gap, run_bindX, run_liftRd, run_pureX] at h
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h
      exact ⟨v, hv, by rw [← h]⟩

theorem publish_frame (c : WaveConfig) (name : String) (out : RjArith.MirrorOut) (dst count : Nat)
    (pre : List Write) (g : Loc → BitVec 64) (r : Result) (hpre : writeSet pre = [])
    (h : (ExceptT.run (publish c name out dst count pre)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, DstCell c g dst count x := by
  obtain ⟨v, -, hw⟩ := publish_writes c name out dst count pre g r h
  intro x hx
  rw [hw, writeSet_append, hpre, List.nil_append] at hx
  simp only [writeSet, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨w, ⟨⟨q, l⟩, hm, rfl⟩, hx⟩ := hx
  simp only [Write.word, Write.locs, List.mem_singleton] at hx
  obtain ⟨-, hq, hl, hwm⟩ := resultCells_mem.1 hm
  exact ⟨q, l, hq, hl, hx, hwm⟩

/-! ## The bridge -/

/-- Unfold the binds, reads and branches of a body-run hypothesis `h` into one goal per path. -/
macro "body_paths" h:ident : tactic =>
  `(tactic| repeat' (first
    | (simp only [run_bindX, run_liftRd, runX_ite, run_pureX] at $h:ident)
    | (split at $h:ident)))

theorem execDense_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror) (instr : Bool)
    (factor result acc : Nat) (packed wide : Bool) (flags ctl : BitVec 64) (dst a b cBase : Nat)
    (constC : Option (BitVec 64)) (aRegs bRegs : Nat) (pre : List Write)
    (extra : List (String × RjArith.Operand)) (g : Loc → BitVec 64) (r : Result)
    (hpre : writeSet pre = [])
    (h : (ExceptT.run (execDense c name m instr factor result acc packed wide flags ctl dst a b
      cBase constC aRegs bRegs pre extra)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, DstCell c g dst result x := by
  unfold execDense at h
  intro x hx
  body_paths h
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq] at h; subst h; simp [hpre, Write.locs] at hx)
    | exact publish_frame c name _ dst result pre g r hpre h x hx

theorem execSparse_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (aRegs bRegs dRegs idxRegs cRegs : Nat) (flags ctl : BitVec 64) (dst a b idx : Nat)
    (pre : List Write) (g : Loc → BitVec 64) (r : Result) (hpre : writeSet pre = [])
    (h : (ExceptT.run (execSparse c name m aRegs bRegs dRegs idxRegs cRegs flags ctl dst a b idx
      pre)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, DstCell c g dst dRegs x := by
  unfold execSparse at h
  intro x hx
  body_paths h
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq] at h; subst h; simp [hpre, Write.locs] at hx)
    | exact publish_frame c name _ dst dRegs pre g r hpre h x hx

/-! ## The body templates -/

/-- The writes of a body under `Diag.addEvents` are its own. -/
theorem addEvents_writes {g : Loc → BitVec 64} {es : List Event} {b : Body} {r : Result}
    (h : (ExceptT.run (Glue.Diag.addEvents es b)).run g = .ok r) :
    ∃ r0, (ExceptT.run b).run g = .ok r0 ∧ r.writes = r0.writes := by
  rw [run_addEvents] at h
  split at h
  · rename_i r0 h0
    simp only [Except.ok.injEq] at h
    exact ⟨r0, h0, by rw [← h]⟩
  · cases h

/-- The resolved VGPR offset of the destination operand of `i`. -/
def dstOf (i : Inst) (g : Loc → BitVec 64) : Option Nat := (offsetP (opnd i.dsts 0)).run g

/-- The dense template writes only words of the destination region (the resolved `vdst`), in
lanes of the VGPR write mask; the static diagnostic only adds an event. -/
theorem denseBody_frame (c : WaveConfig) (entry : String) (m : RjArith.Mirror) (instr : Bool)
    (factor result acc : Nat) (packed : Bool) (flags : BitVec 32 → BitVec 64 → BitVec 64)
    (controls : Vop3p → BitVec 64) (guard : Vop3p → Bool) (regs : Option (Vop3p → Nat × Nat))
    (constWord : Option Bool) (diag : Vop3p → Bool) (i : Inst) (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (denseBody c entry m instr factor result acc packed flags controls guard regs
      constWord diag i)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, ∃ dst, dstOf i g = some dst ∧ DstCell c g dst result x := by
  unfold denseBody at h
  simp only [run_bindX, run_liftRd] at h
  obtain ⟨r0, h0, hw⟩ := addEvents_writes h
  rw [hw]
  clear h hw
  intro x hx
  body_paths h0
  all_goals first
    | (cases h0; done)
    | (simp only [Except.ok.injEq] at h0; subst h0
       simp [rejected, Write.locs, readScalar32P_locs5] at hx)
    | exact ⟨_, by simp only [dstOf]; assumption, execDense_frame c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ g r0 (by simp [readScalar32P_locs5]) h0 x hx⟩

/-- The sparse template writes only words of the destination region (the tied accumulator), in
lanes of the VGPR write mask. -/
theorem sparseBody_frame (c : WaveConfig) (entry : String) (m : RjArith.Mirror)
    (aRegs bRegs dRegs idxRegs cRegs : Nat) (flags : BitVec 32 → BitVec 64 → BitVec 64)
    (controls : Vop3p → BitVec 64) (guard : Vop3p → Bool) (i : Inst) (g : Loc → BitVec 64)
    (r : Result)
    (h : (ExceptT.run (sparseBody c entry m aRegs bRegs dRegs idxRegs cRegs flags controls guard
      i)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, ∃ dst, dstOf i g = some dst ∧ DstCell c g dst dRegs x := by
  unfold sparseBody at h
  intro x hx
  body_paths h
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq] at h; subst h; simp [rejected, Write.locs] at hx)
    | exact ⟨_, by simp only [dstOf]; assumption, execSparse_frame c _ _ _ _ _ _ _ _ _ _ _ _ _ _
        g r (by simp) h x hx⟩

/-- `V_WMMA_F64_16X16X4_F64` writes only words of its 16-register destination region, in lanes
of the VGPR write mask. -/
theorem f64Body_frame (c : WaveConfig) (i : Inst) (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (f64Body c i)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, ∃ dst, dstOf i g = some dst ∧ DstCell c g dst 16 x := by
  unfold f64Body at h
  intro x hx
  body_paths h
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq] at h; subst h; simp [rejected, Write.locs] at hx)
    | exact ⟨_, by simp only [dstOf]; assumption, execDense_frame c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ g r (by simp [readScalar64P_locs5]) h x hx⟩

/-- The block-scaled body writes only words of its destination region (16 registers for F4 32x16,
8 otherwise), in lanes of the VGPR write mask. -/
theorem scaleBody_frame (c : WaveConfig) (i : Inst) (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (scaleBody c i)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, ∃ dst count, dstOf i g = some dst ∧ DstCell c g dst count x := by
  unfold scaleBody at h
  intro x hx
  body_paths h
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq] at h; subst h
       simp [rejected, Write.locs, readScalar32P_locs5] at hx)
    | exact ⟨_, _, by simp only [dstOf]; assumption, execDense_frame c _ _ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ g r (by simp [readScalar32P_locs5, scalesP_locs]) h x hx⟩

/-! ## Every form of the family -/

/-- A form of the WMMA family: a dense or sparse template instance or a hand form. -/
def WmmaForm (f : Form) : Prop :=
  (∃ name entry m instr factor result acc packed flags controls guard regs constWord diag,
    f = denseForm name entry m instr factor result acc packed flags controls guard regs constWord
      diag) ∨
  (∃ name entry m aRegs bRegs dRegs idxRegs cRegs flags controls guard,
    f = sparseForm name entry m aRegs bRegs dRegs idxRegs cRegs flags controls guard) ∨
  f = Families.Cdna5.Wmma.f64Form ∨ f = Families.Cdna5.Wmma.scaleForm

section
-- The template constructors stay folded while matching a table entry against them.
attribute [local irreducible] denseForm sparseForm

/-- Every form of the family table is a template instance or a hand form. -/
theorem table_wmmaForm {k : Nat} {f : Form} (h : Families.Cdna5.Wmma.table k = some f) :
    WmmaForm f := by
  unfold Families.Cdna5.Wmma.table Families.Cdna5.Gen.Wmma.table at h
  unfold WmmaForm
  repeat' split at h
  all_goals
    first
    | (cases h; done)
    | (simp only [Option.some.injEq] at h; subst h
       first
       | exact Or.inl ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
       | exact Or.inr (Or.inl ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩)
       | exact Or.inr (Or.inr (Or.inl rfl))
       | exact Or.inr (Or.inr (Or.inr rfl)))

end

/-- V1 frame of a family form: its body writes only words of the destination region of the
resolved `vdst` (at most 16 registers), in lanes of the VGPR write mask. -/
theorem form_frame {f : Form} (hf : WmmaForm f) : ∃ b, f.kernel = .body b ∧
    ∀ (c : WaveConfig) (i : Inst) (g : Loc → BitVec 64) (r : Result),
      (ExceptT.run (b c i)).run g = .ok r →
        ∀ x ∈ writeSet r.writes, ∃ dst count, dstOf i g = some dst ∧ DstCell c g dst count x := by
  rcases hf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ | rfl | rfl
  · refine ⟨_, rfl, fun c i g r hr x hx => ?_⟩
    obtain ⟨dst, hd, hc⟩ := denseBody_frame c _ _ _ _ _ _ _ _ _ _ _ _ _ i g r hr x hx
    exact ⟨dst, _, hd, hc⟩
  · refine ⟨_, rfl, fun c i g r hr x hx => ?_⟩
    obtain ⟨dst, hd, hc⟩ := sparseBody_frame c _ _ _ _ _ _ _ _ _ _ i g r hr x hx
    exact ⟨dst, _, hd, hc⟩
  · refine ⟨_, rfl, fun c i g r hr x hx => ?_⟩
    obtain ⟨dst, hd, hc⟩ := f64Body_frame c i g r hr x hx
    exact ⟨dst, _, hd, hc⟩
  · exact ⟨_, rfl, fun c i g r hr => scaleBody_frame c i g r hr⟩

/-- Every listed class has a form. -/
theorem table_covers : ∀ k ∈ Families.Cdna5.Wmma.classes,
    (Families.Cdna5.Wmma.table k).isSome = true :=
  fun _ hk => Table.family_covers5 (t := Families.Cdna5.Wmma.table) (by simp [Table.families5]) hk

/-- The V1 frame instantiated for every class of the family: its form exists, and its body
writes only words of the destination region in lanes of the VGPR write mask. -/
theorem classes_frame : ∀ k ∈ Families.Cdna5.Wmma.classes, ∃ f b,
    Families.Cdna5.Wmma.table k = some f ∧ f.kernel = .body b ∧
    ∀ (c : WaveConfig) (i : Inst) (g : Loc → BitVec 64) (r : Result),
      (ExceptT.run (b c i)).run g = .ok r →
        ∀ x ∈ writeSet r.writes, ∃ dst count, dstOf i g = some dst ∧ DstCell c g dst count x := by
  intro k hk
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (table_covers k hk)
  obtain ⟨b, hb, hfr⟩ := form_frame (table_wmmaForm hf)
  exact ⟨f, b, hf, hb, hfr⟩

/-- The cdna5 table resolves every WMMA class to its family form. -/
theorem forms5_eq_table : ∀ k ∈ Families.Cdna5.Wmma.classes,
    Table.forms5 k = Families.Cdna5.Wmma.table k :=
  fun _ hk => Table.forms5_of_family (t := Families.Cdna5.Wmma.table) (by simp [Table.families5]) hk

/-- 41 classes: 39 generated, two hand forms. -/
theorem classes_count : Families.Cdna5.Wmma.classes.length = 41 ∧
    Families.Cdna5.Gen.Wmma.classes.length = 39 := by decide

/-! ## The callback boundary

`Step.Cdna5.executeInstruction` on a body form that is not `S_SET_VGPR_MSB` runs the locked body on
the state with the error and the setreg latch cleared, then raises the causes and applies the
events (`Step.afterBody`). The generic lemmas (`boundary_body`, `boundary_slice`) serve every cdna5
body form; the WMMA corollaries use the family frame. -/

theorem readCell_clearHazard (s : WaveState c) (x : Cell) :
    s.clearSetregVgprMsbHazard.readCell x = s.readCell x := by cases x <;> rfl

/-- Clearing the error and the setreg latch changes no location a body reads. -/
theorem readLoc_clear5 (s : WaveState c) :
    readLoc s.clearExecError.clearSetregVgprMsbHazard = readLoc s := by
  funext l
  cases l with
  | cell x => simp only [readLoc, readCell_clearHazard, readCell_clearExecError]
  | _ => rfl

/-- The callback boundary of a cdna5 body form (not `S_SET_VGPR_MSB`): the locked body succeeds
on the pre-state's locations, and the post-state is its writes on the cleared state with the
causes raised and the events applied. -/
theorem boundary_body {i : Inst} {s t : WaveState c} {e : Effects} {al : List Allow} {f : Form}
    {b : WaveConfig → Inst → Body} (hf : Table.forms5 i.cls = some f) (hb : f.kernel = .body b)
    (hm : f.setVgprMsb = false)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) :
    ∃ r, (ExceptT.run (Step.Cdna5.lockedBody f i (b c i))).run (readLoc s) = .ok r ∧
      t = Step.afterBody (applyWrites s.clearExecError.clearSetregVgprMsbHazard r.writes) r := by
  unfold Step.Cdna5.executeInstruction at h
  rw [hf] at h
  cases hw : Step.Cdna5.wrongFamily c with
  | some g => simp only [hw] at h; cases h
  | none =>
    simp only [hw] at h
    rw [Step.Cdna5.executeLocked_run f i s (by simp [hm])] at h
    simp only [Step.Cdna5.runKernel, hb] at h
    split at h
    · cases h
    · rename_i t' r hrun
      simp only [Outcome.done.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      obtain ⟨hr, rfl⟩ := runBody_ok_iff.1 hrun
      rw [readLoc_clear5] at hr
      exact ⟨r, hr, rfl⟩

/-- Slice factoring at the cdna5 callback boundary: the post-state of a body form is the slice
execution of its locked body on the cleared state, with the causes raised and the events
applied. -/
theorem boundary_slice {i : Inst} {s t : WaveState c} {e : Effects} {al : List Allow} {f : Form}
    {b : WaveConfig → Inst → Body} (hf : Table.forms5 i.cls = some f) (hb : f.kernel = .body b)
    (hm : f.setVgprMsb = false)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) :
    ∃ r, t = Step.afterBody (applyWrites s.clearExecError.clearSetregVgprMsbHazard
      (execSlice (Step.Cdna5.lockedBody f i (b c i)).eff
        (project s.clearExecError.clearSetregVgprMsbHazard
          (Step.Cdna5.lockedBody f i (b c i)).eff))) r := by
  obtain ⟨r, hr, rfl⟩ := boundary_body hf hb hm h
  rw [← readLoc_clear5 s] at hr
  have h1 := runBody_eq_slice hr
  rw [(runBody_ok_iff.2 ⟨hr, rfl⟩), Except.ok.injEq, Prod.mk.injEq] at h1
  exact ⟨r, by rw [h1.1]⟩

theorem preserveSccP_valu5 (dsts : List Operand.Cdna5.Opnd) (g : Loc → BitVec 64) :
    (Operand.Cdna5.preserveSccP false dsts).run g = false := by
  unfold Operand.Cdna5.preserveSccP
  split <;> rfl

/-- The cdna5 locked body of a non-SALU form adds no write to the body's (no TTMP SCC
restore). -/
theorem lockedBody_valu_frame (f : Form) (i : Inst) (body : Body) (g : Loc → BitVec 64)
    (P : Loc → Prop) (r : Result) (hs : f.isSalu = false)
    (hb : ∀ r', (ExceptT.run body).run g = .ok r' → ∀ x ∈ writeSet r'.writes, P x)
    (h : (ExceptT.run (Step.Cdna5.lockedBody f i body)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, P x := by
  intro x hx
  simp only [Step.Cdna5.lockedBody, hs, run_bindX, run_liftRd, preserveSccP_valu5,
    Bool.false_eq_true, ↓reduceIte, run_pureX, List.append_nil] at h
  split at h
  · rename_i r' hr'
    simp only [Except.ok.injEq] at h
    subst h
    exact hb r' hr' x hx
  · cases h

/-- A VGPR word of a lane in the VGPR write mask of `g`. -/
def MaskCell (c : WaveConfig) (g : Loc → BitVec 64) (x : Loc) : Prop :=
  ∃ reg l, x = .cell (.vgpr reg l) ∧ ((vgprWriteMaskP c).run g).getLsbD l = true

theorem DstCell.mask {g : Loc → BitVec 64} {dst count : Nat} {x : Loc}
    (h : DstCell c g dst count x) : MaskCell c g x := by
  obtain ⟨r, l, -, -, rfl, hl⟩ := h
  exact ⟨_, l, rfl, hl⟩

/-- A WMMA form is a VALU body form that is not `S_SET_VGPR_MSB`. -/
theorem wmmaForm_flags {f : Form} (hf : WmmaForm f) : f.isSalu = false ∧ f.setVgprMsb = false := by
  rcases hf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- Slice factoring: a WMMA class at the callback boundary of `Table.forms5` runs as the slice
execution of its locked body. -/
theorem wmma_eq_slice {i : Inst} {s t : WaveState c} {e : Effects} {al : List Allow} {f : Form}
    (hk : i.cls ∈ Families.Cdna5.Wmma.classes) (hf : Families.Cdna5.Wmma.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) :
    ∃ b r, f.kernel = .body b ∧ t = Step.afterBody (applyWrites
      s.clearExecError.clearSetregVgprMsbHazard (execSlice (Step.Cdna5.lockedBody f i (b c i)).eff
        (project s.clearExecError.clearSetregVgprMsbHazard
          (Step.Cdna5.lockedBody f i (b c i)).eff))) r := by
  obtain ⟨b, hb, -⟩ := form_frame (table_wmmaForm hf)
  obtain ⟨r, hr⟩ := boundary_slice (by rw [forms5_eq_table _ hk, hf]) hb
    (wmmaForm_flags (table_wmmaForm hf)).2 h
  exact ⟨b, r, hb, hr⟩

/-- At the callback boundary of `Table.forms5`, a WMMA class changes only VGPR words of lanes in
the VGPR write mask: every other cell keeps its value. -/
theorem wmma_unchanged {i : Inst} {s t : WaveState c} {e : Effects} {al : List Allow} {f : Form}
    (hk : i.cls ∈ Families.Cdna5.Wmma.classes) (hf : Families.Cdna5.Wmma.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) {x : Cell}
    (hx : ¬ MaskCell c (readLoc s) (.cell x)) : t.readCell x = s.readCell x := by
  obtain ⟨b, hb, hfr⟩ := form_frame (table_wmmaForm hf)
  obtain ⟨hs, hm⟩ := wmmaForm_flags (table_wmmaForm hf)
  obtain ⟨r, hr, rfl⟩ := boundary_body (by rw [forms5_eq_table _ hk, hf]) hb hm h
  rw [Step.afterBody, readCell_applyEvents, readCell_raiseAluCauses]
  refine (readCell_applyWrites ?_).trans (by rw [readCell_clearHazard, readCell_clearExecError])
  intro hmem
  refine hx (lockedBody_valu_frame f i _ _ (MaskCell c (readLoc s)) r hs ?_ hr _ hmem)
  intro r' hr' y hy
  obtain ⟨dst, count, -, hd⟩ := hfr c i _ r' hr' y hy
  exact hd.mask

/-- At the callback boundary, a lane outside the VGPR write mask keeps its value in every VGPR
(EXEC is not consulted). -/
theorem wmma_inactive {i : Inst} {s t : WaveState c} {e : Effects} {al : List Allow} {f : Form}
    (hk : i.cls ∈ Families.Cdna5.Wmma.classes) (hf : Families.Cdna5.Wmma.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) {l : Nat}
    (hl : ((vgprWriteMaskP c).run (readLoc s)).getLsbD l = false) (reg : Nat) :
    t.readCell (.vgpr reg l) = s.readCell (.vgpr reg l) := by
  refine wmma_unchanged hk hf h ?_
  rintro ⟨reg', l', hx, hm⟩
  simp only [Loc.cell.injEq, Cell.vgpr.injEq] at hx
  obtain ⟨-, rfl⟩ := hx
  rw [hl] at hm
  cases hm

/-- At the callback boundary, every cell other than a VGPR word keeps its value. -/
theorem wmma_scalar_unchanged {i : Inst} {s t : WaveState c} {e : Effects} {al : List Allow}
    {f : Form} (hk : i.cls ∈ Families.Cdna5.Wmma.classes)
    (hf : Families.Cdna5.Wmma.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) {x : Cell}
    (hx : ∀ r l, x ≠ .vgpr r l) : t.readCell x = s.readCell x :=
  wmma_unchanged hk hf h (by
    rintro ⟨r, l, hxx, -⟩
    simp only [Loc.cell.injEq] at hxx
    exact hx r l hxx)

/-- SCC (STATUS), VCC and EXEC are unchanged at the callback boundary: a WMMA class declares
none of them. -/
theorem wmma_scc_vcc_exec {i : Inst} {s t : WaveState c} {e : Effects} {al : List Allow}
    {f : Form} (hk : i.cls ∈ Families.Cdna5.Wmma.classes)
    (hf : Families.Cdna5.Wmma.table i.cls = some f)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) :
    t.readCell .status = s.readCell .status ∧
      (∀ hi, t.readCell (c.vccCell hi) = s.readCell (c.vccCell hi)) ∧
      t.readCell .execLo = s.readCell .execLo ∧ t.readCell .execHi = s.readCell .execHi := by
  refine ⟨wmma_scalar_unchanged hk hf h (by intro r l hx; cases hx), fun hi => ?_,
    wmma_scalar_unchanged hk hf h (by intro r l hx; cases hx),
    wmma_scalar_unchanged hk hf h (by intro r l hx; cases hx)⟩
  refine wmma_scalar_unchanged hk hf h ?_
  intro r l hx
  unfold WaveConfig.vccCell at hx
  split at hx
  · cases hx
  · split at hx <;> cases hx

/-! ## Register counts against the mirror frames -/

open RjArith.Amdgpu.Matrix (mixedRegs) in
/-- Every legal F8F6F4 format pair of the 16x16x128 forms (A and B formats 0-4; the generated
guard rejects the others): the A/B registers the body reads (`registers_for`) are the mirror's
`mixedRegs ⟨16, 0⟩ controls`. -/
theorem regsMixed_eq_mixedRegs (f : Vop3p) (ha : aFmt f < 5) (hb : bFmt f < 5) :
    regsMixed f = (mixedRegs ⟨16, 0⟩ (ctlMixed f) true, mixedRegs ⟨16, 0⟩ (ctlMixed f) false) := by
  have key : ∀ a, a < 5 → ∀ b, b < 5 → ∀ n h : Bool,
      (registersFor a * 1, registersFor b) =
        (mixedRegs ⟨16, 0⟩ (BitVec.ofNat 64 (a ||| (b <<< 3)) ||| signs n h) true,
          mixedRegs ⟨16, 0⟩ (BitVec.ofNat 64 (a ||| (b <<< 3)) ||| signs n h) false) := by
    decide +kernel
  exact key _ ha _ hb _ _

open RjArith.Amdgpu.Matrix (mixedRegs) in
/-- The FP4 32x16 form: 16 A and 8 B registers, the mirror's `mixedRegs ⟨32, 0⟩` for any
controls. -/
theorem regsF4_eq_mixedRegs (f : Vop3p) (ctl : BitVec 64) :
    regsF4 f = (mixedRegs ⟨32, 0⟩ ctl true, mixedRegs ⟨32, 0⟩ ctl false) := by
  simp [regsF4, registersFor, mixedRegs, RjArith.Amdgpu.Matrix.mixedFormatCodes,
    RjArith.Matrix.matrixFormatBits]

open RjArith.Amdgpu.Matrix (mixedRegs) in
/-- The block-scaled 16x16x128 forms: for every legal matrix/scale format pair
(`Decode.Cdna5.wmmaFmtPairLegal`), sign bits, scale halves and block (32: SCALE, 16: SCALE16), the
A/B registers the body reads are the mirror's `mixedRegs ⟨16, block⟩ controls`. -/
theorem scale_regs_eq_mixedRegs : ((List.range 5).all fun ma => (List.range 5).all fun mb =>
    (List.range 3).all fun sa => (List.range 3).all fun sb =>
      !Decode.Cdna5.wmmaFmtPairLegal ma mb sa sb ||
        ([false, true].all fun n => [false, true].all fun h => (List.range 2).all fun ah =>
          (List.range 2).all fun bh => [32, 16].all fun block =>
            (registersFor ma, registersFor mb) ==
              (mixedRegs ⟨16, block⟩ (scaleCtl false ma mb (signs n h) sa sb ah bh) true,
                mixedRegs ⟨16, block⟩ (scaleCtl false ma mb (signs n h) sa sb ah bh) false)))
    = true := by
  decide +kernel

open RjArith.Amdgpu.Matrix (mixedRegs) in
/-- The block-scaled F4 32x16 forms read 16 A and 8 B registers, the mirror's
`mixedRegs ⟨32, block⟩` for any controls. -/
theorem scale_wide_regs_eq_mixedRegs (block : Nat) (ctl : BitVec 64) :
    ((16 : Nat), (8 : Nat)) = (mixedRegs ⟨32, block⟩ ctl true, mixedRegs ⟨32, block⟩ ctl false) := by
  simp [mixedRegs, RjArith.Amdgpu.Matrix.mixedFormatCodes, RjArith.Matrix.matrixFormatBits]

/-- The legal block-scaled format combinations (`wmmaFmtPairLegal`, which the decoder checks):
the 25 matrix format pairs with both scale formats 0, 16 with one non-zero scale format on an FP4
operand whose partner is not FP4, and 2 with equal non-zero scale formats on two FP4 operands. -/
theorem scale_pairs_count : ((List.range 5).flatMap fun ma => (List.range 5).flatMap fun mb =>
    (List.range 3).flatMap fun sa => ((List.range 3).filter fun sb =>
      Decode.Cdna5.wmmaFmtPairLegal ma mb sa sb).map fun sb => (ma, mb, sa, sb)).length = 43 := by
  decide

/-! ## Guards -/

open RjIsa.Verify.ExecCdna5Pilot

/-- The words of a VOP3P matrix instruction of class `cls` (`Vop3pMachineInst`): opcode `op`,
`neg`/`neg_hi`, VGPR operands `vdst`, `src0`, `src1`, `src2` (VGPRs `256 + r` in the source
fields); issued through the decoder (`dec`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/machine_insts.h:80-93 @ e74d2436 -/
def wmma (cls op neg negHi vdst a b c2 : Nat) : Inst :=
  { cls,
    words := #[BitVec.ofNat 32 (0xCC000000 + op * 2 ^ 16 + negHi * 2 ^ 8 + vdst),
               BitVec.ofNat 32 ((256 + a) + (256 + b) * 2 ^ 9 + (256 + c2) * 2 ^ 18 + neg * 2 ^ 29)] }

/-- The events and the post-state of one issue (none on a gap). -/
def issued (i : Inst) (s : WaveState cfg) : Option (WaveState cfg × List Event) :=
  match Step.Cdna5.issue cfg i s with
  | .done t fx _ => some (t, fx.events)
  | .gap _ => none

/-- The undefined-behaviour reports of `es`. -/
def ubs (es : List Event) : List String :=
  es.filterMap fun | .undefinedBehavior r => some r | _ => none

-- The decoder agrees with the hand-built V_WMMA_I32_16X16X64_IU8 (class 1232, opcode 114).
#guard ((decoded (wmma 1232 114 0 0 0 16 24 32)).map fun d => (d.cls, d.words.size)) ==
  some (1232, 2)
-- V_WMMA_I32_16X16X64_IU8 with neg_hi set reports the IU modifier diagnostic once (and still runs:
-- the report changes nothing); neg[2] too; neg[1:0] (the A/B signs) does not.
#guard ((issued (dec (wmma 1232 114 0 1 0 16 24 32)) s0).map fun (_, es) => ubs es) ==
  some [iuModifiers]
#guard ((issued (dec (wmma 1232 114 4 0 0 16 24 32)) s0).map fun (_, es) => ubs es) ==
  some [iuModifiers]
#guard ((issued (dec (wmma 1232 114 3 0 0 16 24 32)) s0).map fun (_, es) => ubs es) == some []
-- Without EXEC there is no report.
#guard ((issued (dec (wmma 1232 114 0 1 0 16 24 32)) { s0 with exec := 0 }).map
  fun (_, es) => ubs es) == some []
-- All-ones IU8 A and B (signed by neg[1:0] = 3: -1 * -1) sum 64 products into every D word.
#guard match issued (dec (wmma 1232 114 3 0 0 16 24 32))
    ((List.range 16).foldl (fun s r => fill s (16 + r) fun _ => 0xFFFFFFFF) s0) with
  | some (t, _) => lane t 0 0 == 64 && lane t 7 31 == 64 && t.pc == 8
  | none => false
-- V_WMMA_F32_16X16X4_F32 (class 1213, opcode 93): A = B = 1.0, C = 0: every D word is 4.0.
#guard ((decoded (wmma 1213 93 0 0 0 16 24 32)).map fun d => d.cls) == some 1213
#guard match issued (dec (wmma 1213 93 0 0 0 16 24 32))
    ((List.range 4).foldl (fun s r => fill (fill s (16 + r) fun _ => 0x3F800000) (24 + r)
      fun _ => 0x3F800000) s0) with
  | some (t, es) => lane t 0 0 == 0x40800000 && lane t 7 31 == 0x40800000 && ubs es == []
  | none => false

-- V_WMMA_F64_16X16X4_F64 (class 1259, gfx1251; the gfx1250 corpus has no record of it), issued
-- with its operands: A = B = 1.0 (FP64: low word 0, high word 0x3FF00000), C = 0: every D
-- element is 4.0 (high word 0x40100000); without all 32 lanes in EXEC it reports
-- UnsupportedOperandValue and writes nothing.
def wmmaF64 : Inst :=
  { cls := 1259, words := (wmma 1259 91 0 0 0 16 24 32).words,
    srcs := [Operand.Cdna5.Opnd.reg .src 64 (256 + 16) .src0,
             Operand.Cdna5.Opnd.reg .src 64 (256 + 24) .src1,
             Operand.Cdna5.Opnd.reg .src 64 (256 + 32) .src2],
    dsts := [Operand.Cdna5.Opnd.reg .vgpr 64 0 .dst] }
def f64In : WaveState cfg :=
  ((List.range 4).map (16 + ·) ++ (List.range 4).map (24 + ·)).foldl
    (fun s r => fill s r fun _ => if r % 2 == 1 then 0x3FF00000 else 0) s0
#guard match issued wmmaF64 f64In with
  | some (t, es) => lane t 0 0 == 0 && lane t 1 0 == 0x40100000 && lane t 15 31 == 0x40100000 &&
      t.execError.isNone && ubs es == []
  | none => false
#guard match issued wmmaF64 { f64In with exec := 0xFFFF } with
  | some (t, _) => t.execError.isSome && lane t 1 0 == 0
  | none => false

-- `inline_word<Bf16>`: FP16 1.0 (selector 242) is 0x3C00 in both halves, BF16 1.0 is 0x3F80;
-- an integer inline (1, selector 129) keeps its low half; FP16 -0.5 (selector 241) is 0xB800.
#guard inlineWord false 0x3F800000 242 == 0x3C003C00
#guard inlineWord true 0x3F800000 242 == 0x3F803F80
#guard inlineWord false 1 129 == 0x00010001
#guard inlineWord false 0xBF000000 241 == 0xB800B800

end RjIsa.Verify.Cdna5Wmma
