-- SPDX-License-Identifier: MIT
import RjIsa.Verify.ExecPilot
import RjIsa.Exec.Table

/-!
# Lemmas about the MFMA family (U-MFMA)

V1 lemmas per glue shape: the dense template `Glue.Mfma.denseBody` (38 generated forms), the
sparse template `Glue.Mfma.sparseBody` (28 generated forms) and the block-scaled hand body
`Hand.Cdna4.Mfma.scaleBody` (716, 717), instantiated for every form of
`RjIsa.Exec.Families.Mfma.table`.

* Reads write nothing: the accumulator selector and the constant accumulator reads report errors
  only (`resolveAccP_locs`, `readScalar64P_locs`).
* Writes ⊆ the ExecSpec write set: a matrix body writes only words of its destination region,
  registers `dst + r` (`r` below the result register count) in lanes of the VGPR write mask
  (`DstCell`; `publish_frame`, `execDense_frame`, `execSparse_frame`, `denseBody_frame`,
  `sparseBody_frame`, `scaleBody_frame`, `form_frame`, `classes_frame`).
* Lanes outside the write mask unchanged, and SCC, VCC and EXEC unchanged (an MFMA class declares
  none of them): at the callback boundary every cell other than a VGPR word of a write-mask lane
  keeps its value (`mfma_unchanged`, `mfma_inactive`, `mfma_scalar_unchanged`, `mfma_scc_vcc_exec`).
  EXEC plays no part: the lemma holds for lanes outside EXEC that are in the write mask too.
* Slice factoring: an MFMA class at the callback boundary runs as its slice (`mfma_eq_slice`,
  instantiating `exec_eq_slice`).
* Lane maps: the CBSZ/ABID/BLGP lane maps stay inside the wave (`aSourceLane_lt`,
  `permuteBLane_lt`), CBSZ 0 is the identity (`aSourceLane_cbsz_zero`), and the observation masks
  they induce are never empty (`permutedLaneMask_ne_zero`, `aLanesPerm_ne_zero`,
  `aLanesPerm16_ne_zero`, `bLanesPerm_ne_zero`), so a region read returns the same registers
  under any of them (`readRegionP_mask`) and the dense helper does not depend on them
  (`execDense_lanes`). Output register `r`, lane `l` is written to VGPR `dst + r`, lane `l`
  (`resultCells_mem`, `publish_writes`).
-/

namespace RjIsa.Exec.Mfma

open RjIsa.Operand RjIsa.Exec RjIsa.Glue.Mfma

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

theorem resolveAccP_locs (c : WaveConfig) (dst : Nat) (src2 : Opnd) (g : Loc → BitVec 64) :
    writeSet ((resolveAccP c dst src2).run g).2.2 = [] := by
  unfold resolveAccP
  dsimp only
  split
  · rfl
  · split
    · rfl
    · have h := readScalar32P_locs c src2 g
      simp only [Rd.run_bind]
      revert h
      cases (readScalar32P c src2).run g
      intro h
      exact h

/-! ## The destination region -/

/-- A word of a destination region: register `dst + r` (`r < count`), lane `l < 64` in the VGPR
write mask of `g`. -/
def DstCell (c : WaveConfig) (g : Loc → BitVec 64) (dst count : Nat) (x : Loc) : Prop :=
  ∃ r l, r < count ∧ l < 64 ∧ x = .cell (.vgpr (dst + r) l) ∧
    ((vgprWriteMaskP c).run g).getLsbD l = true

/-- The cells a matrix result writes: register `r` below the count and lane `l` of the write
mask, when the region is the wave's. -/
theorem resultCells_mem {wm : BitVec 64} {dst count r l : Nat} :
    (r, l) ∈ resultCells c wm dst count ↔
      ownsVgpr c dst count = true ∧ r < count ∧ l < 64 ∧ wm.getLsbD l = true := by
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

/-! ## The execution helpers -/

theorem execDense_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror) (instr : Bool)
    (factor result : Nat) (wide : Bool) (flags ctl : BitVec 64) (dst a b cBase : Nat)
    (constC : Option (BitVec 64)) (aLanes bLanes : BitVec 64) (aRegs bRegs : Nat)
    (pre : List Write) (extra : List (String × RjArith.Operand)) (g : Loc → BitVec 64)
    (r : Result) (hpre : writeSet pre = [])
    (h : (ExceptT.run (execDense c name m instr factor result wide flags ctl dst a b cBase constC
      aLanes bLanes aRegs bRegs pre extra)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, DstCell c g dst result x := by
  unfold execDense at h
  cases constC <;>
  · simp only [run_bindX, run_liftRd, runX_ite, run_pureX] at h
    intro x hx
    split at h
    · simp only [Except.ok.injEq] at h; subst h; simp [hpre] at hx
    · split at h
      · simp only [Except.ok.injEq] at h; subst h; simp [hpre, Write.locs] at hx
      · split at h
        · rename_i out? _
          cases out? with
          | none =>
            simp only [run_pureX, Except.ok.injEq] at h; subst h; simp [hpre, Write.locs] at hx
          | some out => exact publish_frame c name out dst result pre g r hpre h x hx
        · cases h

theorem execSparse_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (aRegs bRegs dRegs idxRegs : Nat) (flags ctl : BitVec 64) (dst a b idx : Nat)
    (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (execSparse c name m aRegs bRegs dRegs idxRegs flags ctl dst a b idx)).run g
      = .ok r) :
    ∀ x ∈ writeSet r.writes, DstCell c g dst dRegs x := by
  unfold execSparse at h
  simp only [run_bindX, run_liftRd, runX_ite, run_pureX] at h
  intro x hx
  split at h
  · simp only [Except.ok.injEq] at h; subst h; simp [Write.locs] at hx
  · split at h
    · rename_i out? _
      cases out? with
      | none => simp only [run_pureX, Except.ok.injEq] at h; subst h; simp [Write.locs] at hx
      | some out => exact publish_frame c name out dst dRegs [] g r rfl h x hx
    · cases h

/-! ## The body templates -/

/-- The dense template writes only words of the destination region `mmaBaseP` resolves, in
lanes of the VGPR write mask. -/
theorem denseBody_frame (c : WaveConfig) (entry : String) (m : RjArith.Mirror) (instr : Bool)
    (factor result : Nat) (mixed f64 : Bool) (flags : BitVec 32 → BitVec 64 → BitVec 64)
    (controls aLanes bLanes : Nat → Nat → Nat → BitVec 64) (i : Decode.DecodedInst)
    (vdst src0 src1 src2 : Opnd) (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (denseBody c entry m instr factor result mixed f64 flags controls aLanes
      bLanes i vdst src0 src1 src2)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, DstCell c g
      ((mmaBaseP c (dstBase vdst.ev (Cdna4.fieldOf i "acc_cd")) .dst).run g) result x := by
  unfold denseBody at h
  simp only [run_bindX, run_liftRd, runX_ite, run_pureX] at h
  have hacc := resolveAccP_locs c ((mmaBaseP c (dstBase vdst.ev (Cdna4.fieldOf i "acc_cd")) .dst).run g)
    src2 g
  revert h hacc
  generalize (resolveAccP c _ src2).run g = acc
  obtain ⟨s2, k, ws⟩ := acc
  intro h hacc
  simp only at hacc h
  intro x hx
  repeat' split at h
  all_goals first
    | (simp only [Except.ok.injEq] at h; subst h; simp [hacc, Write.locs] at hx)
    | exact execDense_frame c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g r
        (by simp [hacc, readScalar64P_locs]) h x hx

/-- The sparse template writes only words of the destination region (the tied accumulator), in
lanes of the VGPR write mask. -/
theorem sparseBody_frame (c : WaveConfig) (entry : String) (m : RjArith.Mirror)
    (aRegs bRegs dRegs idxRegs : Nat) (i : Decode.DecodedInst) (vdst src0 src1 src2 : Opnd)
    (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (sparseBody c entry m aRegs bRegs dRegs idxRegs i vdst src0 src1 src2)).run g
      = .ok r) :
    ∀ x ∈ writeSet r.writes, DstCell c g
      ((mmaBaseP c (dstBase vdst.ev (Cdna4.fieldOf i "acc_cd")) .dst).run g) dRegs x := by
  unfold sparseBody at h
  simp only [run_bindX, run_liftRd] at h
  exact execSparse_frame c _ _ _ _ _ _ _ _ _ _ _ _ g r h

open Hand.Cdna4.Mfma in
/-- The block-scaled body writes only words of the destination region (GPR indexing with the
destination operand's role), in lanes of the VGPR write mask. -/
theorem scaleBody_frame (c : WaveConfig) (entry : String) (m : RjArith.Mirror) (result : Nat)
    (i : Decode.DecodedInst) (vdst src0 src1 src2 scale0 scale1 : Opnd) (g : Loc → BitVec 64)
    (r : Result)
    (h : (ExceptT.run (scaleBody c entry m result i vdst src0 src1 src2 scale0 scale1)).run g
      = .ok r) :
    ∀ x ∈ writeSet r.writes, DstCell c g
      ((mmaBaseP c (dstBase vdst.ev (Cdna4.fieldOf i "acc_cd")) vdst.role).run g) result x := by
  unfold scaleBody at h
  simp only [run_bindX, run_liftRd, runX_ite, run_pureX] at h
  have hacc := resolveAccP_locs c (dstBase vdst.ev (Cdna4.fieldOf i "acc_cd")) src2 g
  revert h hacc
  generalize (resolveAccP c _ src2).run g = acc
  obtain ⟨s2, k, ws⟩ := acc
  intro h hacc
  simp only at hacc h
  intro x hx
  repeat' split at h
  all_goals first
    | (simp only [Except.ok.injEq] at h; subst h; simp [hacc, Write.locs] at hx)
    | exact execDense_frame c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g r
        (by simp [hacc]) h x hx

/-! ## Every form of the family -/

/-- A form of the MFMA family: a dense or sparse template instance or a block-scaled form. -/
def MfmaForm (f : Cdna4.Form) : Prop :=
  (∃ name entry m instr factor result mixed f64 flags controls aLanes bLanes,
    f = denseForm name entry m instr factor result mixed f64 flags controls aLanes bLanes) ∨
  (∃ name entry m aRegs bRegs dRegs idxRegs,
    f = sparseForm name entry m aRegs bRegs dRegs idxRegs) ∨
  (∃ name entry m result, f = Hand.Cdna4.Mfma.scaleForm name entry m result)

section
-- The template constructors stay folded while matching a table entry against them, so a dense
-- entry does not unify with the sparse template by unfolding both bodies.
attribute [local irreducible] denseForm sparseForm Hand.Cdna4.Mfma.scaleForm

/-- Every form of the family table is a template instance or a block-scaled form. -/
theorem table_mfmaForm {k : Nat} {f : Cdna4.Form} (h : Families.Mfma.table k = some f) :
    MfmaForm f := by
  unfold Families.Mfma.table Gen.Cdna4.Mfma.table at h
  unfold MfmaForm
  repeat' split at h
  all_goals
    first
    | (cases h; done)
    | (simp only [Option.some.injEq] at h; subst h
       first
       | exact Or.inl ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
       | exact Or.inr (Or.inl ⟨_, _, _, _, _, _, _, rfl⟩)
       | exact Or.inr (Or.inr ⟨_, _, _, _, rfl⟩))

end

/-- V1 frame of a family form: its callback writes only words of one destination region of at
most 16 registers, in lanes of the VGPR write mask. -/
theorem form_frame {f : Cdna4.Form} (hf : MfmaForm f) (c : WaveConfig) (i : Decode.DecodedInst)
    (g : Loc → BitVec 64) (r : Result) (hr : (ExceptT.run (f.callback c i)).run g = .ok r) :
    ∃ dst count, ∀ x ∈ writeSet r.writes, DstCell c g dst count x := by
  rcases hf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, rfl⟩
  · exact ⟨_, _, denseBody_frame c _ _ _ _ _ _ _ _ _ _ _ i _ _ _ _ g r hr⟩
  · exact ⟨_, _, sparseBody_frame c _ _ _ _ _ _ i _ _ _ _ g r hr⟩
  · exact ⟨_, _, scaleBody_frame c _ _ _ i _ _ _ _ _ _ g r hr⟩

/-- Every listed class has a form. -/
theorem table_covers : ∀ k ∈ Families.Mfma.classes, (Families.Mfma.table k).isSome = true := by
  intro k hk
  have : Families.Mfma.classes.all (fun k => (Families.Mfma.table k).isSome) = true := by decide
  exact List.all_eq_true.1 this k hk

/-- The V1 frame instantiated for every class of the family: its form exists, and its callback
writes only words of one destination region in lanes of the VGPR write mask. -/
theorem classes_frame : ∀ k ∈ Families.Mfma.classes, ∃ f, Families.Mfma.table k = some f ∧
    ∀ (c : WaveConfig) (i : Decode.DecodedInst) (g : Loc → BitVec 64) (r : Result),
      (ExceptT.run (f.callback c i)).run g = .ok r →
        ∃ dst count, ∀ x ∈ writeSet r.writes, DstCell c g dst count x := by
  intro k hk
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (table_covers k hk)
  exact ⟨f, hf, form_frame (table_mfmaForm hf)⟩

/-! ## The callback boundary -/

/-- The production table resolves every MFMA class to its family form. -/
theorem forms_eq_table : ∀ k ∈ Families.Mfma.classes, Table.forms k = Families.Mfma.table k := by
  intro k hk
  simp only [Families.Mfma.classes, Gen.Cdna4.Mfma.classes, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hk
  repeat (rcases hk with rfl | hk; · rfl)

/-- The callback boundary through the slice, for any execution table: the post-state of
`executeInstruction` is the slice execution of the locked body, with the reported ALU causes
raised and the events applied (`Step.afterBody`). -/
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

/-- Slice factoring: an MFMA class at the callback boundary of `Table.forms` runs as the slice
execution of its locked body. -/
theorem mfma_eq_slice {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna4.Form} (hk : i.cls ∈ Families.Mfma.classes)
    (hf : Families.Mfma.table i.cls = some f)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) :
    ∃ r : Result, t = Step.afterBody (applyWrites s (execSlice (Step.lockedBody c f i).eff
      (project s (Step.lockedBody c f i).eff))) r := by
  obtain ⟨f', r, hf', ht⟩ := executeInstruction_eq_slice_table h
  rw [forms_eq_table _ hk, hf, Option.some.injEq] at hf'
  subst hf'
  exact ⟨r, ht⟩

/-- A VGPR word of a lane in the VGPR write mask of `g`. -/
def MaskCell (c : WaveConfig) (g : Loc → BitVec 64) (x : Loc) : Prop :=
  ∃ reg l, x = .cell (.vgpr reg l) ∧ ((vgprWriteMaskP c).run g).getLsbD l = true

theorem DstCell.mask {g : Loc → BitVec 64} {dst count : Nat} {x : Loc}
    (h : DstCell c g dst count x) : MaskCell c g x := by
  obtain ⟨r, l, -, -, rfl, hl⟩ := h
  exact ⟨_, l, rfl, hl⟩

theorem MfmaForm.isSalu {f : Cdna4.Form} (hf : MfmaForm f) : f.isSalu = false := by
  rcases hf with ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, rfl⟩ <;> rfl

theorem preserveSccP_valu (dsts : List Opnd) (g : Loc → BitVec 64) :
    (preserveSccP false dsts).run g = false := by
  unfold preserveSccP
  split <;> rfl

/-- `execute_instruction_locked` of a non-SALU body adds no write to the body's: it clears the
error (nothing else for a discarded VALU result) and preserves no SCC. -/
theorem lockedX_valu_frame (c : WaveConfig) (isValu : Bool) (dsts : List Opnd) (body : Body)
    (g : Loc → BitVec 64) (P : Loc → Prop) (r : Result)
    (hb : ∀ r', (ExceptT.run body).run g = .ok r' → ∀ x ∈ writeSet r'.writes, P x)
    (h : (ExceptT.run (Step.lockedX c isValu false dsts body)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, P x := by
  simp only [Step.lockedX, run_bindX, run_liftRd, runX_ite, run_pureX, preserveSccP_valu] at h
  intro x hx
  split at h
  · simp only [Except.ok.injEq] at h; subst h; simp [Write.locs] at hx
  · split at h
    · rename_i r' hr'
      simp only [Except.ok.injEq] at h; subst h
      simp only [writeSet_cons, Write.locs, List.nil_append, Bool.false_eq_true,
        ↓reduceIte, List.append_nil] at hx
      exact hb r' hr' x hx
    · cases h

/-- At the callback boundary of `Table.forms`, an MFMA class changes only VGPR words of lanes in
the VGPR write mask: every other cell keeps its value. -/
theorem mfma_unchanged {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna4.Form} (hk : i.cls ∈ Families.Mfma.classes)
    (hf : Families.Mfma.table i.cls = some f)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) {x : Cell}
    (hx : ¬ MaskCell c (readLoc s) (.cell x)) : t.readCell x = s.readCell x := by
  unfold Step.executeInstruction at h
  rw [forms_eq_table _ hk, hf] at h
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
    rw [Step.lockedBody, (table_mfmaForm hf).isSalu] at hr
    refine hx (lockedX_valu_frame c _ _ _ _ (MaskCell c (readLoc s)) r ?_ hr _ hm)
    intro r' hr' y hy
    obtain ⟨dst, count, hd⟩ := form_frame (table_mfmaForm hf) c i _ r' hr'
    exact (hd y hy).mask

/-- At the callback boundary, a lane outside the VGPR write mask keeps its value in every VGPR
(EXEC is not consulted). -/
theorem mfma_inactive {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna4.Form} (hk : i.cls ∈ Families.Mfma.classes)
    (hf : Families.Mfma.table i.cls = some f)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) {l : Nat}
    (hl : ((vgprWriteMaskP c).run (readLoc s)).getLsbD l = false) (reg : Nat) :
    t.readCell (.vgpr reg l) = s.readCell (.vgpr reg l) := by
  refine mfma_unchanged hk hf h ?_
  rintro ⟨reg', l', hx, hm⟩
  simp only [Loc.cell.injEq, Cell.vgpr.injEq] at hx
  obtain ⟨-, rfl⟩ := hx
  rw [hl] at hm
  cases hm

/-- At the callback boundary, every cell other than a VGPR word keeps its value. -/
theorem mfma_scalar_unchanged {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna4.Form} (hk : i.cls ∈ Families.Mfma.classes)
    (hf : Families.Mfma.table i.cls = some f)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) {x : Cell}
    (hx : ∀ r l, x ≠ .vgpr r l) : t.readCell x = s.readCell x :=
  mfma_unchanged hk hf h (by
    rintro ⟨r, l, hxx, -⟩
    simp only [Loc.cell.injEq] at hxx
    exact hx r l hxx)

/-- SCC (STATUS), VCC and EXEC are unchanged at the callback boundary: an MFMA class declares
none of them. -/
theorem mfma_scc_vcc_exec {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} {f : Cdna4.Form} (hk : i.cls ∈ Families.Mfma.classes)
    (hf : Families.Mfma.table i.cls = some f)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) :
    t.readCell .status = s.readCell .status ∧
      (∀ hi, t.readCell (c.vccCell hi) = s.readCell (c.vccCell hi)) ∧
      t.readCell .execLo = s.readCell .execLo ∧ t.readCell .execHi = s.readCell .execHi := by
  refine ⟨mfma_scalar_unchanged hk hf h (by intro r l hx; cases hx), fun hi => ?_,
    mfma_scalar_unchanged hk hf h (by intro r l hx; cases hx),
    mfma_scalar_unchanged hk hf h (by intro r l hx; cases hx)⟩
  refine mfma_scalar_unchanged hk hf h ?_
  intro r l hx
  unfold WaveConfig.vccCell at hx
  split at hx
  · cases hx
  · split at hx <;> cases hx

/-! ## Lane maps -/

theorem foldl_or_getLsbD (p : Nat → Nat) (j : Nat) :
    ∀ (xs : List Nat) (acc : BitVec 64), acc.getLsbD j = true →
      (xs.foldl (fun m l => m ||| (1#64 <<< p l)) acc).getLsbD j = true
  | [], _, h => h
  | x :: xs, acc, h => foldl_or_getLsbD p j xs _ (by simp [BitVec.getLsbD_or, h])

theorem foldl_or_mem (p : Nat → Nat) :
    ∀ (xs : List Nat) (acc : BitVec 64) (l : Nat), l ∈ xs → p l < 64 →
      (xs.foldl (fun m l => m ||| (1#64 <<< p l)) acc).getLsbD (p l) = true
  | [], _, _, h, _ => by cases h
  | x :: xs, acc, l, h, hp => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · apply foldl_or_getLsbD
      simp [hp]
    · exact foldl_or_mem p xs _ l h hp

/-- A permuted lane mask is never empty when some lane maps inside the wave. -/
theorem permutedLaneMask_ne_zero (p : Nat → Nat) {l : Nat} (hl : l < 64) (hp : p l < 64) :
    permutedLaneMask p ≠ 0 := by
  intro h0
  have := foldl_or_mem p (List.range 64) 0 l (List.mem_range.2 hl) hp
  unfold permutedLaneMask at h0
  rw [h0] at this
  simp at this

/-- CBSZ 0 broadcasts nothing: every lane reads its own A lane. -/
theorem aSourceLane_cbsz_zero (lane abid block : Nat) : aSourceLane lane 0 abid block = lane := by
  simp [aSourceLane]

/-- The A lane stays inside the wave for the block widths of the cdna4 bodies (0, 4, 16 and 32;
any power of two up to 64). -/
theorem aSourceLane_lt {lane cbsz abid block : Nat} (hl : lane < 64)
    (hb : block ∈ [0, 1, 2, 4, 8, 16, 32, 64]) : aSourceLane lane cbsz abid block < 64 := by
  unfold aSourceLane
  split
  · exact hl
  · rename_i hc
    have h4 : cbsz = 1 ∨ cbsz = 2 ∨ cbsz = 3 ∨ cbsz = 4 := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, Nat.not_lt] at hc
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases h4 with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp <;> omega

/-- The B lane stays inside the wave. -/
theorem permuteBLane_lt {lane : Nat} (hl : lane < 64) (blgp : Nat) : permuteBLane lane blgp < 64 := by
  unfold permuteBLane
  split <;> omega

theorem aLanesPerm_ne_zero (block cbsz abid blgp : Nat) (hb : block ∈ [0, 1, 2, 4, 8, 16, 32, 64]) :
    aLanesPerm block cbsz abid blgp ≠ 0 := by
  unfold aLanesPerm
  split
  · decide
  · exact permutedLaneMask_ne_zero _ (l := 0) (by decide)
      (aSourceLane_lt (by decide) hb)

theorem aLanesPerm16_ne_zero (threshold block cbsz abid blgp : Nat)
    (hb : block ∈ [0, 1, 2, 4, 8, 16, 32, 64]) :
    aLanesPerm16 threshold block cbsz abid blgp ≠ 0 := by
  unfold aLanesPerm16
  split
  · decide
  · refine permutedLaneMask_ne_zero _ (l := 0) (by decide) ?_
    split
    · decide
    · exact aSourceLane_lt (by decide) hb

theorem bLanesPerm_ne_zero (cbsz abid blgp : Nat) : bLanesPerm cbsz abid blgp ≠ 0 := by
  unfold bLanesPerm
  split
  · decide
  · exact permutedLaneMask_ne_zero _ (l := 0) (by decide) (permuteBLane_lt (by decide) blgp)

theorem lanesAll_ne_zero (cbsz abid blgp : Nat) : lanesAll cbsz abid blgp ≠ 0 := by
  unfold lanesAll; decide

/-- A region read returns the same registers under any two non-empty observation masks. -/
theorem readRegionP_mask (c : WaveConfig) (base count : Nat) {m m' : BitVec 64} (hm : m ≠ 0)
    (hm' : m' ≠ 0) : readRegionP c base count m = readRegionP c base count m' := by
  have h1 : (m == 0) = false := by simpa using hm
  have h2 : (m' == 0) = false := by simpa using hm'
  unfold readRegionP
  simp only [h1, h2]

/-- The dense helper does not depend on its observation masks: it runs as with every lane
observed. -/
theorem execDense_lanes (c : WaveConfig) (name : String) (m : RjArith.Mirror) (instr : Bool)
    (factor result : Nat) (wide : Bool) (flags ctl : BitVec 64) (dst a b cBase : Nat)
    (constC : Option (BitVec 64)) {aLanes bLanes : BitVec 64} (aRegs bRegs : Nat)
    (pre : List Write) (extra : List (String × RjArith.Operand)) (ha : aLanes ≠ 0)
    (hb : bLanes ≠ 0) :
    execDense c name m instr factor result wide flags ctl dst a b cBase constC aLanes bLanes aRegs
      bRegs pre extra =
    execDense c name m instr factor result wide flags ctl dst a b cBase constC (BitVec.allOnes 64)
      (BitVec.allOnes 64) aRegs bRegs pre extra := by
  unfold execDense
  rw [readRegionP_mask c a aRegs (m' := BitVec.allOnes 64) ha (by decide),
    readRegionP_mask c b bRegs (m' := BitVec.allOnes 64) hb (by decide)]

end RjIsa.Exec.Mfma
