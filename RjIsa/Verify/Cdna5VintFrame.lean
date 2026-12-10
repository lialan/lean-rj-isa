-- SPDX-License-Identifier: MIT
import RjIsa.Verify.Cdna5V1Base
import RjIsa.Verify.Cdna5Vint
import RjIsa.Verify.ExecVfp
import RjIsa.Exec.Table

/-!
# V1 write frames of the cdna5 VINT family (p8-v1)

The port of `RjIsa.Verify.ExecVint` to the cdna5 VINT descriptors (`RjIsa.Exec.Cdna5.Vint.Spec`,
interpreted by `Hand.Cdna5.Vint.runShape` / `specBody`), instantiated for every class of
`RjIsa.Exec.Families.Cdna5.Vint.table`, the DPP16/DPP8 modifier paths included.

* Reads write nothing (`carryInRead_locs5`, `condRead_locs5`, `compareInputsP_locs5`,
  `readWords4P_locs`, the source reads of `RjIsa.Verify.Cdna5V1Base`).
* Writes ⊆ the ExecSpec write set: each cdna5 glue helper writes only its declared cells
  (`executeUnary32_frame5`, ..., `executeCompare_frame5`, `runMovrel_frame`); per shape,
  `ShapeCell5` is that set and `runShape_frame5` proves it for every shape and DPP context;
  `specBody_frame5` lifts it through the DPP16/DPP8 template (`Cdna5V1.dppBody_frame`), and
  `classes_frame` instantiates it for every class. VGPR results go to lanes of `EXEC &
  vgpr_write_mask` (`LaneCell`); compare masks to VCC (VOPC), EXEC (CMPX) or a scalar destination
  (VOP3) (`MaskCell5`); carries and MAD64 to VGPR lanes and their scalar commit; `V_READLANE` to
  scalar words; `V_WRITELANE` to one VGPR word of any lane (it ignores EXEC); the floating
  compares also to TRAPSTS; `V_NOP` and `V_PERMLANE64` (Wave32: validation only) nothing.
* The callback boundary of `Table.forms5` (`Step.Cdna5.executeInstruction`), on every path of a
  VINT class (`execute_impl` and the DPP16/DPP8 modifier paths): every cell outside the shape's
  cells keeps its value (`vint_unchanged`); every VGPR lane outside `EXEC & vgpr_write_mask` is
  unchanged for every shape but `V_WRITELANE` (`vint_inactive`); STATUS (so SCC) and MODE never
  change (`vint_status_mode`); shapes without a scalar destination leave every scalar word
  (SGPRs, VCC, EXEC, M0, FLAT_SCRATCH, TTMPs) unchanged (`vint_scalar_unchanged`); VOPC compares
  leave EXEC unchanged and CMPX compares VCC (`vint_vcc_compare_exec`, `vint_cmpx_vcc`); slice
  factoring (`vint_eq_slice`).
-/

namespace RjIsa.Verify.Cdna5VintFrame

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Verify.Cdna5V1
open RjIsa.Exec.Cdna5.Vint (Shape Spec MaskCommit CarryIn Cond Rel)
open RjIsa.Exec.Vint (CommitCell setVccW_cells setExecW_cells execMaskP_run callMirror_some)
open RjIsa.Verify.Cdna5Wmma (readScalar32P_locs5 boundary_body boundary_slice)
open RjIsa.Exec.VfpVerify (FrameOKW FrameOK NoLocs)
open RjIsa.Exec.DppSdwa (withPre_frame narrowG)

variable {c : WaveConfig}

/-! ## Reads write nothing -/

theorem carryInRead_locs5 (c : WaveConfig) (ss : List Src) (dsts : List Operand.Cdna5.Opnd)
    (cin : CarryIn) (g : Loc → BitVec 64) :
    writeSet ((Hand.Cdna5.Vint.carryInRead c ss dsts cin).run g).2 = [] := by
  cases cin with
  | zero => rfl
  | vcc =>
    simp only [Hand.Cdna5.Vint.carryInRead, Rd.run_bind, run_ite, Rd.run_pure', snd_ite,
      Exec.writeSet_nil, ite_self]
  | sgpr s =>
    simp only [Hand.Cdna5.Vint.carryInRead, Rd.run_bind, run_ite, Rd.run_pure', snd_ite,
      writeSet_ite, Exec.writeSet_nil, readWaveMaskScalarP_locs5, ite_self]

theorem condRead_locs5 (c : WaveConfig) (ss : List Src) (dsts : List Operand.Cdna5.Opnd)
    (cond : Cond) (g : Loc → BitVec 64) :
    writeSet ((Hand.Cdna5.Vint.condRead c ss dsts cond).run g).2 = [] := by
  cases cond with
  | vcc => simp only [Hand.Cdna5.Vint.condRead, Rd.run_bind, Rd.run_pure', Exec.writeSet_nil]
  | sgpr s => exact readWaveMaskScalarP_locs5 c _ g

theorem compareInputP_locs5 (c : WaveConfig) (s : Src) (exec : BitVec 64) (bits : Nat)
    (high : Bool) (g : Loc → BitVec 64) :
    writeSet ((Glue.Cdna5.compareInputP c s exec bits high).run g).2 = [] := by
  unfold Glue.Cdna5.compareInputP
  split
  · simp only [Rd.run_bind, Rd.run_pure']
    exact srcInput64P_locs c s exec g
  · simp only [Rd.run_bind, Rd.run_pure']
    exact srcInput32BytesP_locs c s exec _ g

theorem compareInputsP_locs5 (c : WaveConfig) (exec : BitVec 64) (a b : Src) (bitsA bitsB : Nat)
    (mods : BitVec 64) (skip : Bool) (g : Loc → BitVec 64) :
    writeSet ((Glue.Cdna5.compareInputsP c exec a b bitsA bitsB mods skip).run g).2.2 = [] := by
  unfold Glue.Cdna5.compareInputsP
  split
  · rfl
  · simp only [Rd.run_bind, Rd.run_pure', writeSet_append, compareInputP_locs5, List.append_nil]

theorem readWords4P_locs (c : WaveConfig) (cc : Src) (lanes : BitVec 64) (g : Loc → BitVec 64) :
    writeSet ((Glue.Cdna5.readWords4P c cc lanes).run g).2 = [] := by
  simp only [Glue.Cdna5.readWords4P, Rd.run_bind, Rd.run_pure', writeSet_append,
    srcInput32P_locs, List.append_nil]

/-- The cdna5 reads as `NoLocs` programs, for the stepwise frame proofs (`vint_frame`). -/
instance (s : Src) (e : BitVec 64) : NoLocs (Hand.Cdna5.srcInput32P c s e) :=
  ⟨srcInput32P_locs c s e⟩
instance (s : Src) (e : BitVec 64) (bm : BitVec 4) : NoLocs (Hand.Cdna5.srcInput32BytesP c s e bm) :=
  ⟨srcInput32BytesP_locs c s e bm⟩
instance (s : Src) (e : BitVec 64) : NoLocs (Hand.Cdna5.srcInput64P c s e) :=
  ⟨srcInput64P_locs c s e⟩
instance (s : Src) : NoLocs (Hand.Cdna5.srcScalar32P c s) := ⟨srcScalar32P_locs c s⟩
instance (s : Src) : NoLocs (Hand.Cdna5.srcScalar64P c s) := ⟨srcScalar64P_locs c s⟩
instance (s : Src) (l : Nat) : NoLocs (Hand.Cdna5.srcLane32P c s l) := ⟨srcLane32P_locs c s l⟩
instance (d : Decode.Cdna5.DecodedInst) (o : Operand.Cdna5.Opnd) :
    NoLocs (Hand.Cdna5.Dpp.stageOpndP c d o) := ⟨stageOpndP_locs c d o⟩
instance noLocs_ite {α : Type} {q : Prop} [Decidable q] {p p' : Rd (α × List Write)} [NoLocs p]
    [NoLocs p'] : NoLocs (if q then p else p') :=
  ⟨fun g => by split <;> exact NoLocs.locs g⟩
instance noLocs_pure {α : Type} {a : α} : NoLocs (Pure.pure (a, []) : Rd (α × List Write)) :=
  ⟨fun _ => rfl⟩

/-- A stepwise frame proof (`RjIsa.Exec.VfpVerify.vfp_step`): binds (reads bound with their
reads-only reports), guards and matches, closing the results that write only reports; `fin`
closes the remaining results. -/
macro "vint_frame" x:ident hx:ident fin:tactic : tactic => `(tactic| (
  repeat' first
    | ((with_reducible apply FrameOKW.pure)
       intro x hx
       simp [writeSet_append, Write.locs, *] at hx
       done)
    | vfp_step
  all_goals
    apply FrameOKW.pure
    intro $x:ident $hx:ident
    simp only [writeSet_append, List.mem_append, List.nil_append, List.append_nil,
      List.not_mem_nil, false_or, or_false, *] at $hx:ident
    $fin))

/-! ## Lane cells -/

/-- The publication of a `write_vector32_result` call writes lane cells of its lanes. -/
theorem v32_cells {name : String} {m : RjArith.Mirror} {flags mods : BitVec 64}
    {dst : Operand.Cdna5.Opnd} {lanes : BitVec 64} {rs : List Write}
    {ops : List (String × RjArith.Operand)} {ad : Bool} {bm : BitVec 4}
    {fixed : Option (BitVec 64)} {pres : Bool} {g : Loc → BitVec 64}
    {a : List Write × Option RjArith.MirrorOut}
    (h : (ExceptT.run (Glue.Cdna5.vector32ResultP c name m flags mods dst lanes rs ops ad bm fixed
      pres)).run g = .ok a) (hrs : writeSet rs = []) {x : Loc} (hx : x ∈ writeSet a.1) :
    LaneCell c g lanes x :=
  vector32ResultP_frame5 c name m flags mods dst lanes rs ops ad bm fixed pres g hrs h x hx

/-- The publication of a `write_vector64_result` call writes lane cells of its lanes. -/
theorem v64_cells {name : String} {m : RjArith.Mirror} {flags mods : BitVec 64}
    {dst : Operand.Cdna5.Opnd} {lanes : BitVec 64} {rs : List Write}
    {ops : List (String × RjArith.Operand)} {ad : Bool} {fixed : Option (BitVec 64)}
    {g : Loc → BitVec 64} {a : List Write × Option RjArith.MirrorOut}
    (h : (ExceptT.run (Glue.Cdna5.vector64ResultP c name m flags mods dst lanes rs ops ad
      fixed)).run g = .ok a) (hrs : writeSet rs = []) {x : Loc} (hx : x ∈ writeSet a.1) :
    LaneCell c g lanes x :=
  vector64ResultP_frame5 c name m flags mods dst lanes rs ops ad fixed g hrs h x hx

/-- The words of a multi-word result written on `lanes` are lane cells of `lanes`. -/
theorem writeWordsP_frame (c : WaveConfig) (dst : Operand.Cdna5.Opnd) (lanes : BitVec 64)
    (out : RjArith.MirrorOut) (g : Loc → BitVec 64) :
    ∀ rs, ∀ x ∈ writeSet ((Glue.Cdna5.writeWordsP c dst lanes out rs).run g), LaneCell c g lanes x
  | [] => by intro x hx; simp [Glue.Cdna5.writeWordsP] at hx
  | r :: rs => by
    intro x hx
    simp only [Glue.Cdna5.writeWordsP, Rd.run_bind, Rd.run_pure', writeSet_append,
      List.mem_append] at hx
    rcases hx with hx | hx
    · exact writeLanes32P_frame5 c _ lanes _ g x hx
    · exact writeWordsP_frame c dst lanes out g rs x hx

/-- `EXEC & F` lane cells are EXEC lane cells. -/
theorem laneCell_exec_and {g : Loc → BitVec 64} {F : BitVec 64} {x : Loc}
    (h : LaneCell c g ((execMaskP c).run g &&& F) x) : LaneCell c g ((execMaskP c).run g) x :=
  laneCell_and_left h

/-- Lane cells of the raw EXEC (narrowed by anything) are EXEC lane cells: `LaneCell` keeps only
lanes of the lane mask. -/
theorem laneCell_raw {g : Loc → BitVec 64} {F G : BitVec 64} {x : Loc}
    (h : LaneCell c g ((execRawP.run g &&& F) &&& G) x) : LaneCell c g ((execMaskP c).run g) x :=
  laneCell_mono (fun l h1 h2 => by
    simp only [BitVec.getLsbD_and, Bool.and_eq_true] at h1
    rw [execMaskP_run, BitVec.getLsbD_and, h1.1.1, h2]; rfl) h

/-- The lanes `valu_permutation_lanes` writes are active lanes. -/
theorem permLanes_wr (k : Vint.PermKind) (exec : BitVec 64) (wave gw : Nat)
    (row16 fi bc : Bool) (sel : Nat → Nat) (l : Nat)
    (h : (Glue.Cdna5.permLanes k exec wave gw row16 fi bc sel).2.getLsbD l = true) :
    exec.getLsbD l = true := by
  unfold Glue.Cdna5.permLanes at h
  suffices key : ∀ (ls : List Nat) (acc : BitVec 64 × BitVec 64),
      (∀ l, acc.2.getLsbD l = true → exec.getLsbD l = true) →
      ∀ l, (ls.foldl (fun (p : BitVec 64 × BitVec 64) lane =>
        if !exec.getLsbD lane then p
        else
          let s := Glue.Cdna5.permSource k lane (sel lane) gw wave
          if wave ≤ s then p
          else if row16 && !fi && !exec.getLsbD s then
            (p.1, if bc then p.2 ||| BitVec.twoPow 64 lane else p.2)
          else (p.1 ||| BitVec.twoPow 64 s, p.2 ||| BitVec.twoPow 64 lane)) acc).2.getLsbD l =
            true → exec.getLsbD l = true from
    key _ (0, 0) (fun l h => by simp at h) l h
  intro ls
  induction ls with
  | nil => intro acc hacc l h; exact hacc l h
  | cons lane ls ih =>
    intro acc hacc l h
    refine ih _ ?_ l h
    intro l' hl'
    by_cases he : exec.getLsbD lane = true
    · simp only [he, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hl'
      split at hl'
      · exact hacc l' hl'
      · split at hl'
        · split at hl'
          · simp only [BitVec.getLsbD_or, BitVec.getLsbD_twoPow, Bool.or_eq_true,
              Bool.and_eq_true, decide_eq_true_eq] at hl'
            rcases hl' with hl' | ⟨-, rfl⟩
            · exact hacc l' hl'
            · exact he
          · exact hacc l' hl'
        · simp only [BitVec.getLsbD_or, BitVec.getLsbD_twoPow, Bool.or_eq_true,
            Bool.and_eq_true, decide_eq_true_eq] at hl'
          rcases hl' with hl' | ⟨-, rfl⟩
          · exact hacc l' hl'
          · exact he
    · simp only [Bool.not_eq_true] at he
      simp only [he, Bool.not_false, ↓reduceIte] at hl'
      exact hacc l' hl'

/-! ## Glue frames

`E` is `EXEC & lane_mask` on the valuation; `LaneCell c g E` also requires the VGPR write mask,
so it is exactly the VGPR words of the lanes of `EXEC & vgpr_write_mask`. -/

/-- Close the leaves of a helper's paths: impossible paths, paths that write only their reads'
reports, and paths that end in a lane publication (`fin`). -/
macro "vint_leaves" hr:ident hx:ident fin:tactic : tactic =>
  `(tactic| all_goals first
    | (cases $hr:ident; done)
    | (simp only [Except.ok.injEq] at $hr:ident; subst_vars
       simp [Write.locs, srcInput32P_locs, srcInput32BytesP_locs, srcInput64P_locs,
         srcScalar32P_locs, srcLane32P_locs, compareInputsP_locs5, readWords4P_locs] at $hx:ident
       done)
    | (simp only [Except.ok.injEq] at $hr:ident; subst_vars
       simp only [writeSet_append, List.mem_append, srcInput32P_locs, srcInput32BytesP_locs,
         srcInput64P_locs, srcScalar32P_locs, srcLane32P_locs, compareInputsP_locs5,
         readWords4P_locs, run_ite, snd_ite, writeSet_ite, Rd.run_pure', Exec.writeSet_nil,
         ite_self, List.nil_append, List.append_nil, false_or, or_false] at $hx:ident
       $fin))

/-- The reads-only side conditions of a publication. -/
macro "locs" : tactic =>
  `(tactic| simp [writeSet_append, srcInput32P_locs, srcInput32BytesP_locs, srcInput64P_locs,
    srcScalar32P_locs, srcLane32P_locs, run_ite, snd_ite, writeSet_ite, ite_self, *])

theorem executeUnary32_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst : Operand.Cdna5.Opnd) (a : Src) (aB dB : BitVec 4)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeUnary32 c name m flags mods dst a aB dB)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executeUnary32 at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (exact v32_cells ‹_› (by locs) hx)

theorem executeBinary32_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst : Operand.Cdna5.Opnd) (a b : Src) (dB aB : BitVec 4)
    (pres : Bool) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeBinary32 c name m flags mods dst a b dB aB pres)).run g =
      .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executeBinary32 at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (exact v32_cells ‹_› (by locs) hx)

theorem executeTernary32_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst : Operand.Cdna5.Opnd) (a b cc : Src) (aB bB : BitVec 4)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeTernary32 c name m flags mods dst a b cc aB bB)).run g =
      .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executeTernary32 at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (exact laneCell_exec_and (v32_cells ‹_› (by locs) hx))

theorem executeInteger16_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (n : Nat) (zh full : Bool) (dst : Operand.Cdna5.Opnd) (a b cc : Src)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeInteger16 c name m flags mods n zh full dst a b cc)).run g
      = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executeInteger16 at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (exact v32_cells ‹_› (by locs) hx)

theorem executeCarry32_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst : Operand.Cdna5.Opnd) (a b : Src) (wc : Bool) (cin : BitVec 64)
    (rs : List Write) (commit : BitVec 64 → Rd (List Write)) (hrs : writeSet rs = [])
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeCarry32 c name m flags mods dst a b wc cin rs
      commit)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x ∨ CommitCell commit g x := by
  unfold Glue.Cdna5.executeCarry32 at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (first
    | exact .inl (laneCell_exec_and (v32_cells ‹_› (by locs) hx))
    | (rcases hx with hx | hx
       · exact .inl (laneCell_exec_and (v32_cells ‹_› (by locs) hx))
       · exact .inr ⟨_, hx⟩))

theorem executeConditional_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (half : Bool) (dst : Operand.Cdna5.Opnd) (a b : Src)
    (cond : BitVec 64) (rs : List Write) (hrs : writeSet rs = []) (g : Loc → BitVec 64)
    (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeConditional c name m flags mods half dst a b cond
      rs)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executeConditional at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (exact laneCell_exec_and (v32_cells ‹_› (by locs) hx))

theorem executeBinary64_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst : Operand.Cdna5.Opnd) (a b : Src) (g : Loc → BitVec 64)
    (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeBinary64 c name m flags mods dst a b)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executeBinary64 at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (exact v64_cells ‹_› (by locs) hx)

theorem executeShift64_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst : Operand.Cdna5.Opnd) (a b : Src) (g : Loc → BitVec 64)
    (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeShift64 c name m flags mods dst a b)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executeShift64 at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (exact v64_cells ‹_› (by locs) hx)

theorem executeShiftAdd64_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst : Operand.Cdna5.Opnd) (a b cc : Src) (g : Loc → BitVec 64)
    (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeShiftAdd64 c name m flags mods dst a b cc)).run g =
      .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executeShiftAdd64 at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (exact v64_cells ‹_› (by locs) hx)

theorem executeMad64_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst : Operand.Cdna5.Opnd) (a b cc : Src)
    (commit : BitVec 64 → Rd (List Write)) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeMad64 c name m flags mods dst a b cc commit)).run g =
      .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x ∨ CommitCell commit g x := by
  unfold Glue.Cdna5.executeMad64 at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (first
    | exact .inr ⟨_, hx⟩
    | exact .inl (v64_cells ‹_› (by locs) hx)
    | (rcases hx with hx | hx
       · exact .inl (v64_cells ‹_› (by locs) hx)
       · exact .inr ⟨_, hx⟩))

theorem executeMad64Nc_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst : Operand.Cdna5.Opnd) (a b cc : Src) (g : Loc → BitVec 64)
    (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeMad64Nc c name m flags mods dst a b cc)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executeMad64Nc at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (exact v64_cells ‹_› (by locs) hx)

theorem executePairMove_frame5 (c : WaveConfig) (dst : Operand.Cdna5.Opnd) (a : Src)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executePairMove c dst a)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executePairMove at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (exact laneCell_exec_and (v64_cells ‹_› (by locs) hx))

theorem executeQsad_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst : Operand.Cdna5.Opnd) (a b cc : Src) (packed : Bool)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeQsad c name m flags mods dst a b cc packed)).run g =
      .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executeQsad at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (first
    | exact laneCell_exec_and (v64_cells ‹_› (by locs) hx)
    | exact laneCell_exec_and (writeWordsP_frame c dst _ _ g _ x hx))

theorem executePackedPermutation_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (bits : Nat) (dst : Operand.Cdna5.Opnd) (a b cc : Src) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executePackedPermutation c name m bits dst a b cc)).run g =
      .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executePackedPermutation at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (exact laneCell_exec_and (writeWordsP_frame c dst _ _ g _ x hx))

/-- `V_READLANE`/`V_READFIRSTLANE` write only scalar words. -/
theorem executeReadLane_frame5 (c : WaveConfig) (first : Bool) (dst : Operand.Cdna5.Opnd)
    (src : Src) (lane : Nat) (rs : List Write) (hrs : writeSet rs = []) (g : Loc → BitVec 64)
    (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeReadLane c first dst src lane rs)).run g = .ok r) :
    AllScalar r.writes := by
  unfold Glue.Cdna5.executeReadLane at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (
    simp only [hrs, List.not_mem_nil, false_or] at hx <;> first
      | (simp [Write.locs] at hx; done)
      | exact writeScalar32P_scalar5 c dst _ g x hx)

/-- `V_WRITELANE` writes at most one VGPR word. -/
theorem executeWriteLane_frame5 (c : WaveConfig) (dst : Operand.Cdna5.Opnd) (src sel : Src)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeWriteLane c dst src sel)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, ∃ reg l, x = .cell (.vgpr reg l) := by
  unfold Glue.Cdna5.executeWriteLane at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (
    simp only [Glue.Cdna5.writeSelectedLaneP, Rd.run_bind, Rd.run_pure'] at hx
    split at hx
    · split at hx
      · simp [Write.word, Write.locs] at hx
        exact ⟨_, _, hx⟩
      · simp at hx
    · simp at hx)

theorem executeSwap_frame5 (c : WaveConfig) (half : Bool) (dst src : Operand.Cdna5.Opnd)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeSwap c half dst src)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executeSwap at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (rcases hx with hx | hx <;> first
    | exact laneCell_exec_and (writeLanes32P_frame5 c _ _ _ g x hx)
    | exact laneCell_exec_and (writeLanesBytesP_frame5 c _ _ _ _ g x hx))

theorem executePermlaneSwap16_frame5 (c : WaveConfig) (dst src : Operand.Cdna5.Opnd)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executePermlaneSwap16 c dst src)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executePermlaneSwap16 at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (rcases hx with hx | hx <;>
    exact laneCell_raw (writeLanes32P_frame5 c _ _ _ g x hx))

theorem permLanes_wr' {k : Vint.PermKind} {exec : BitVec 64} {wave gw : Nat}
    {row16 fi bc : Bool} {sel : Nat → Nat} {rd wr : BitVec 64}
    (he : Glue.Cdna5.permLanes k exec wave gw row16 fi bc sel = (rd, wr)) {l : Nat}
    (h : wr.getLsbD l = true) : exec.getLsbD l = true :=
  permLanes_wr k exec wave gw row16 fi bc sel l (by rw [he]; exact h)

theorem executePermlane16_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (cross isVar : Bool) (mods : BitVec 64) (dst : Operand.Cdna5.Opnd) (src sel hiSel : Src)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executePermlane16 c name m cross isVar mods dst src sel
      hiSel)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  have key : FrameOK g (LaneCell c g ((execMaskP c).run g))
      (Glue.Cdna5.executePermlane16 c name m cross isVar mods dst src sel hiSel) := by
    unfold Glue.Cdna5.executePermlane16
    vint_frame x hx (
      refine laneCell_mono (fun l h1 _ => ?_) (writeLanes32P_frame5 c dst _ _ g x hx)
      simp only [BitVec.getLsbD_and, Bool.and_eq_true] at h1
      first
        | exact permLanes_wr _ _ _ _ _ _ _ _ l h1.1
        | exact permLanes_wr' ‹_› h1.1)
  exact key r hr

theorem executePermlane64_frame5 (c : WaveConfig) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executePermlane64 c)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, False := by
  unfold Glue.Cdna5.executePermlane64 at hr
  intro x hx
  v1_paths hr
  all_goals first
    | (cases hr; done)
    | (simp only [Except.ok.injEq] at hr; subst_vars; simp [Write.locs] at hx)

theorem executeGroupPermutation_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (k : Vint.PermKind) (dst : Operand.Cdna5.Opnd) (src sel width : Src) (widthSel : Nat)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeGroupPermutation c name m k dst src sel width
      widthSel)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executeGroupPermutation at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (exact laneCell_exec_and (v32_cells ‹_› (by locs) hx))

theorem executePermlaneIndex_frame5 (c : WaveConfig) (dst : Operand.Cdna5.Opnd) (src width : Src)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executePermlaneIndex c dst src width)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executePermlaneIndex at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (exact v32_cells ‹_› (by locs) hx)

theorem executeDsPermute_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (fi : Bool) (dst : Operand.Cdna5.Opnd) (addr data : Src) (offset : Nat) (g : Loc → BitVec 64)
    (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeDsPermute c name m fi dst addr data offset)).run g =
      .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executeDsPermute at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (exact laneCell_exec_and (v32_cells ‹_› (by locs) hx))

theorem executeDsSwizzle_frame5 (c : WaveConfig) (dst : Operand.Cdna5.Opnd) (src : Src)
    (offset : Nat) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeDsSwizzle c dst src offset)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Glue.Cdna5.executeDsSwizzle at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (exact laneCell_exec_and (v32_cells ‹_› (by locs) hx))

/-! ## Compares -/

theorem executeCompare_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (bA bB : Nat) (mods : BitVec 64) (a b : Src) (k : Bool) (cm : BitVec 64 → Rd (List Write))
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeCompare c name m bA bB mods a b k cm)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, CommitCell cm g x := by
  unfold Glue.Cdna5.executeCompare at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (exact ⟨_, hx⟩)

theorem executeFloatCompare_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (bits : Nat) (mods : BitVec 64) (a b : Src) (k : Bool) (narrow : BitVec 64 → BitVec 64)
    (cm : BitVec 64 → Rd (List Write)) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Glue.Cdna5.executeFloatCompare c name m bits mods a b k narrow cm)).run g =
      .ok r) :
    ∀ x ∈ writeSet r.writes, CommitCell cm g x ∨ x = .cell .trapsts := by
  unfold Glue.Cdna5.executeFloatCompare at hr
  intro x hx
  v1_paths hr
  vint_leaves hr hx (first
    | exact .inl ⟨_, hx⟩
    | (rcases hx with hx | hx
       · exact .inl ⟨_, hx⟩
       · first
           | (simp at hx; done)
           | (simp [Write.locs] at hx; exact .inr hx)))

/-! ## Mask commits -/

/-- The cells a cdna5 mask commit writes: VCC (`set_vcc_mask`), EXEC (`set_exec`, CMPX), or scalar
words (`write_wave_mask_scalar`, VOP3). -/
def MaskCell5 (c : WaveConfig) : MaskCommit → Loc → Prop
  | .vcc, x => x = .cell (c.vccCell false) ∨ x = .cell (c.vccCell true)
  | .exec, x => x = .cell .execLo ∨ x = .cell .execHi
  | .sdst, x => ScalarCell x

theorem runMaskCommit_cells5 (c : WaveConfig) (sd : Operand.Cdna5.Opnd) (m : MaskCommit)
    (v : BitVec 64) (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((Glue.Cdna5.runMaskCommit c sd m v).run g), MaskCell5 c m x := by
  intro x hx
  cases m with
  | vcc => exact setVccW_cells c v x hx
  | exec => exact setExecW_cells c v x hx
  | sdst => exact writeWaveMaskScalarP_scalar5 c sd v g x hx

theorem MaskCell5.scalar {m : MaskCommit} {x : Loc} (h : MaskCell5 c m x) : ScalarCell x := by
  cases m with
  | vcc => rcases h with rfl | rfl <;> exact scalarCell_vccCell c _
  | exec => rcases h with rfl | rfl <;> exact trivial
  | sdst => exact h

theorem commitCell_mask5 {sd : Operand.Cdna5.Opnd} {m : MaskCommit} {f : BitVec 64 → BitVec 64}
    {g : Loc → BitVec 64} {x : Loc}
    (h : CommitCell (fun r => Glue.Cdna5.runMaskCommit c sd m (f r)) g x) : MaskCell5 c m x := by
  obtain ⟨v, hv⟩ := h
  exact runMaskCommit_cells5 c sd m (f v) g x hv

/-! ## M0-relative moves -/

theorem executeUnary32_frameOK (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst : Operand.Cdna5.Opnd) (a : Src) (aB dB : BitVec 4)
    (g : Loc → BitVec 64) :
    FrameOK g (LaneCell c g ((execMaskP c).run g))
      (Glue.Cdna5.executeUnary32 c name m flags mods dst a aB dB) :=
  fun r hr => executeUnary32_frame5 c name m flags mods dst a aB dB g r hr

theorem withPre_frameOK {pre : List Write} {b : Body} {g : Loc → BitVec 64} {P : Loc → Prop}
    (hp : writeSet pre = []) (hb : FrameOK g P b) : FrameOK g P (Glue.DppSdwa.withPre pre b) :=
  fun r hr => withPre_frame pre b g r P hp hb hr

theorem runMovrel_frame (r : Rel) (mods : BitVec 64) (vd : Operand.Cdna5.Opnd) (s0 : Src)
    (c : WaveConfig) (d : Decode.Cdna5.DecodedInst) (g : Loc → BitVec 64) (res : Result)
    (hr : (ExceptT.run (Hand.Cdna5.Vint.runMovrel r mods vd s0 c d)).run g = .ok res) :
    ∀ x ∈ writeSet res.writes, LaneCell c g ((execMaskP c).run g) x := by
  have key : FrameOK g (LaneCell c g ((execMaskP c).run g))
      (Hand.Cdna5.Vint.runMovrel r mods vd s0 c d) := by
    unfold Hand.Cdna5.Vint.runMovrel
    repeat' first
      | ((with_reducible apply FrameOKW.pure)
         intro x hx
         simp at hx
         done)
      | with_reducible exact executeUnary32_frameOK c _ _ _ _ _ _ _ _ g
      | (with_reducible refine withPre_frameOK ‹_› ?_
         with_reducible exact executeUnary32_frameOK c _ _ _ _ _ _ _ _ g)
      | vfp_step
  exact key res hr

theorem runSwaprel_frame (vd s0 : Operand.Cdna5.Opnd) (c : WaveConfig) (g : Loc → BitVec 64)
    (res : Result) (hr : (ExceptT.run (Hand.Cdna5.Vint.runSwaprel vd s0 c)).run g = .ok res) :
    ∀ x ∈ writeSet res.writes, LaneCell c g ((execMaskP c).run g) x := by
  unfold Hand.Cdna5.Vint.runSwaprel at hr
  intro x hx
  v1_paths hr
  all_goals first
    | (cases hr; done)
    | (simp only [Except.ok.injEq] at hr; subst_vars; simp at hx; done)
    | exact executeSwap_frame5 c _ _ _ g res hr x hx

/-! ## Shapes -/

/-- The cells a shape writes (the ExecSpec write set of its class): VGPR words of the lanes of
`EXEC & vgpr_write_mask` (`LaneCell`), the compare mask commit (`MaskCell5`), TRAPSTS for the
floating compares, the carry and MAD64 commits, the scalar destination of `V_READLANE`, one VGPR
word of any lane for `V_WRITELANE`, nothing for `V_NOP` and `V_PERMLANE64`. -/
def ShapeCell5 (c : WaveConfig) (g : Loc → BitVec 64) : Shape → Loc → Prop
  | .cmp _ _ _ _ _ _ _ m _, x => MaskCell5 c m x
  | .fcmp _ _ _ _ _ _ m _, x => MaskCell5 c m x ∨ x = .cell .trapsts
  | .carry _ _ _ _ _ _ m _, x => LaneCell c g ((execMaskP c).run g) x ∨ MaskCell5 c m x
  | .mad64 .., x => LaneCell c g ((execMaskP c).run g) x ∨ ScalarCell x
  | .readLane .., x => ScalarCell x
  | .writeLane .., x => ∃ reg l, x = .cell (.vgpr reg l)
  | .permlane64, _ => False
  | .nop, _ => False
  | _, x => LaneCell c g ((execMaskP c).run g) x

theorem laneCell_narrow {g : Loc → BitVec 64} {m : BitVec 64} {x : Loc}
    (h : LaneCell c (narrowG .vgprWriteMask m g)
      ((execMaskP c).run (narrowG .vgprWriteMask m g)) x) :
    LaneCell c g ((execMaskP c).run g) x :=
  (narrowMono_exec (c := c) (fun _ => False) g m x (.inl h)).elim id False.elim

/-- The shape cells survive the write-mask scope of the DPP16/DPP8 template. -/
theorem shapeCell5_narrow (sh : Shape) : NarrowMono fun g x => ShapeCell5 c g sh x := by
  intro g m x h
  cases sh <;> simp only [ShapeCell5] at h ⊢ <;> first
    | exact laneCell_narrow h
    | exact h
    | (rcases h with h | h
       · exact .inl (laneCell_narrow h)
       · exact .inr h)

/-- The writes of `Glue.Cdna5.withSourceUb c ss pre b` are those of `b`: the wrapper only puts
the 64-bit source diagnostics in front of the events. -/
theorem withSourceUb_writes {ss : List Src} {pre : Rd (List Event)} {b : Body}
    {g : Loc → BitVec 64} {r : Result}
    (h : (ExceptT.run (Glue.Cdna5.withSourceUb c ss pre b)).run g = .ok r) :
    ∃ r0, (ExceptT.run b).run g = .ok r0 ∧ r.writes = r0.writes := by
  unfold Glue.Cdna5.withSourceUb at h
  cases hb : ss.any (fun s => RjIsa.Operand.scalarPairCrossesRegion c s.o.ev)
  · simp only [hb, Bool.cond_false] at h
    exact ⟨r, h, rfl⟩
  · simp only [hb, Bool.cond_true] at h
    exact withEvents_writes h

theorem runShape_frame5 (sh : Shape) (x : Dpp.Ctx) (entry : String) (c : WaveConfig)
    (d : Decode.Cdna5.DecodedInst) (ss : List Src) (dsts : List Operand.Cdna5.Opnd)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Hand.Cdna5.Vint.runShape sh x entry c d ss dsts)).run g = .ok r) :
    ∀ y ∈ writeSet r.writes, ShapeCell5 c g sh y := by
  intro y hy
  cases sh <;> simp only [Hand.Cdna5.Vint.runShape] at hr
  case cmp =>
    obtain ⟨r, hr, hw⟩ := withSourceUb_writes hr
    rw [hw] at hy
    exact commitCell_mask5 (executeCompare_frame5 c _ _ _ _ _ _ _ _ _ g r hr y hy)
  case fcmp =>
    obtain ⟨r, hr, hw⟩ := withSourceUb_writes hr
    rw [hw] at hy
    rcases executeFloatCompare_frame5 c _ _ _ _ _ _ _ _ _ g r hr y hy with h | h
    · exact .inl (commitCell_mask5 h)
    · exact .inr h
  case unary => exact executeUnary32_frame5 c _ _ _ _ _ _ _ _ g r hr y hy
  case binary => exact executeBinary32_frame5 c _ _ _ _ _ _ _ _ _ _ g r hr y hy
  case binary64 =>
    obtain ⟨r, hr, hw⟩ := withSourceUb_writes hr
    rw [hw] at hy
    exact executeBinary64_frame5 c _ _ _ _ _ _ _ g r hr y hy
  case ternary => exact executeTernary32_frame5 c _ _ _ _ _ _ _ _ _ _ g r hr y hy
  case int16 => exact executeInteger16_frame5 c _ _ _ _ _ _ _ _ _ _ _ g r hr y hy
  case carry m mods dd a b cin cm sd =>
    simp only [run_bindX, run_liftRd] at hr
    rcases executeCarry32_frame5 c _ _ _ _ _ _ _ _ _ _ _ (carryInRead_locs5 c ss dsts cin g) g r
      hr y hy with h | h
    · exact .inl h
    · exact .inr (commitCell_mask5 h)
  case cndmask m mods half dd a b cond =>
    simp only [run_bindX, run_liftRd, runX_ite, run_pureX] at hr
    split at hr
    · simp only [Except.ok.injEq] at hr
      subst hr
      simp at hy
    · exact executeConditional_frame5 c _ _ _ _ _ _ _ _ _ _ (condRead_locs5 c ss dsts cond g) g
        r hr y hy
  case shift64 =>
    obtain ⟨r, hr, hw⟩ := withSourceUb_writes hr
    rw [hw] at hy
    exact executeShift64_frame5 c _ _ _ _ _ _ _ g r hr y hy
  case shiftAdd64 =>
    obtain ⟨r, hr, hw⟩ := withSourceUb_writes hr
    rw [hw] at hy
    exact executeShiftAdd64_frame5 c _ _ _ _ _ _ _ _ g r hr y hy
  case mad64 =>
    obtain ⟨r, hr, hw⟩ := withSourceUb_writes hr
    rw [hw] at hy
    rcases executeMad64_frame5 c _ _ _ _ _ _ _ _ _ g r hr y hy with h | ⟨v, h⟩
    · exact .inl h
    · exact .inr (runMaskCommit_cells5 c _ .sdst v g y h)
  case mad64nc =>
    obtain ⟨r, hr, hw⟩ := withSourceUb_writes hr
    rw [hw] at hy
    exact executeMad64Nc_frame5 c _ _ _ _ _ _ _ _ g r hr y hy
  case pairMove =>
    obtain ⟨r, hr, hw⟩ := withSourceUb_writes hr
    rw [hw] at hy
    exact executePairMove_frame5 c _ _ g r hr y hy
  case qsad =>
    obtain ⟨r, hr, hw⟩ := withSourceUb_writes hr
    rw [hw] at hy
    exact executeQsad_frame5 c _ _ _ _ _ _ _ _ _ g r hr y hy
  case packedPerm =>
    obtain ⟨r, hr, hw⟩ := withSourceUb_writes hr
    rw [hw] at hy
    exact executePackedPermutation_frame5 c _ _ _ _ _ _ _ g r hr y hy
  case permlane16 => exact executePermlane16_frame5 c _ _ _ _ _ _ _ _ _ g r hr y hy
  case permlane64 => exact executePermlane64_frame5 c g r hr y hy
  case groupPerm => exact executeGroupPermutation_frame5 c _ _ _ _ _ _ _ _ g r hr y hy
  case permlaneIdx => exact executePermlaneIndex_frame5 c _ _ _ g r hr y hy
  case readLane =>
    split at hr
    · exact executeReadLane_frame5 c _ _ _ _ [] rfl g r hr y hy
    · simp only [run_bindX, run_liftRd] at hr
      exact executeReadLane_frame5 c _ _ _ _ _ (srcScalar32P_locs c _ g) g r hr y hy
  case writeLane => exact executeWriteLane_frame5 c _ _ _ g r hr y hy
  case swap => exact executeSwap_frame5 c _ _ _ g r hr y hy
  case permlaneSwap => exact executePermlaneSwap16_frame5 c _ _ g r hr y hy
  case dsPermute => exact executeDsPermute_frame5 c _ _ _ _ _ _ _ g r hr y hy
  case dsSwizzle => exact executeDsSwizzle_frame5 c _ _ _ g r hr y hy
  case movrel => exact runMovrel_frame _ _ _ _ c d g r hr y hy
  case swaprel => exact runSwaprel_frame _ _ c g r hr y hy
  case nop =>
    simp only [run_pureX, Except.ok.injEq] at hr
    subst hr
    simp at hy

/-- A class body (`execute_impl`, through the DPP16/DPP8 modifier paths) writes only its shape's
cells. -/
theorem specBody_frame5 (sp : Spec) (c : WaveConfig) (i : Inst) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (Hand.Cdna5.Vint.specBody sp c i)).run g = .ok r) :
    ∀ y ∈ writeSet r.writes, ShapeCell5 c g sp.shape y := by
  unfold Hand.Cdna5.Vint.specBody at hr
  split at hr
  · exact runShape_frame5 _ _ _ _ _ _ _ g r hr
  · exact dppBody_frame _ _ c _ _ _ (fun g y => ShapeCell5 c g sp.shape y) (shapeCell5_narrow _)
      (fun g' _ _ r' hr' => runShape_frame5 _ _ _ _ _ _ _ g' r' hr') g r hr
  · exact dppBody_frame _ _ c _ _ _ (fun g y => ShapeCell5 c g sp.shape y) (shapeCell5_narrow _)
      (fun g' _ _ r' hr' => runShape_frame5 _ _ _ _ _ _ _ g' r' hr') g r hr

/-! ## Every class -/

/-- Every VINT form is a descriptor's form. -/
theorem table_spec {k : Nat} {f : Form} (hf : Families.Cdna5.Vint.table k = some f) :
    ∃ sp, f = Hand.Cdna5.Vint.specForm sp := by
  simp only [Families.Cdna5.Vint.table, Option.map_eq_some_iff] at hf
  obtain ⟨sp, -, rfl⟩ := hf
  exact ⟨sp, rfl⟩

/-- The cdna5 table resolves every VINT class to its family form. -/
theorem forms5_eq_table : ∀ k ∈ Families.Cdna5.Vint.classes,
    Table.forms5 k = Families.Cdna5.Vint.table k :=
  fun _ hk => Table.forms5_of_family (t := Families.Cdna5.Vint.table) (by simp [Table.families5]) hk

/-- Every VINT class (539) has a body form whose results write only its shape's cells. -/
theorem classes_frame : ∀ k ∈ Families.Cdna5.Vint.classes, ∃ sp,
    Families.Cdna5.Vint.table k = some (Hand.Cdna5.Vint.specForm sp) ∧
    ∀ (c : WaveConfig) (i : Inst) (g : Loc → BitVec 64) (r : Result),
      (ExceptT.run (Hand.Cdna5.Vint.specBody sp c i)).run g = .ok r →
        ∀ x ∈ writeSet r.writes, ShapeCell5 c g sp.shape x := by
  intro k hk
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1
    (Table.family_covers5 (t := Families.Cdna5.Vint.table) (by simp [Table.families5]) hk)
  obtain ⟨sp, rfl⟩ := table_spec hf
  exact ⟨sp, hf, fun c i g r hr => specBody_frame5 sp c i g r hr⟩

/-! ## The callback boundary -/

section Boundary

variable {i : Inst} {s t : WaveState c} {e : Effects} {al : List Allow} {sp : Spec}

/-- At the callback boundary (`Step.Cdna5.executeInstruction` on `Table.forms5`), every cell
outside the shape's cells keeps its value. -/
theorem vint_unchanged (hk : i.cls ∈ Families.Cdna5.Vint.classes)
    (hf : Families.Cdna5.Vint.table i.cls = some (Hand.Cdna5.Vint.specForm sp))
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) {x : Cell}
    (hx : ¬ ShapeCell5 c (readLoc s) sp.shape (.cell x)) : t.readCell x = s.readCell x :=
  boundary_unchanged (by rw [forms5_eq_table _ hk, hf]) rfl rfl rfl _
    (fun r hr y hy => specBody_frame5 sp c i _ r hr y hy) h hx

theorem maskCell5_vgpr {m : MaskCommit} {r l : Nat} : ¬ MaskCell5 c m (.cell (.vgpr r l)) :=
  fun h => h.scalar

theorem laneCell_vgpr {g : Loc → BitVec 64} {E : BitVec 64} {r l : Nat}
    (h : LaneCell c g E (.cell (.vgpr r l))) :
    E.getLsbD l = true ∧ (g .vgprWriteMask &&& c.laneMask).getLsbD l = true := by
  obtain ⟨r', l', hx, h1, h2⟩ := h
  simp only [Loc.cell.injEq, Cell.vgpr.injEq] at hx
  obtain ⟨-, rfl⟩ := hx
  exact ⟨h1, h2⟩

/-- A VGPR word a shape writes is in a lane of `EXEC & vgpr_write_mask`, except for
`V_WRITELANE`. -/
theorem shapeCell5_vgpr {g : Loc → BitVec 64} {sh : Shape} {r l : Nat}
    (h : ShapeCell5 c g sh (.cell (.vgpr r l))) (hw : ∀ d a sel, sh ≠ .writeLane d a sel) :
    ((execMaskP c).run g).getLsbD l = true ∧ (g .vgprWriteMask &&& c.laneMask).getLsbD l = true := by
  cases sh <;> simp only [ShapeCell5] at h
  all_goals first
    | exact laneCell_vgpr h
    | exact absurd h maskCell5_vgpr
    | exact absurd h id
    | exact h.elim
    | exact absurd rfl (hw _ _ _)
    | (rcases h with h | h
       · first | exact laneCell_vgpr h | exact absurd h maskCell5_vgpr
       · first | exact absurd h maskCell5_vgpr | exact absurd h id | cases h)

/-- At the callback boundary, a VGPR lane outside `EXEC & vgpr_write_mask` keeps its value in
every VGPR, for every shape but `V_WRITELANE` (which writes its selected lane regardless of
EXEC). -/
theorem vint_inactive (hk : i.cls ∈ Families.Cdna5.Vint.classes)
    (hf : Families.Cdna5.Vint.table i.cls = some (Hand.Cdna5.Vint.specForm sp))
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al)
    (hw : ∀ d a sel, sp.shape ≠ .writeLane d a sel) {l : Nat}
    (hl : ((execMaskP c).run (readLoc s) &&& readLoc s .vgprWriteMask).getLsbD l = false)
    (reg : Nat) : t.readCell (.vgpr reg l) = s.readCell (.vgpr reg l) := by
  refine vint_unchanged hk hf h fun hc => ?_
  obtain ⟨h1, h2⟩ := shapeCell5_vgpr hc hw
  simp only [BitVec.getLsbD_and, Bool.and_eq_true] at h2 hl
  rw [h1, h2.1] at hl
  cases hl

/-- Status and mode are no shape's cells. -/
theorem shapeCell5_status_mode {g : Loc → BitVec 64} {sh : Shape} {x : Cell}
    (hx : x = .status ∨ x = .mode) : ¬ ShapeCell5 c g sh (.cell x) := by
  have hs : ¬ ScalarCell (.cell x) := by rcases hx with rfl | rfl <;> exact id
  have hm : ∀ m, ¬ MaskCell5 c m (.cell x) := fun m h => hs h.scalar
  have hl : ∀ E, ¬ LaneCell c g E (.cell x) := by
    rintro E ⟨r, l, he, -⟩
    rcases hx with rfl | rfl <;> cases he
  have ht : (.cell x : Loc) ≠ .cell .trapsts := by rcases hx with rfl | rfl <;> exact nofun
  intro h
  cases sh <;> simp only [ShapeCell5] at h
  all_goals first
    | exact hl _ h
    | exact hm _ h
    | exact hs h
    | exact h.elim
    | (rcases h with h | h
       · first | exact hl _ h | exact hm _ h
       · first | exact hm _ h | exact hs h | exact ht h)
    | (obtain ⟨_, _, he⟩ := h
       rcases hx with rfl | rfl <;> cases he)

/-- At the callback boundary, STATUS (so SCC) and MODE keep their values. -/
theorem vint_status_mode (hk : i.cls ∈ Families.Cdna5.Vint.classes)
    (hf : Families.Cdna5.Vint.table i.cls = some (Hand.Cdna5.Vint.specForm sp))
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) :
    t.readCell .status = s.readCell .status ∧ t.readCell .mode = s.readCell .mode :=
  ⟨vint_unchanged hk hf h (shapeCell5_status_mode (.inl rfl)),
    vint_unchanged hk hf h (shapeCell5_status_mode (.inr rfl))⟩

/-- The shapes with a scalar destination: compares, carries, MAD64 and `V_READLANE`. -/
def scalarDst : Shape → Bool
  | .cmp .. | .fcmp .. | .carry .. | .mad64 .. | .readLane .. => true
  | _ => false

/-- At the callback boundary, a shape without a scalar destination leaves every scalar word
(SGPRs, VCC, EXEC, M0, FLAT_SCRATCH, TTMPs) unchanged. -/
theorem vint_scalar_unchanged (hk : i.cls ∈ Families.Cdna5.Vint.classes)
    (hf : Families.Cdna5.Vint.table i.cls = some (Hand.Cdna5.Vint.specForm sp))
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al)
    (hd : scalarDst sp.shape = false) {x : Cell} (hx : ScalarCell (.cell x)) :
    t.readCell x = s.readCell x := by
  refine vint_unchanged hk hf h fun hc => ?_
  have hl : ∀ E, ¬ LaneCell c (readLoc s) E (.cell x) := by
    rintro E ⟨r, l, he, -⟩
    simp only [Loc.cell.injEq] at he
    subst he
    exact hx
  cases hsh : sp.shape <;> rw [hsh] at hc hd <;> simp only [ShapeCell5] at hc
  all_goals first
    | (simp [scalarDst] at hd; done)
    | exact hl _ hc
    | exact hc.elim
    | (obtain ⟨_, _, he⟩ := hc
       simp only [Loc.cell.injEq] at he
       subst he
       exact hx)

theorem vccCell_ne_exec (hi : Bool) : c.vccCell hi ≠ .execLo ∧ c.vccCell hi ≠ .execHi := by
  unfold WaveConfig.vccCell
  split
  · exact ⟨nofun, nofun⟩
  · split <;> exact ⟨nofun, nofun⟩

/-- At the callback boundary, a compare changes no scalar word outside its mask commit. -/
theorem vint_compare_commit (hk : i.cls ∈ Families.Cdna5.Vint.classes)
    (hf : Families.Cdna5.Vint.table i.cls = some (Hand.Cdna5.Vint.specForm sp))
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) {m : MaskCommit}
    (hm : Cdna5Vint.maskCommit? sp.shape = some m) {x : Cell} (hx : ScalarCell (.cell x))
    (hn : ¬ MaskCell5 c m (.cell x)) : t.readCell x = s.readCell x := by
  refine vint_unchanged hk hf h fun hc => ?_
  cases hsh : sp.shape <;> rw [hsh] at hc hm <;> simp only [Cdna5Vint.maskCommit?] at hm <;>
    simp only [ShapeCell5] at hc
  all_goals first
    | (cases hm; done)
    | (cases hm; exact hn hc)
    | (cases hm
       rcases hc with hc | hc
       · exact hn hc
       · simp only [Loc.cell.injEq] at hc
         subst hc
         exact hx)

/-- At the callback boundary, a VOPC compare (VCC commit) leaves EXEC unchanged. -/
theorem vint_vopc_exec (hk : i.cls ∈ Families.Cdna5.Vint.classes)
    (hf : Families.Cdna5.Vint.table i.cls = some (Hand.Cdna5.Vint.specForm sp))
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al)
    (hm : Cdna5Vint.maskCommit? sp.shape = some .vcc) :
    t.readCell .execLo = s.readCell .execLo ∧ t.readCell .execHi = s.readCell .execHi := by
  refine ⟨vint_compare_commit hk hf h hm trivial ?_, vint_compare_commit hk hf h hm trivial ?_⟩ <;>
    rintro (he | he) <;> simp only [Loc.cell.injEq] at he
  · exact (vccCell_ne_exec false).1 he.symm
  · exact (vccCell_ne_exec true).1 he.symm
  · exact (vccCell_ne_exec false).2 he.symm
  · exact (vccCell_ne_exec true).2 he.symm

/-- At the callback boundary, a CMPX compare (EXEC commit) leaves VCC unchanged. -/
theorem vint_cmpx_vcc (hk : i.cls ∈ Families.Cdna5.Vint.classes)
    (hf : Families.Cdna5.Vint.table i.cls = some (Hand.Cdna5.Vint.specForm sp))
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al)
    (hm : Cdna5Vint.maskCommit? sp.shape = some .exec) (hi : Bool) :
    t.readCell (c.vccCell hi) = s.readCell (c.vccCell hi) := by
  refine vint_compare_commit hk hf h hm (scalarCell_vccCell c hi) ?_
  rintro (he | he) <;> simp only [Loc.cell.injEq] at he
  · exact (vccCell_ne_exec hi).1 he
  · exact (vccCell_ne_exec hi).2 he

/-- Slice factoring at the callback boundary: the post-state is the locked body's ExecSpec slice
applied to the cleared state. -/
theorem vint_eq_slice (hk : i.cls ∈ Families.Cdna5.Vint.classes)
    (hf : Families.Cdna5.Vint.table i.cls = some (Hand.Cdna5.Vint.specForm sp))
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) :
    ∃ r, t = Step.afterBody (applyWrites s.clearExecError.clearSetregVgprMsbHazard
      (execSlice (Step.Cdna5.lockedBody (Hand.Cdna5.Vint.specForm sp) i
          (Hand.Cdna5.Vint.specBody sp c i)).eff
        (project s.clearExecError.clearSetregVgprMsbHazard
          (Step.Cdna5.lockedBody (Hand.Cdna5.Vint.specForm sp) i
            (Hand.Cdna5.Vint.specBody sp c i)).eff))) r :=
  boundary_slice (by rw [forms5_eq_table _ hk, hf]) rfl rfl h

end Boundary

end RjIsa.Verify.Cdna5VintFrame
