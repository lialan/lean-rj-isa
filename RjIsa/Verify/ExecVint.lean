-- SPDX-License-Identifier: MIT
import RjIsa.Verify.ExecPilot
import RjIsa.Verify.VintMask
import RjIsa.Exec.Families.Vint
import RjIsa.Exec.Table
import RjIsa.Verify.ExecDppSdwa

/-!
# Lemmas about the integer VALU family (U-VINT)

V1 lemmas per glue shape (`RjIsa.Exec.Vint.Shape`, interpreted by `runShape`), instantiated for
every form of `RjIsa.Exec.Families.Vint.table` (`specForm` of a generated `Spec`).

* Reads write nothing (`vectorInput64P_locs`, `compareInputsP_locs`, `carryInRead_locs`, ...).
* Writes ⊆ the ExecSpec write set: each glue helper writes only its declared cells
  (`executeBinary32_frame`, ..., `executeCompare_frame`); per shape, `ShapeCell` is that set and
  `runShape_frame`/`specBody_frame` prove it for every shape, `classes_frame` for every class.
  VGPR results go to the lanes of `EXEC & vgpr_write_mask` only (`LaneCell`); compare masks to
  VCC (VOPC), VCC and EXEC (VOPC
  CMPX) or a scalar pair (VOP3, plus EXEC for CMPX) (`MaskCell`); carries and MAD64 to VGPR lanes
  and their scalar commit; `V_READLANE` to scalar words; `V_WRITELANE` to one VGPR word of any lane
  (it ignores EXEC); the floating compares and `V_CLREXCP` also to TRAPSTS.
* Lanes outside the write mask unchanged: at the callback boundary of `RjIsa.Exec.Table.forms`
  (which is the VINT table with the DPP/SDWA modifier paths joined, `table_forms_vint`, so the
  VINT table off those paths, `vint_exec_table`), every cell outside the shape's
  cells keeps its value (`vint_executeInstruction_frame`); every VGPR lane outside
  `EXEC & vgpr_write_mask` is unchanged for every shape but `V_WRITELANE` (`vint_inactive`).
* SCC, VCC and EXEC unchanged unless declared: STATUS (so SCC) and MODE never change
  (`vint_status_mode`); shapes without a scalar destination leave every scalar word (SGPRs, VCC,
  EXEC, M0, FLAT_SCRATCH, TTMPs) unchanged (`vint_scalar_unchanged`); VOPC compares leave EXEC
  unchanged (`vint_vcc_compare_exec`).
* Slice factoring: `vint_executeInstruction_eq_slice` (instantiating `exec_eq_slice`).
* Compare masks outside EXEC: the entry's mask is 0 there (`VintMask.cmpMirror_le_exec`) and the
  commit replaces whole registers, so in Wave64 those lanes read 0 afterwards, not their old value
  (`executeCompare_vcc_w64`, `executeCompare_vccExec_w64`, `executeFloatCompare_vcc_w64`;
  at the callback boundary `vint_vcc_compare_w64`).
-/

namespace RjIsa.Exec.Vint

open RjIsa.Operand RjIsa.Glue RjIsa.Exec.Vint RjIsa.Exec.Hand.Cdna4.Vint

variable {c : WaveConfig}

/-! ## Reads write no location -/

theorem vectorInput32BytesP_locs (c : WaveConfig) (o : Opnd) (exec : BitVec 64) (bm : BitVec 4)
    (g : Loc → BitVec 64) : writeSet ((vectorInput32BytesP c o exec bm).run g).2 = [] := by
  simp only [vectorInput32BytesP, Rd.run_bind, Rd.run_pure']
  split <;> exact vectorInput32P_locs c o exec g

theorem resolveSrcScalar64P_locs (c : WaveConfig) (ev m0 : Nat) (g : Loc → BitVec 64) :
    writeSet ((resolveSrcScalar64P c ev m0).run g).2 = [] := by
  unfold resolveSrcScalar64P
  dsimp only
  simp only [run_ite, snd_ite, writeSet_ite, noW_run, invalidEncoding, Rd.run_pure', Rd.run_map,
    writeSet_nil, writeSet_error, ite_self, resolveSrcScalarP_locs]

theorem readLane64ExecP_locs (c : WaveConfig) (o : Opnd) (lane : Nat) (g : Loc → BitVec 64) :
    writeSet ((readLane64ExecP c o lane).run g).2 = [] := by
  unfold readLane64ExecP
  split
  · rfl
  · split
    · rfl
    · split
      · simp
      · split
        · rfl
        · split
          · rfl
          · exact resolveSrcScalar64P_locs c o.ev _ g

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

theorem readLane64P_locs (c : WaveConfig) (o : Opnd) (lane : Nat) (g : Loc → BitVec 64) :
    writeSet ((readLane64P c o lane).run g).2 = [] := by
  unfold readLane64P
  simp only [Rd.run_bind]
  split
  · split
    · simp
    · split
      · simp
      · exact readLane64ExecP_locs c o lane g
  · exact readLane64ExecP_locs c o lane g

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

theorem readWaveMaskScalarP_locs (c : WaveConfig) (o : Opnd) (g : Loc → BitVec 64) :
    writeSet ((readWaveMaskScalarP c o).run g).2 = [] := by
  unfold readWaveMaskScalarP
  split
  · simp only [Rd.run_map]
    exact readScalar32P_locs c o g
  · exact readScalar64P_locs c o g

theorem readLanes64P_locs (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (g : Loc → BitVec 64) :
    ∀ ls, writeSet ((readLanes64P c o lanes ls).run g).2 = []
  | [] => rfl
  | l :: ls => by
    simp only [readLanes64P, Rd.run_bind, Rd.run_pure', run_ite, snd_ite, writeSet_ite,
      writeSet_append, readLanes64P_locs c o lanes g ls, List.append_nil, readLane64P_locs,
      writeSet_nil, ite_self]

theorem vectorInput64P_locs (c : WaveConfig) (o : Opnd) (exec : BitVec 64) (g : Loc → BitVec 64) :
    writeSet ((vectorInput64P c o exec).run g).2 = [] := by
  unfold vectorInput64P
  split
  · rfl
  · exact readLanes64P_locs c o exec g _

theorem compareInputP_locs (c : WaveConfig) (o : Opnd) (exec : BitVec 64) (bits : Nat)
    (high : Bool) (g : Loc → BitVec 64) :
    writeSet ((compareInputP c o exec bits high).run g).2 = [] := by
  unfold compareInputP
  split
  · simp only [Rd.run_bind, Rd.run_pure']
    exact vectorInput64P_locs c o exec g
  · simp only [Rd.run_bind, Rd.run_pure']
    exact vectorInput32BytesP_locs c o exec _ g

theorem compareInputsP_locs (c : WaveConfig) (exec : BitVec 64) (a b : Opnd) (bitsA bitsB : Nat)
    (mods : BitVec 64) (skip : Bool) (g : Loc → BitVec 64) :
    writeSet ((compareInputsP c exec a b bitsA bitsB mods skip).run g).2.2 = [] := by
  unfold compareInputsP
  split
  · rfl
  · simp only [Rd.run_bind, Rd.run_pure', writeSet_append, compareInputP_locs, List.append_nil]

theorem carryInRead_locs (c : WaveConfig) (srcs dsts : List Opnd) (cin : CarryIn)
    (g : Loc → BitVec 64) : writeSet ((carryInRead c srcs dsts cin).run g).2 = [] := by
  cases cin with
  | zero => rfl
  | vcc =>
    simp only [carryInRead, Rd.run_bind, run_ite, Rd.run_pure', snd_ite, writeSet_nil, ite_self]
  | sgpr s =>
    simp only [carryInRead, Rd.run_bind, run_ite, Rd.run_pure', snd_ite, writeSet_ite,
      writeSet_nil, readWaveMaskScalarP_locs, ite_self]

theorem condRead_locs (c : WaveConfig) (srcs dsts : List Opnd) (cond : Cond)
    (g : Loc → BitVec 64) : writeSet ((condRead c srcs dsts cond).run g).2 = [] := by
  cases cond with
  | vcc => simp only [condRead, Rd.run_bind, Rd.run_pure', writeSet_nil]
  | sgpr s => exact readWaveMaskScalarP_locs c _ g

theorem permSourceP_locs (c : WaveConfig) (o : Opnd) (exec : BitVec 64) (g : Loc → BitVec 64) :
    writeSet ((permSourceP c o exec).run g).2 = [] := by
  unfold permSourceP
  split
  · exact vectorInput32P_locs c o exec g
  · simp only [Rd.run_bind, Rd.run_pure']
    exact readScalar32P_locs c o g

/-! ## Lane writes -/

theorem writeVgpr64P_lane (g : Loc → BitVec 64) (reg lane : Nat) (v : BitVec 64) :
    ∀ w ∈ (writeVgpr64P c reg lane v).run g, LaneW c g lane w := by
  intro w hw x hx
  simp only [writeVgpr64P, Rd.run_bind, vgprWriteMaskP_run, Rd.run_pure'] at hw
  split at hw
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · simp only [Write.word, Write.locs, List.mem_singleton] at hx
      exact ⟨reg, hx, hc.1⟩
    · simp only [Write.word, Write.locs, List.mem_singleton] at hx
      exact ⟨reg + 1, hx, hc.1⟩
  · simp at hw

theorem writeLane64ExecP_lane (g : Loc → BitVec 64) (o : Opnd) (lane : Nat) (v : BitVec 64) :
    ∀ w ∈ (writeLane64ExecP c o lane v).run g, LaneW c g lane w := by
  intro w hw
  simp only [writeLane64ExecP] at hw
  split at hw
  · simp at hw
  · split at hw
    · simp only [Rd.run_bind] at hw
      exact writeVgpr64P_lane g _ lane v w hw
    · simp only [Rd.run_pure', List.mem_singleton] at hw
      subst hw
      exact LaneW.error g lane _

theorem writeLane64P_lane (g : Loc → BitVec 64) (o : Opnd) (lane : Nat) (v : BitVec 64) :
    ∀ w ∈ (writeLane64P c o lane v).run g, LaneW c g lane w := by
  intro w hw
  simp only [writeLane64P, Rd.run_bind] at hw
  split at hw
  · split at hw
    · simp at hw
    · simp only [Rd.run_bind, vgprWriteMaskP_run] at hw
      split at hw
      · simp at hw
      · exact writeLane64ExecP_lane g o lane v w hw
  · exact writeLane64ExecP_lane g o lane v w hw

theorem writeLanes64Aux_lane (g : Loc → BitVec 64) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 64) : ∀ (ls : List Nat),
      ∀ w ∈ (writeLanes64Aux c o lanes vals ls).run g, ∀ x ∈ w.locs,
        ∃ l ∈ ls, lanes.getLsbD l = true ∧
          ∃ r, x = .cell (.vgpr r l) ∧ (g .vgprWriteMask &&& c.laneMask).getLsbD l = true
  | [] => by intro w hw; simp [writeLanes64Aux] at hw
  | l :: ls => by
    intro w hw x hx
    simp only [writeLanes64Aux] at hw
    split at hw
    · rename_i hl
      simp only [Rd.run_bind, Rd.run_pure', List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨r, hr, hm⟩ := writeLane64P_lane g o l (vals l) w hw x hx
        exact ⟨l, List.mem_cons.2 (Or.inl rfl), hl, r, hr, hm⟩
      · obtain ⟨l', hl', h1, h2⟩ := writeLanes64Aux_lane g o lanes vals ls w hw x hx
        exact ⟨l', List.mem_cons.2 (Or.inr hl'), h1, h2⟩
    · simp only [Rd.run_bind, Rd.run_pure', List.nil_append] at hw
      obtain ⟨l', hl', h1, h2⟩ := writeLanes64Aux_lane g o lanes vals ls w hw x hx
      exact ⟨l', List.mem_cons.2 (Or.inr hl'), h1, h2⟩

theorem writeLanesMaskedAux_lane (g : Loc → BitVec 64) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) (bm : BitVec 4) : ∀ (ls : List Nat),
      ∀ w ∈ (writeLanesMaskedAux c o lanes vals bm ls).run g, ∀ x ∈ w.locs,
        ∃ l ∈ ls, lanes.getLsbD l = true ∧
          ∃ r, x = .cell (.vgpr r l) ∧ (g .vgprWriteMask &&& c.laneMask).getLsbD l = true
  | [] => by intro w hw; simp [writeLanesMaskedAux] at hw
  | l :: ls => by
    intro w hw x hx
    simp only [writeLanesMaskedAux] at hw
    split at hw
    · rename_i hl
      simp only [Rd.run_bind, Rd.run_pure', List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨r, hr, hm⟩ := writeLaneMaskedP_lane g o l (vals l) bm w hw x hx
        exact ⟨l, List.mem_cons.2 (Or.inl rfl), hl, r, hr, hm⟩
      · obtain ⟨l', hl', h1, h2⟩ := writeLanesMaskedAux_lane g o lanes vals bm ls w hw x hx
        exact ⟨l', List.mem_cons.2 (Or.inr hl'), h1, h2⟩
    · simp only [Rd.run_bind, Rd.run_pure', List.nil_append] at hw
      obtain ⟨l', hl', h1, h2⟩ := writeLanesMaskedAux_lane g o lanes vals bm ls w hw x hx
      exact ⟨l', List.mem_cons.2 (Or.inr hl'), h1, h2⟩

theorem writeLanes64P_frame (c : WaveConfig) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 64) (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((writeLanes64P c o lanes vals).run g), LaneCell c g lanes x := by
  intro x hx
  simp only [writeSet, List.mem_flatMap] at hx
  obtain ⟨w, hw, hxw⟩ := hx
  obtain ⟨l, -, h1, r, hr, h2⟩ := writeLanes64Aux_lane g o lanes vals _ w hw x hxw
  exact ⟨r, l, hr, h1, h2⟩

theorem writeLanesBytesP_frame (c : WaveConfig) (o : Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) (bm : BitVec 4) (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((writeLanesBytesP c o lanes vals bm).run g), LaneCell c g lanes x := by
  unfold writeLanesBytesP
  split
  · exact writeLanes32P_frame c o lanes vals g
  · intro x hx
    simp only [writeSet, List.mem_flatMap] at hx
    obtain ⟨w, hw, hxw⟩ := hx
    obtain ⟨l, -, h1, r, hr, h2⟩ := writeLanesMaskedAux_lane g o lanes vals _ _ w hw x hxw
    exact ⟨r, l, hr, h1, h2⟩

/-- `write_scalar_selected_lane` writes at most one VGPR word, of lane `lane mod 64`. -/
theorem writeSelectedLaneP_vgpr (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 32)
    (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((writeSelectedLaneP c o lane v).run g), ∃ r, x = .cell (.vgpr r (lane % 64)) := by
  intro x hx
  simp only [writeSelectedLaneP, Rd.run_bind, Rd.run_pure'] at hx
  split at hx
  · split at hx
    · simp only [writeSet_cons, Write.word, Write.locs, writeSet_nil, List.append_nil,
        List.mem_singleton] at hx
      exact ⟨_, hx⟩
    · simp at hx
  · simp at hx

/-- A VGPR word of lanes `lanes` stays one when the lanes shrink. -/
theorem LaneCell.mono {g : Loc → BitVec 64} {lanes E : BitVec 64} {x : Loc}
    (h : ∀ l, lanes.getLsbD l = true → c.laneMask.getLsbD l = true → E.getLsbD l = true)
    (hx : LaneCell c g lanes x) : LaneCell c g E x := by
  obtain ⟨r, l, rfl, h1, h2⟩ := hx
  refine ⟨r, l, rfl, h l h1 ?_, h2⟩
  simp only [BitVec.getLsbD_and, Bool.and_eq_true] at h2
  exact h2.2

theorem execMaskP_run (g : Loc → BitVec 64) :
    (execMaskP c).run g = execRawP.run g &&& c.laneMask := by
  simp [execMaskP]


/-! ## Scalar destinations -/

/-- A scalar storage word a scalar destination may name: an SGPR, a TTMP, EXEC, VCC,
FLAT_SCRATCH or M0 (never a VGPR, STATUS, MODE or TRAPSTS). -/
def ScalarCell : Loc → Prop
  | .cell (.sgpr _) | .cell (.ttmp _) | .cell .execLo | .cell .execHi | .cell .vccLo
  | .cell .vccHi | .cell .flatScratchLo | .cell .flatScratchHi | .cell .m0 => True
  | _ => False

/-- Every location written by `ws` is a scalar word. -/
def AllScalar (ws : List Write) : Prop := ∀ x ∈ writeSet ws, ScalarCell x

theorem AllScalar.nil : AllScalar [] := by intro x hx; simp at hx

theorem AllScalar.error (e : ExecError) : AllScalar [.error e] := by
  intro x hx; simp [Write.locs] at hx

theorem AllScalar.append {a b : List Write} (ha : AllScalar a) (hb : AllScalar b) :
    AllScalar (a ++ b) := by
  intro x hx
  rw [writeSet_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact ha x hx
  · exact hb x hx

theorem AllScalar.ite (p : Prop) [Decidable p] {a b : List Write} (ha : AllScalar a)
    (hb : AllScalar b) : AllScalar (if p then a else b) := by
  split
  · exact ha
  · exact hb

theorem AllScalar.word {x : Cell} (hx : ScalarCell (.cell x)) (v : BitVec 32) :
    AllScalar [.word x v] := by
  intro y hy
  simp only [writeSet_cons, Write.word, Write.locs, writeSet_nil, List.append_nil,
    List.mem_singleton] at hy
  subst hy
  exact hx

theorem AllScalar.bits {x : Cell} (hx : ScalarCell (.cell x)) (m v : BitVec 32) :
    AllScalar [.bits x m v] := by
  intro y hy
  simp only [writeSet_cons, Write.locs, writeSet_nil, List.append_nil, List.mem_singleton] at hy
  subst hy
  exact hx

theorem AllScalar.cons {w : Write} {ws : List Write} (hw : AllScalar [w]) (hws : AllScalar ws) :
    AllScalar (w :: ws) := AllScalar.append hw hws

theorem scalarCell_vccCell (c : WaveConfig) (hi : Bool) : ScalarCell (.cell (c.vccCell hi)) := by
  unfold WaveConfig.vccCell
  split
  · exact trivial
  · split <;> exact trivial

theorem scalarCell_flatScratchCell (c : WaveConfig) (hi : Bool) :
    ScalarCell (.cell (c.flatScratchCell hi)) := by
  unfold WaveConfig.flatScratchCell
  split
  · exact trivial
  · split <;> exact trivial

theorem setVccRawW_scalar (c : WaveConfig) (v : BitVec 64) : AllScalar (setVccRawW c v) :=
  .cons (.word (scalarCell_vccCell c false) _) (.cons (.word (scalarCell_vccCell c true) _) .nil)

theorem setVccW_scalar (c : WaveConfig) (v : BitVec 64) : AllScalar (setVccW c v) := by
  unfold setVccW
  split
  · exact setVccRawW_scalar c v
  · exact .cons (.bits (scalarCell_vccCell c false) _ _)
      (.cons (.bits (scalarCell_vccCell c true) _ _) .nil)

theorem setExecW_scalar (c : WaveConfig) (v : BitVec 64) : AllScalar (setExecW c v) :=
  .cons (.bits (by exact trivial) _ _) (.cons (.bits (by exact trivial) _ _) .nil)

theorem writeExecW_scalar (v : BitVec 64) : AllScalar (writeExecW v) :=
  .cons (.word (by exact trivial) _) (.cons (.word (by exact trivial) _) .nil)

theorem setFlatScratchW_scalar (c : WaveConfig) (v : BitVec 64) :
    AllScalar (setFlatScratchW c v) :=
  .cons (.word (scalarCell_flatScratchCell c false) _)
    (.cons (.word (scalarCell_flatScratchCell c true) _) .nil)

theorem writeSgprW_scalar (c : WaveConfig) (reg : Nat) (v : BitVec 32) :
    AllScalar (writeSgprW c reg v) := by
  unfold writeSgprW
  exact .ite _ (.word (by exact trivial) _) .nil

theorem writeSgpr64W_scalar (c : WaveConfig) (reg : Nat) (v : BitVec 64) :
    AllScalar (writeSgpr64W c reg v) := by
  unfold writeSgpr64W
  exact .ite _ (.cons (.word (by exact trivial) _) (.word (by exact trivial) _)) .nil

theorem writeTtmpP_scalar (idx : Nat) (v : BitVec 32) (g : Loc → BitVec 64) :
    AllScalar ((writeTtmpP idx v).run g) := by
  simp only [writeTtmpP, Rd.run_bind, Rd.run_pure']
  exact .ite _ (.word (by exact trivial) _) .nil

theorem writeTtmp64P_scalar (idx : Nat) (v : BitVec 64) (g : Loc → BitVec 64) :
    AllScalar ((writeTtmp64P idx v).run g) := by
  simp only [writeTtmp64P, Rd.run_bind, Rd.run_pure']
  exact .ite _ (.cons (.word (by exact trivial) _) (.word (by exact trivial) _)) .nil

theorem resolveDstWriteP_scalar (c : WaveConfig) (ev : Nat) (v : BitVec 32) (m0 : Nat)
    (g : Loc → BitVec 64) : AllScalar ((resolveDstWriteP c ev v m0).run g) := by
  unfold resolveDstWriteP
  dsimp only
  simp only [run_ite, Rd.run_bind, Rd.run_pure']
  refine .ite _ (setFlatScratchW_scalar c _) (.ite _ (setFlatScratchW_scalar c _) (.ite _
    (.ite _ .nil (writeSgprW_scalar c _ _)) (.ite _ (setVccRawW_scalar c _) (.ite _
    (setVccRawW_scalar c _) (.ite _ (writeTtmpP_scalar _ _ g) (.ite _ .nil (.ite _
    (.word (by exact trivial) _) (.ite _ (.word (by exact trivial) _) (.ite _ (.word (by exact trivial) _)
    (.error _))))))))))

theorem resolveDstWrite64P_scalar (c : WaveConfig) (ev : Nat) (v : BitVec 64)
    (g : Loc → BitVec 64) : AllScalar ((resolveDstWrite64P c ev v).run g) := by
  unfold resolveDstWrite64P
  dsimp only
  simp only [run_ite, Rd.run_pure']
  refine .ite _ .nil (.ite _ (setFlatScratchW_scalar c _) (.ite _ (.ite _ .nil
    (writeSgpr64W_scalar c _ _)) (.ite _ (setVccRawW_scalar c _) (.ite _ (writeTtmp64P_scalar _ _ g)
    (.ite _ .nil (.ite _ (writeExecW_scalar _) (.error _)))))))

theorem writeScalar32P_scalar (c : WaveConfig) (o : Opnd) (v : BitVec 32) (g : Loc → BitVec 64) :
    AllScalar ((writeScalar32P c o v).run g) := by
  have he : AllScalar ((writeScalarExecP c o v).run g) := by
    unfold writeScalarExecP
    split
    · exact .nil
    · exact resolveDstWriteP_scalar c _ _ _ g
  unfold writeScalar32P
  split
  · simp only [Rd.run_bind]
    split
    · split
      · exact .nil
      · exact he
    · exact he
  · exact he

theorem writeScalar64P_scalar (c : WaveConfig) (o : Opnd) (v : BitVec 64) (g : Loc → BitVec 64) :
    AllScalar ((writeScalar64P c o v).run g) := by
  have he : AllScalar ((writeScalar64ExecP c o v).run g) := by
    unfold writeScalar64ExecP
    split
    · exact .nil
    · exact resolveDstWrite64P_scalar c _ _ g
  unfold writeScalar64P
  simp only [Rd.run_bind]
  split
  · split
    · exact .nil
    · exact he
  · exact he

theorem writeWaveMaskScalarP_scalar (c : WaveConfig) (o : Opnd) (v : BitVec 64)
    (g : Loc → BitVec 64) : AllScalar ((writeWaveMaskScalarP c o v).run g) := by
  unfold writeWaveMaskScalarP
  split
  · exact writeScalar32P_scalar c _ _ g
  · exact writeScalar64P_scalar c _ _ g

/-- A mask commit writes only scalar words. -/
theorem runMaskCommit_scalar (c : WaveConfig) (sd : Opnd) (m : MaskCommit) (v : BitVec 64)
    (g : Loc → BitVec 64) : AllScalar ((runMaskCommit c sd m v).run g) := by
  cases m with
  | vcc => exact setVccW_scalar c v
  | vccExec => exact .append (setVccW_scalar c v) (setExecW_scalar c v)
  | sdst => exact writeWaveMaskScalarP_scalar c _ _ g
  | sdstExec =>
    simp only [runMaskCommit, Rd.run_bind, Rd.run_pure']
    exact .append (writeWaveMaskScalarP_scalar c _ _ g) (setExecW_scalar c v)

/-! ## Result publication -/

theorem callMirror_some {name : String} {m : RjArith.Mirror} {f : RjArith.Frame}
    {g : Loc → BitVec 64} {out : RjArith.MirrorOut}
    (h : (ExceptT.run (callMirror name m f)).run g = .ok (some out)) : m f = .ok out := by
  unfold callMirror at h
  split at h
  · rename_i o ho
    simp only [run_pureX, Except.ok.injEq, Option.some.injEq] at h
    rw [ho, h]
  · split at h
    · simp at h
    · simp [run_gap] at h

theorem vector32ResultP_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst : Opnd) (lanes : BitVec 64) (rs : List Write)
    (ops : List (String × RjArith.Operand)) (ad : Bool) (bm : BitVec 4)
    (fixed : Option (BitVec 64)) (g : Loc → BitVec 64)
    {a : List Write × Option RjArith.MirrorOut} (hrs : writeSet rs = [])
    (h : (ExceptT.run (vector32ResultP c name m flags mods dst lanes rs ops ad bm fixed)).run g =
      .ok a) :
    ∀ x ∈ writeSet a.1, LaneCell c g lanes x := by
  simp only [vector32ResultP, run_bindX, run_liftRd, runX_ite, run_pureX] at h
  intro x hx
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    simp [hrs] at hx
  · split at h
    · rename_i out? _
      cases out? with
      | none =>
        simp only [run_pureX, Except.ok.injEq] at h
        subst h
        simp [hrs, Write.locs] at hx
      | some out =>
        simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at h
        subst h
        simp only [writeSet_append, hrs, List.nil_append] at hx
        exact writeLanesBytesP_frame c dst lanes _ bm g x hx
    · cases h

theorem vector64ResultP_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst : Opnd) (lanes : BitVec 64) (rs : List Write)
    (ops : List (String × RjArith.Operand)) (ad : Bool) (fixed : Option (BitVec 64))
    (g : Loc → BitVec 64) {a : List Write × Option RjArith.MirrorOut} (hrs : writeSet rs = [])
    (h : (ExceptT.run (vector64ResultP c name m flags mods dst lanes rs ops ad fixed)).run g =
      .ok a) :
    ∀ x ∈ writeSet a.1, LaneCell c g lanes x := by
  simp only [vector64ResultP, run_bindX, run_liftRd, runX_ite, run_pureX] at h
  intro x hx
  split at h
  · simp only [Except.ok.injEq] at h
    subst h
    simp [hrs] at hx
  · split at h
    · rename_i out? _
      cases out? with
      | none =>
        simp only [run_pureX, Except.ok.injEq] at h
        subst h
        simp [hrs, Write.locs] at hx
      | some out =>
        simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at h
        subst h
        simp only [writeSet_append, hrs, List.nil_append] at hx
        exact writeLanes64P_frame c dst lanes _ g x hx
    · cases h


/-! ## Glue frames

`E` is `EXEC & lane_mask` on the valuation; `LaneCell c g E` also requires the VGPR write mask,
so it is exactly the VGPR words of the lanes of `EXEC & vgpr_write_mask`. -/

/-- Some commit of `commit` writes `x`. -/
def CommitCell (commit : BitVec 64 → Rd (List Write)) (g : Loc → BitVec 64) (x : Loc) : Prop :=
  ∃ v, x ∈ writeSet ((commit v).run g)

theorem executeUnary32B_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst a : Opnd) (dB : BitVec 4) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executeUnary32B c name m flags mods dst a dB)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  simp only [executeUnary32B, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
  · split at hr
    · rename_i a' ha
      obtain ⟨ws, o⟩ := a'
      simp only [Except.ok.injEq] at hr; subst hr
      exact vector32ResultP_frame c _ _ _ _ dst _ _ _ _ _ _ g (vectorInput32P_locs c a _ g) ha x hx
    · cases hr

theorem executeBinary32_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst a b : Opnd) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executeBinary32 c name m flags mods dst a b)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  simp only [executeBinary32, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
  · split at hr
    · rename_i a' ha
      obtain ⟨ws, o⟩ := a'
      simp only [Except.ok.injEq] at hr; subst hr
      exact vector32ResultP_frame c _ _ _ _ dst _ _ _ _ _ _ g
        (by simp [vectorInput32P_locs]) ha x hx
    · cases hr

theorem executeTernary32_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst a b cc : Opnd) (aB bB : BitVec 4) (cb : Nat)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executeTernary32 c name m flags mods dst a b cc aB bB cb)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  simp only [executeTernary32, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
  · split at hr
    · rename_i a' ha
      obtain ⟨ws, o⟩ := a'
      simp only [Except.ok.injEq] at hr; subst hr
      refine LaneCell.mono (fun l h1 _ => ?_) (vector32ResultP_frame c _ _ _ _ dst _ _ _ _ _ _ g
        (by simp [vectorInput32BytesP_locs, vectorInput32P_locs]) ha x hx)
      simp only [BitVec.getLsbD_and, Bool.and_eq_true] at h1
      exact h1.1
    · cases hr

theorem executeCarry32_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst a b : Opnd) (cin : BitVec 64) (rs : List Write)
    (commit : BitVec 64 → Rd (List Write)) (hrs : writeSet rs = []) (g : Loc → BitVec 64)
    (r : Result)
    (hr : (ExceptT.run (executeCarry32 c name m flags mods dst a b cin rs commit)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x ∨ CommitCell commit g x := by
  simp only [executeCarry32, run_bindX, run_liftRd] at hr
  intro x hx
  split at hr
  · rename_i a' ha
    obtain ⟨ws, o⟩ := a'
    have hf := vector32ResultP_frame c _ _ _ _ dst _ _ _ _ _ _ g
      (by simp [hrs, vectorInput32P_locs]) ha
    have hm : ∀ y, LaneCell c g ((execMaskP c).run g &&& (vgprWriteMaskP c).run g) y →
        LaneCell c g ((execMaskP c).run g) y := fun y =>
      LaneCell.mono fun l h1 _ => by
        simp only [BitVec.getLsbD_and, Bool.and_eq_true] at h1; exact h1.1
    cases o with
    | none =>
      simp only [run_pureX, Except.ok.injEq] at hr; subst hr
      exact .inl (hm x (hf x hx))
    | some out =>
      simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr; subst hr
      simp only [writeSet_append, List.mem_append] at hx
      rcases hx with hx | hx
      · exact .inl (hm x (hf x hx))
      · exact .inr ⟨_, hx⟩
  · cases hr


theorem LaneCell.and_left {g : Loc → BitVec 64} {E F : BitVec 64} {x : Loc}
    (hx : LaneCell c g (E &&& F) x) : LaneCell c g E x :=
  LaneCell.mono (fun l h1 _ => by
    simp only [BitVec.getLsbD_and, Bool.and_eq_true] at h1; exact h1.1) hx

theorem executeInteger16_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (n : Nat) (zh full : Bool) (dst a b cc : Opnd)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executeInteger16 c name m flags mods n zh full dst a b cc)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  simp only [executeInteger16, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
  · split at hr
    · rename_i a' ha
      obtain ⟨ws, o⟩ := a'
      simp only [Except.ok.injEq] at hr; subst hr
      refine vector32ResultP_frame c _ _ _ _ dst _ _ _ _ _ _ g ?_ ha x hx
      simp only [writeSet_append, vectorInput32BytesP_locs, List.nil_append, run_ite, snd_ite,
        writeSet_ite, Rd.run_pure', writeSet_nil, ite_self]
    · cases hr

theorem executeConditional_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst a b : Opnd) (cond : BitVec 64) (rs : List Write)
    (hrs : writeSet rs = []) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executeConditional c name m flags mods dst a b cond rs)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  simp only [executeConditional, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
  · split at hr
    · rename_i a' ha
      obtain ⟨ws, o⟩ := a'
      simp only [Except.ok.injEq] at hr; subst hr
      exact LaneCell.and_left (vector32ResultP_frame c _ _ _ _ dst _ _ _ _ _ _ g
        (by simp [hrs, vectorInput32P_locs]) ha x hx)
    · cases hr

theorem executeShift64_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst a b : Opnd) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executeShift64 c name m flags mods dst a b)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  simp only [executeShift64, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
  · split at hr
    · rename_i a' ha
      obtain ⟨ws, o⟩ := a'
      simp only [Except.ok.injEq] at hr; subst hr
      exact vector64ResultP_frame c _ _ _ _ dst _ _ _ _ _ g
        (by simp [vectorInput32P_locs, vectorInput64P_locs]) ha x hx
    · cases hr

theorem executeShiftAdd64_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst a b cc : Opnd) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executeShiftAdd64 c name m flags mods dst a b cc)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  simp only [executeShiftAdd64, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
  · split at hr
    · rename_i a' ha
      obtain ⟨ws, o⟩ := a'
      simp only [Except.ok.injEq] at hr; subst hr
      exact vector64ResultP_frame c _ _ _ _ dst _ _ _ _ _ g
        (by simp [vectorInput32P_locs, vectorInput64P_locs]) ha x hx
    · cases hr

theorem executeMad64_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst a b cc : Opnd) (commit : BitVec 64 → Rd (List Write))
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executeMad64 c name m flags mods dst a b cc commit)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x ∨ CommitCell commit g x := by
  simp only [executeMad64, run_bindX, run_liftRd, runX_ite] at hr
  intro x hx
  split at hr
  · split at hr
    · rename_i o _
      cases o with
      | none =>
        simp only [run_pureX, Except.ok.injEq] at hr; subst hr; simp [Write.locs] at hx
      | some out =>
        simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr; subst hr
        exact .inr ⟨_, hx⟩
    · cases hr
  · split at hr
    · rename_i a' ha
      obtain ⟨ws, o⟩ := a'
      have hf := vector64ResultP_frame c _ _ _ _ dst _ _ _ _ _ g
        (by simp [vectorInput32P_locs, vectorInput64P_locs]) ha
      cases o with
      | none =>
        simp only [run_pureX, Except.ok.injEq] at hr; subst hr
        exact .inl (LaneCell.and_left (hf x hx))
      | some out =>
        simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr; subst hr
        simp only [writeSet_append, List.mem_append] at hx
        rcases hx with hx | hx
        · exact .inl (LaneCell.and_left (hf x hx))
        · exact .inr ⟨_, hx⟩
    · cases hr

theorem executePairMove_frame (c : WaveConfig) (dst a : Opnd) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executePairMove c dst a)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  simp only [executePairMove, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
  · split at hr
    · rename_i a' ha
      obtain ⟨ws, o⟩ := a'
      simp only [Except.ok.injEq] at hr; subst hr
      exact LaneCell.and_left (vector64ResultP_frame c _ _ _ _ dst _ _ _ _ _ g
        (vectorInput64P_locs c a _ g) ha x hx)
    · cases hr

theorem executeQsad_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst a b cc : Opnd) (packed : Bool) (g : Loc → BitVec 64)
    (r : Result)
    (hr : (ExceptT.run (executeQsad c name m flags mods dst a b cc packed)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  simp only [executeQsad, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
  · split at hr
    · split at hr
      · rename_i a' ha
        obtain ⟨ws, o⟩ := a'
        simp only [Except.ok.injEq] at hr; subst hr
        exact LaneCell.and_left (vector64ResultP_frame c _ _ _ _ dst _ _ _ _ _ g
          (by simp [vectorInput32P_locs, vectorInput64P_locs]) ha x hx)
      · cases hr
    · split at hr
      · simp only [Except.ok.injEq] at hr; subst hr
        simp [vectorInput32P_locs, vectorInput64P_locs] at hx
      · split at hr
        · rename_i o _
          cases o with
          | none =>
            simp only [run_pureX, Except.ok.injEq] at hr; subst hr
            simp [vectorInput32P_locs, vectorInput64P_locs, Write.locs] at hx
          | some out =>
            simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr; subst hr
            simp only [writeSet_append, vectorInput32P_locs, vectorInput64P_locs, List.nil_append,
              List.mem_append] at hx
            rcases hx with ((hx | hx) | hx) | hx <;>
              exact LaneCell.and_left (writeLanes32P_frame c _ _ _ g x hx)
        · cases hr


theorem executePermB32_frame (c : WaveConfig) (mods : BitVec 64) (dst a b sel : Opnd)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executePermB32 c mods dst a b sel)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  simp only [executePermB32, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
  · split at hr
    · exact executeTernary32_frame c _ _ _ _ dst a b sel _ _ _ g r hr x hx
    · split at hr
      · simp only [run_bindX, run_liftRd, runX_ite, run_pureX] at hr
        split at hr
        · simp only [Except.ok.injEq] at hr; subst hr
          simp [permSourceP_locs, vectorInput32P_locs] at hx
        · split at hr
          · rename_i o _
            cases o with
            | none =>
              simp only [run_pureX, Except.ok.injEq] at hr; subst hr
              simp [permSourceP_locs, vectorInput32P_locs, Write.locs] at hx
            | some out =>
              simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr; subst hr
              simp only [writeSet_append, permSourceP_locs, vectorInput32P_locs,
                List.nil_append] at hx
              exact LaneCell.and_left (writeLanes32P_frame c dst _ _ g x hx)
          · cases hr
      · simp only [run_bindX, run_liftRd, runX_ite, run_pureX] at hr
        split at hr
        · simp only [Except.ok.injEq] at hr; subst hr
          simp [permSourceP_locs, readScalar32P_locs] at hx
        · split at hr
          · rename_i o _
            cases o with
            | none =>
              simp only [run_pureX, Except.ok.injEq] at hr; subst hr
              simp [permSourceP_locs, readScalar32P_locs, Write.locs] at hx
            | some out =>
              simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr; subst hr
              simp only [writeSet_append, permSourceP_locs, readScalar32P_locs,
                List.nil_append] at hx
              exact LaneCell.and_left (writeLanes32P_frame c dst _ _ g x hx)
          · cases hr

/-- `V_READLANE`/`V_READFIRSTLANE` write only scalar words. -/
theorem executeReadLane_frame (c : WaveConfig) (first : Bool) (dst src : Opnd) (lane : Nat)
    (rs : List Write) (hrs : writeSet rs = []) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executeReadLane c first dst src lane rs)).run g = .ok r) :
    AllScalar r.writes := by
  intro x hx
  by_cases he : ((execMaskP c).run g == 0) = true
  all_goals
    cases first
    all_goals
      simp only [executeReadLane, run_bindX, run_liftRd, runX_ite, run_pureX, he,
        Bool.false_eq_true, ↓reduceIte] at hr
      split at hr
      · simp only [Except.ok.injEq] at hr; subst hr
        simp [hrs, readLane32P_locs] at hx
      · split at hr
        · rename_i o _
          cases o with
          | none =>
            simp only [run_pureX, Except.ok.injEq] at hr; subst hr
            simp [hrs, readLane32P_locs, Write.locs] at hx
          | some out =>
            simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr; subst hr
            simp only [writeSet_append, hrs, readLane32P_locs, List.nil_append] at hx
            exact writeScalar32P_scalar c dst _ g x hx
        · cases hr

/-- `V_WRITELANE` writes at most one VGPR word. -/
theorem executeWriteLane_frame (c : WaveConfig) (dst src sel : Opnd) (g : Loc → BitVec 64)
    (r : Result) (hr : (ExceptT.run (executeWriteLane c dst src sel)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, ∃ reg l, x = .cell (.vgpr reg l) := by
  simp only [executeWriteLane, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr
    simp [readScalar32P_locs] at hx
  · split at hr
    · rename_i o _
      cases o with
      | none =>
        simp only [run_pureX, Except.ok.injEq] at hr; subst hr
        simp [readScalar32P_locs, Write.locs] at hx
      | some out =>
        simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr; subst hr
        simp only [writeSet_append, readScalar32P_locs, List.nil_append] at hx
        obtain ⟨reg, h⟩ := writeSelectedLaneP_vgpr c dst _ _ g x hx
        exact ⟨reg, _, h⟩
    · cases hr

theorem executeSwap_frame (c : WaveConfig) (dst src : Opnd) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executeSwap c dst src)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  simp only [executeSwap, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
  · split at hr
    · simp only [Except.ok.injEq] at hr; subst hr
      simp [vectorInput32P_locs] at hx
    · split at hr
      · rename_i o _
        cases o with
        | none =>
          simp only [run_pureX, Except.ok.injEq] at hr; subst hr
          simp [vectorInput32P_locs, Write.locs] at hx
        | some out =>
          simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr; subst hr
          simp only [writeSet_append, vectorInput32P_locs, List.nil_append, List.mem_append] at hx
          rcases hx with hx | hx <;> exact LaneCell.and_left (writeLanes32P_frame c _ _ _ g x hx)
      · cases hr

theorem executePermlaneSwap_frame (c : WaveConfig) (stride : Nat) (dst src : Opnd)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executePermlaneSwap c stride dst src)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  simp only [executePermlaneSwap, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  have hm : ∀ F : BitVec 64, ∀ y,
      LaneCell c g ((execRawP.run g &&& (vgprWriteMaskP c).run g) &&& F) y →
      LaneCell c g ((execMaskP c).run g) y := fun F y =>
    LaneCell.mono fun l h1 h2 => by
      simp only [BitVec.getLsbD_and, Bool.and_eq_true] at h1
      rw [execMaskP_run, BitVec.getLsbD_and, h1.1.1, h2]; rfl
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
  · split at hr
    · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
    · split at hr
      · simp only [Except.ok.injEq] at hr; subst hr
        simp [vectorInput32P_locs] at hx
      · split at hr
        · rename_i o _
          cases o with
          | none =>
            simp only [run_pureX, Except.ok.injEq] at hr; subst hr
            simp [vectorInput32P_locs, Write.locs] at hx
          | some out =>
            simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr; subst hr
            simp only [writeSet_append, vectorInput32P_locs, List.nil_append,
              List.mem_append] at hx
            rcases hx with hx | hx <;> exact hm _ x (writeLanes32P_frame c _ _ _ g x hx)
        · cases hr

theorem executeDsPermute_frame (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (dst addr data : Opnd) (offset : Nat) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executeDsPermute c name m dst addr data offset)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  simp only [executeDsPermute, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
  · split at hr
    · rename_i a' ha
      obtain ⟨ws, o⟩ := a'
      simp only [Except.ok.injEq] at hr; subst hr
      exact LaneCell.and_left (vector32ResultP_frame c _ _ _ _ dst _ _ _ _ _ _ g
        (by simp [vectorInput32P_locs]) ha x hx)
    · cases hr

theorem executeDsSwizzle_frame (c : WaveConfig) (dst src : Opnd) (offset : Nat)
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executeDsSwizzle c dst src offset)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, LaneCell c g ((execMaskP c).run g) x := by
  simp only [executeDsSwizzle, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  intro x hx
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
  · split at hr
    · rename_i a' ha
      obtain ⟨ws, o⟩ := a'
      simp only [Except.ok.injEq] at hr; subst hr
      exact LaneCell.and_left (vector32ResultP_frame c _ _ _ _ dst _ _ _ _ _ _ g
        (vectorInput32P_locs c src _ g) ha x hx)
    · cases hr

theorem executeClrexcp_frame (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run executeClrexcp).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, x = .cell .trapsts := by
  simp only [executeClrexcp, done, run_pureX, Except.ok.injEq] at hr
  subst hr
  intro x hx
  simpa [Write.locs] using hx

/-! ## Compares -/

/-- `execute_compare`: the sources write nothing; after a successful entry the mask commit
receives a mask `d` that is 0 on every lane outside EXEC. -/
theorem executeCompare_mask (c : WaveConfig) (name : String) (m : CmpMirror) (bA bB : Nat)
    (mods : BitVec 64) (a b : Opnd) (constant : Bool) (cm : BitVec 64 → Rd (List Write))
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executeCompare c name m bA bB mods a b constant cm)).run g = .ok r) :
    ∃ ws, writeSet ws = [] ∧ (r.writes = ws ∨ ∃ d, d &&& ~~~((execMaskP c).run g) = 0 ∧
      r.writes = ws ++ (cm d).run g) := by
  simp only [executeCompare, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr
    exact ⟨_, compareInputsP_locs c _ a b bA bB mods constant g, .inl rfl⟩
  · split at hr
    · rename_i o ho
      cases o with
      | none =>
        simp only [run_pureX, Except.ok.injEq] at hr; subst hr
        refine ⟨_, ?_, .inl rfl⟩
        simp [compareInputsP_locs, Write.locs]
      | some out =>
        simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr; subst hr
        refine ⟨_, compareInputsP_locs c _ a b bA bB mods constant g, .inr ⟨_, ?_, rfl⟩⟩
        exact VintMask.cmpMirror_le_exec m _ _ (VintMask.kernelFrame_exec ..) out
          (callMirror_some ho)
    · cases hr

theorem executeCompare_frame (c : WaveConfig) (name : String) (m : CmpMirror) (bA bB : Nat)
    (mods : BitVec 64) (a b : Opnd) (constant : Bool) (cm : BitVec 64 → Rd (List Write))
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executeCompare c name m bA bB mods a b constant cm)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, CommitCell cm g x := by
  intro x hx
  obtain ⟨ws, hws, h | ⟨d, -, h⟩⟩ := executeCompare_mask c name m bA bB mods a b constant
    cm g r hr <;> rw [h] at hx
  · simp [hws] at hx
  · simp only [writeSet_append, hws, List.nil_append] at hx
    exact ⟨d, hx⟩

/-- `execute_float_compare`: as `executeCompare_mask`, then TRAPSTS. -/
theorem executeFloatCompare_mask (c : WaveConfig) (name : String) (m : CmpMirror) (bits : Nat)
    (mods : BitVec 64) (a b : Opnd) (cm : BitVec 64 → Rd (List Write))
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executeFloatCompare c name m bits mods a b cm)).run g = .ok r) :
    ∃ ws tw, writeSet ws = [] ∧ (∀ x ∈ writeSet tw, x = .cell .trapsts) ∧
      (r.writes = ws ∨ ∃ d, d &&& ~~~((execMaskP c).run g) = 0 ∧
        r.writes = ws ++ (cm d).run g ++ tw) := by
  simp only [executeFloatCompare, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
  have ht0 : ∀ x ∈ writeSet ([] : List Write), x = .cell .trapsts := by simp
  split at hr
  · simp only [Except.ok.injEq] at hr; subst hr
    exact ⟨_, [], compareInputsP_locs c _ a b bits bits mods _ g, ht0, .inl rfl⟩
  · split at hr
    · rename_i o ho
      cases o with
      | none =>
        simp only [run_pureX, Except.ok.injEq] at hr; subst hr
        refine ⟨_, [], ?_, ht0, .inl rfl⟩
        simp [compareInputsP_locs, Write.locs]
      | some out =>
        simp only [run_bindX, run_liftRd, run_pureX, Except.ok.injEq] at hr; subst hr
        refine ⟨_, _, compareInputsP_locs c _ a b bits bits mods _ g, ?_, .inr ⟨_, ?_, rfl⟩⟩
        · intro x hx
          split at hx
          · simp at hx
          · simpa [Write.locs] using hx
        · exact VintMask.cmpMirror_le_exec m _ _ (VintMask.kernelFrame_exec ..) out
            (callMirror_some ho)
    · cases hr

theorem executeFloatCompare_frame (c : WaveConfig) (name : String) (m : CmpMirror) (bits : Nat)
    (mods : BitVec 64) (a b : Opnd) (cm : BitVec 64 → Rd (List Write))
    (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (executeFloatCompare c name m bits mods a b cm)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, CommitCell cm g x ∨ x = .cell .trapsts := by
  intro x hx
  obtain ⟨ws, tw, hws, htw, h | ⟨d, -, h⟩⟩ := executeFloatCompare_mask c name m bits mods a b
    cm g r hr <;> rw [h] at hx
  · simp [hws] at hx
  · simp only [writeSet_append, hws, List.nil_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact .inl ⟨d, hx⟩
    · exact .inr (htw x hx)


/-! ## Mask commits -/

/-- The cells a mask commit writes: VCC (`set_vcc_mask`), VCC and EXEC (VOPC CMPX), scalar words
(the VOP3 SDST pair, and EXEC for VOP3 CMPX). -/
def MaskCell (c : WaveConfig) : MaskCommit → Loc → Prop
  | .vcc, x => x = .cell (c.vccCell false) ∨ x = .cell (c.vccCell true)
  | .vccExec, x => (x = .cell (c.vccCell false) ∨ x = .cell (c.vccCell true)) ∨
      x = .cell .execLo ∨ x = .cell .execHi
  | .sdst, x | .sdstExec, x => ScalarCell x

theorem setVccW_cells (c : WaveConfig) (v : BitVec 64) :
    ∀ x ∈ writeSet (setVccW c v), x = .cell (c.vccCell false) ∨ x = .cell (c.vccCell true) := by
  intro x hx
  unfold setVccW at hx
  split at hx <;> simpa [setVccRawW, Write.word, Write.locs] using hx

theorem setExecW_cells (c : WaveConfig) (v : BitVec 64) :
    ∀ x ∈ writeSet (setExecW c v), x = .cell .execLo ∨ x = .cell .execHi := by
  intro x hx
  simpa [setExecW, Write.locs] using hx

theorem runMaskCommit_cells (c : WaveConfig) (sd : Opnd) (m : MaskCommit) (v : BitVec 64)
    (g : Loc → BitVec 64) : ∀ x ∈ writeSet ((runMaskCommit c sd m v).run g), MaskCell c m x := by
  intro x hx
  cases m with
  | vcc => exact setVccW_cells c v x hx
  | vccExec =>
    simp only [runMaskCommit, Rd.run_pure', writeSet_append, List.mem_append] at hx
    rcases hx with hx | hx
    · exact .inl (setVccW_cells c v x hx)
    · exact .inr (setExecW_cells c v x hx)
  | sdst => exact runMaskCommit_scalar c sd .sdst v g x hx
  | sdstExec => exact runMaskCommit_scalar c sd .sdstExec v g x hx

theorem MaskCell.scalar {c : WaveConfig} {m : MaskCommit} {x : Loc} (h : MaskCell c m x) :
    ScalarCell x := by
  cases m with
  | vcc => rcases h with rfl | rfl <;> exact scalarCell_vccCell c _
  | vccExec =>
    rcases h with (rfl | rfl) | rfl | rfl
    · exact scalarCell_vccCell c _
    · exact scalarCell_vccCell c _
    · exact trivial
    · exact trivial
  | sdst => exact h
  | sdstExec => exact h

/-! ## Shapes -/

/-- The locations a VINT shape may write on the valuation `g`, with `E = EXEC & lane_mask`
(`LaneCell` also requires the VGPR write mask):

* compares: the mask commit's cells (`MaskCell`), and TRAPSTS for the floating compares;
* the carry and MAD64 shapes: VGPR words of the lanes of `E` and the commit's scalar words;
* `V_READLANE`/`V_READFIRSTLANE`: scalar words;
* `V_WRITELANE`: one VGPR word of any lane (`write_scalar_selected_lane` ignores EXEC and the
  write mask);
* `V_CLREXCP`: TRAPSTS; `V_NOP`: nothing;
* every other shape: VGPR words of the lanes of `E`. -/
def ShapeCell (c : WaveConfig) (g : Loc → BitVec 64) : Shape → Loc → Prop
  | .cmp _ _ _ _ _ _ m _, x => MaskCell c m x
  | .fcmp _ _ _ _ _ m _, x => MaskCell c m x ∨ x = .cell .trapsts
  | .carry _ _ _ _ _ _ m _, x => LaneCell c g ((execMaskP c).run g) x ∨ MaskCell c m x
  | .mad64 .., x => LaneCell c g ((execMaskP c).run g) x ∨ MaskCell c .sdst x
  | .readLane .., x => ScalarCell x
  | .writeLane .., x => ∃ r l, x = .cell (.vgpr r l)
  | .nop, _ => False
  | .clrexcp, x => x = .cell .trapsts
  | _, x => LaneCell c g ((execMaskP c).run g) x

theorem commitCell_mask {c : WaveConfig} {sd : Opnd} {m : MaskCommit} {g : Loc → BitVec 64}
    {x : Loc} (h : CommitCell (runMaskCommit c sd m) g x) : MaskCell c m x := by
  obtain ⟨v, hv⟩ := h
  exact runMaskCommit_cells c sd m v g x hv

/-- Every glue shape writes only its `ShapeCell`s. -/
theorem runShape_frame (sp : Shape) (entry : String) (c : WaveConfig) (i : Decode.DecodedInst)
    (srcs dsts : List Opnd) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (runShape sp entry c i srcs dsts)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, ShapeCell c g sp x := by
  intro x hx
  cases sp with
  | cmp m bA bB mods a b cm sd =>
    exact commitCell_mask (executeCompare_frame c _ _ _ _ _ _ _ _ _ g r hr x hx)
  | fcmp m bits mods a b cm sd =>
    rcases executeFloatCompare_frame c _ _ _ _ _ _ _ g r hr x hx with h | h
    · exact .inl (commitCell_mask h)
    · exact .inr h
  | unary => exact executeUnary32B_frame c _ _ _ _ _ _ _ g r hr x hx
  | binary => exact executeBinary32_frame c _ _ _ _ _ _ _ g r hr x hx
  | ternary => exact executeTernary32_frame c _ _ _ _ _ _ _ _ _ _ _ g r hr x hx
  | int16 => exact executeInteger16_frame c _ _ _ _ _ _ _ _ _ _ _ g r hr x hx
  | carry m mods d a b cin cm sd =>
    simp only [runShape, run_bindX, run_liftRd] at hr
    rcases executeCarry32_frame c _ _ _ _ _ _ _ _ _ _ (carryInRead_locs c srcs dsts cin g) g r hr
      x hx with h | h
    · exact .inl h
    · exact .inr (commitCell_mask h)
  | cndmask m mods d a b cond =>
    simp only [runShape, run_bindX, run_liftRd, runX_ite, run_pureX] at hr
    split at hr
    · simp only [Except.ok.injEq] at hr; subst hr; simp at hx
    · exact executeConditional_frame c _ _ _ _ _ _ _ _ _ (condRead_locs c srcs dsts cond g) g r hr
        x hx
  | shift64 => exact executeShift64_frame c _ _ _ _ _ _ _ g r hr x hx
  | shiftAdd64 => exact executeShiftAdd64_frame c _ _ _ _ _ _ _ _ g r hr x hx
  | mad64 =>
    rcases executeMad64_frame c _ _ _ _ _ _ _ _ _ g r hr x hx with h | h
    · exact .inl h
    · exact .inr (commitCell_mask h)
  | pairMove => exact executePairMove_frame c _ _ g r hr x hx
  | qsad => exact executeQsad_frame c _ _ _ _ _ _ _ _ _ g r hr x hx
  | perm => exact executePermB32_frame c _ _ _ _ _ g r hr x hx
  | readLane first d a lane =>
    simp only [runShape] at hr
    split at hr
    · exact executeReadLane_frame c true _ _ 0 [] rfl g r hr x hx
    · simp only [run_bindX, run_liftRd] at hr
      exact executeReadLane_frame c false _ _ _ _ (readScalar32P_locs c _ g) g r hr x hx
  | writeLane => exact executeWriteLane_frame c _ _ _ g r hr x hx
  | swap => exact executeSwap_frame c _ _ g r hr x hx
  | permlaneSwap => exact executePermlaneSwap_frame c _ _ _ g r hr x hx
  | dsPermute => exact executeDsPermute_frame c _ _ _ _ _ _ g r hr x hx
  | dsSwizzle => exact executeDsSwizzle_frame c _ _ _ g r hr x hx
  | nop =>
    simp only [runShape, done, run_pureX, Except.ok.injEq] at hr; subst hr; simp at hx
  | clrexcp => exact executeClrexcp_frame g r hr x hx

/-- A class body (the modifier-path gap, else the shape) writes only its shape's cells. -/
theorem specBody_frame (s : Spec) (c : WaveConfig) (i : Decode.DecodedInst)
    (srcs dsts : List Opnd) (g : Loc → BitVec 64) (r : Result)
    (hr : (ExceptT.run (specBody s c i srcs dsts)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, ShapeCell c g s.shape x := by
  unfold specBody at hr
  split at hr
  · simp at hr
  · exact runShape_frame s.shape s.entry c i srcs dsts g r hr



/-! ## The VINT table and the callback boundary -/

theorem preserveSccP_valu (dsts : List Opnd) (g : Loc → BitVec 64) :
    (preserveSccP false dsts).run g = false := by
  cases dsts <;> rfl

/-- `execute_instruction_locked` of a non-SALU form adds no write to its body's writes. -/
theorem lockedX_frame_valu (c : WaveConfig) (isValu : Bool) (dsts : List Opnd) (body : Body)
    (g : Loc → BitVec 64) (P : Loc → Prop) (r : Result)
    (hb : ∀ r', (ExceptT.run body).run g = .ok r' → ∀ x ∈ writeSet r'.writes, P x)
    (h : (ExceptT.run (Step.lockedX c isValu false dsts body)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, P x := by
  simp only [Step.lockedX, run_bindX, run_liftRd, runX_ite, run_pureX, preserveSccP_valu,
    Bool.false_eq_true, ↓reduceIte] at h
  intro x hx
  split at h
  · simp only [Except.ok.injEq] at h; subst h; simp [Write.locs] at hx
  · split at h
    · rename_i r' hr'
      simp only [Except.ok.injEq] at h; subst h
      simp only [writeSet_cons, Write.locs, List.nil_append, List.append_nil] at hx
      exact hb r' hr' x hx
    · cases h

/-- The family (its table with the modifier paths joined) is one of
`RjIsa.Exec.Table.families`. -/
theorem mem_families : (Families.DppSdwa.withModifiers Families.Vint.table,
    Families.Vint.classes) ∈ Table.families ++ Table.memFamilies := by
  simp [Table.families]

/-- No VINT class has a pilot, U-SALU or U-SCTRL form, and every one has a VINT form. -/
theorem vint_classes_tables : (Families.Vint.classes.all fun cls =>
    (Cdna4.formsWith none cls).isNone && (Families.Salu.table cls).isNone &&
      (Families.Sctrl.table cls).isNone && (Families.Vint.table cls).isSome) = true :=
  List.all_eq_true.2 fun _ hk => by
    have hv := Table.family_covers mem_families hk
    simp only [Families.DppSdwa.withModifiers, Option.isSome_map] at hv
    simp only [Table.family_pilot mem_families hk,
      Table.family_none mem_families (t' := Families.Salu.table) (cs' := Families.Salu.classes)
        (by simp [Table.families]) (by decide) hk,
      Table.family_none mem_families (t' := Families.Sctrl.table) (cs' := Families.Sctrl.classes)
        (by simp [Table.families]) (by decide) hk, hv, Option.isNone_none, Bool.and_true]

/-- On a VINT class the production table (`RjIsa.Exec.Table.forms`, which the O1 executor and
the FFI backend run) is the VINT table with the DPP/SDWA modifier paths joined. -/
theorem table_forms_vint {cls : Nat} (h : cls ∈ Families.Vint.classes) :
    Table.forms cls = (Families.Vint.table cls).map (Families.DppSdwa.compose cls) :=
  Table.forms_of_family (t := Families.DppSdwa.withModifiers Families.Vint.table)
    (by simp [Table.families]) h

/-- Off the DPP/SDWA modifier paths a VINT instruction executes as on the VINT table. -/
theorem vint_exec_table {i : Decode.DecodedInst} {s : WaveState c}
    (hc : i.cls ∈ Families.Vint.classes) (hm : Families.DppSdwa.modifierPath i = false) :
    Step.executeInstruction c i s Table.forms =
      Step.executeInstruction c i s Families.Vint.table := by
  unfold Step.executeInstruction
  rw [table_forms_vint hc]
  cases Families.Vint.table i.cls with
  | none => rfl
  | some f => simp only [Option.map_some, DppSdwa.compose_lockedBody hm]

theorem vint_table_spec {cls : Nat} {f : Cdna4.Form} (h : Families.Vint.table cls = some f) :
    ∃ sp, f = specForm sp := by
  simp only [Families.Vint.table, Option.map_eq_some_iff] at h
  obtain ⟨sp, -, rfl⟩ := h
  exact ⟨sp, rfl⟩

/-- The callback boundary of a VINT class: the instruction's descriptor `sp`, and every cell
outside its shape's cells (`ShapeCell` on the pre-state) keeps its value. -/
theorem vint_executeInstruction_frame {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} (hc : i.cls ∈ Families.Vint.classes)
    (hm : Families.DppSdwa.modifierPath i = false)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) :
    ∃ sp : Spec, Families.Vint.table i.cls = some (specForm sp) ∧
      ∀ x : Cell, ¬ ShapeCell c (readLoc s) sp.shape (.cell x) → t.readCell x = s.readCell x := by
  rw [vint_exec_table hc hm] at h
  unfold Step.executeInstruction at h
  split at h
  · cases h
  · rename_i f hf
    obtain ⟨sp, rfl⟩ := vint_table_spec hf
    refine ⟨sp, hf, ?_⟩
    split at h
    · cases h
    · rename_i t' r hrun
      simp only [Outcome.done.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      obtain ⟨hr, rfl⟩ := runBody_ok_iff.1 hrun
      intro x hx
      rw [Step.afterBody, readCell_applyEvents, readCell_raiseAluCauses]
      apply readCell_applyWrites
      intro hm
      exact hx (lockedX_frame_valu c _ _ _ _ _ r
        (fun r' h' => specBody_frame sp c i _ _ _ r' h') hr _ hm)

/-- The callback boundary of a VINT class through the slice: the post-state is the slice
execution of the locked body (`exec_eq_slice`), with the reported ALU causes raised and the
events applied (`Step.afterBody`). -/
theorem vint_executeInstruction_eq_slice {i : Decode.DecodedInst} {s t : WaveState c}
    {e : Effects} {al : List Allow} (hc : i.cls ∈ Families.Vint.classes)
    (hm : Families.DppSdwa.modifierPath i = false)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) :
    ∃ (sp : Spec) (r : Result), Families.Vint.table i.cls = some (specForm sp) ∧
      t = Step.afterBody (applyWrites s (execSlice (Step.lockedBody c (specForm sp) i).eff
        (project s (Step.lockedBody c (specForm sp) i).eff))) r := by
  rw [vint_exec_table hc hm] at h
  unfold Step.executeInstruction at h
  split at h
  · cases h
  · rename_i f hf
    obtain ⟨sp, rfl⟩ := vint_table_spec hf
    split at h
    · cases h
    · rename_i t' r hrun
      simp only [Outcome.done.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      obtain ⟨hr, -⟩ := runBody_ok_iff.1 hrun
      have := runBody_eq_slice hr
      rw [hrun, Except.ok.injEq, Prod.mk.injEq] at this
      exact ⟨sp, r, hf, by rw [this.1]⟩

/-! ## Boundary corollaries -/

theorem LaneCell.vgpr {g : Loc → BitVec 64} {lanes : BitVec 64} {x : Loc}
    (h : LaneCell c g lanes x) : ∃ r l, x = .cell (.vgpr r l) := by
  obtain ⟨r, l, rfl, -, -⟩ := h
  exact ⟨r, l, rfl⟩

/-- A shape writes VGPR words, scalar words and TRAPSTS only. -/
theorem shapeCell_kinds {g : Loc → BitVec 64} {sp : Shape} {x : Loc} (h : ShapeCell c g sp x) :
    (∃ r l, x = .cell (.vgpr r l)) ∨ ScalarCell x ∨ x = .cell .trapsts := by
  cases sp with
  | cmp => exact .inr (.inl (MaskCell.scalar h))
  | fcmp =>
    rcases h with h | h
    · exact .inr (.inl (MaskCell.scalar h))
    · exact .inr (.inr h)
  | carry =>
    rcases h with h | h
    · exact .inl (LaneCell.vgpr h)
    · exact .inr (.inl (MaskCell.scalar h))
  | mad64 =>
    rcases h with h | h
    · exact .inl (LaneCell.vgpr h)
    · exact .inr (.inl (MaskCell.scalar h))
  | readLane => exact .inr (.inl h)
  | writeLane => exact .inl h
  | nop => exact h.elim
  | clrexcp => exact .inr (.inr h)
  | unary => exact .inl (LaneCell.vgpr h)
  | binary => exact .inl (LaneCell.vgpr h)
  | ternary => exact .inl (LaneCell.vgpr h)
  | int16 => exact .inl (LaneCell.vgpr h)
  | cndmask => exact .inl (LaneCell.vgpr h)
  | shift64 => exact .inl (LaneCell.vgpr h)
  | shiftAdd64 => exact .inl (LaneCell.vgpr h)
  | pairMove => exact .inl (LaneCell.vgpr h)
  | qsad => exact .inl (LaneCell.vgpr h)
  | perm => exact .inl (LaneCell.vgpr h)
  | swap => exact .inl (LaneCell.vgpr h)
  | permlaneSwap => exact .inl (LaneCell.vgpr h)
  | dsPermute => exact .inl (LaneCell.vgpr h)
  | dsSwizzle => exact .inl (LaneCell.vgpr h)

/-- At the callback boundary a VINT instruction leaves STATUS (so SCC) and MODE unchanged. -/
theorem vint_status_mode {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} (hc : i.cls ∈ Families.Vint.classes)
    (hm : Families.DppSdwa.modifierPath i = false)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) :
    t.readCell .status = s.readCell .status ∧ t.readCell .mode = s.readCell .mode := by
  obtain ⟨sp, -, hu⟩ := vint_executeInstruction_frame hc hm h
  constructor
  · refine hu _ fun hx => ?_
    rcases shapeCell_kinds hx with ⟨r, l, h⟩ | h | h
    · cases h
    · exact (h : False)
    · cases h
  · refine hu _ fun hx => ?_
    rcases shapeCell_kinds hx with ⟨r, l, h⟩ | h | h
    · cases h
    · exact (h : False)
    · cases h

/-- `V_WRITELANE` (the one shape that writes a lane regardless of EXEC). -/
def Shape.isWriteLane : Shape → Bool
  | .writeLane .. => true
  | _ => false

theorem shapeCell_vgpr {g : Loc → BitVec 64} {sp : Shape} (hw : sp.isWriteLane = false)
    {r l : Nat} (h : ShapeCell c g sp (.cell (.vgpr r l))) :
    LaneCell c g ((execMaskP c).run g) (.cell (.vgpr r l)) := by
  cases sp with
  | cmp => exact (MaskCell.scalar h : False).elim
  | fcmp =>
    rcases h with h | h
    · exact (MaskCell.scalar h : False).elim
    · cases h
  | carry =>
    rcases h with h | h
    · exact h
    · exact (MaskCell.scalar h : False).elim
  | mad64 =>
    rcases h with h | h
    · exact h
    · exact (MaskCell.scalar h : False).elim
  | readLane => exact (h : False).elim
  | writeLane => cases hw
  | nop => exact h.elim
  | clrexcp => cases h
  | unary => exact h
  | binary => exact h
  | ternary => exact h
  | int16 => exact h
  | cndmask => exact h
  | shift64 => exact h
  | shiftAdd64 => exact h
  | pairMove => exact h
  | qsad => exact h
  | perm => exact h
  | swap => exact h
  | permlaneSwap => exact h
  | dsPermute => exact h
  | dsSwizzle => exact h

/-- At the callback boundary, for every VINT shape but `V_WRITELANE`: a lane outside
`EXEC & vgpr_write_mask` keeps its value in every VGPR. -/
theorem vint_inactive {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} (hc : i.cls ∈ Families.Vint.classes)
    (hm : Families.DppSdwa.modifierPath i = false)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) :
    ∃ sp : Spec, Families.Vint.table i.cls = some (specForm sp) ∧
      (sp.shape.isWriteLane = false → ∀ l,
        ((execMaskP c).run (readLoc s) &&& (vgprWriteMaskP c).run (readLoc s)).getLsbD l = false →
        ∀ reg, t.readCell (.vgpr reg l) = s.readCell (.vgpr reg l)) := by
  obtain ⟨sp, hf, hu⟩ := vint_executeInstruction_frame hc hm h
  refine ⟨sp, hf, fun hw l hl reg => hu _ fun hx => ?_⟩
  obtain ⟨r', l', hx', h1, h2⟩ := shapeCell_vgpr hw hx
  simp only [Loc.cell.injEq, Cell.vgpr.injEq] at hx'
  obtain ⟨-, rfl⟩ := hx'
  rw [BitVec.getLsbD_and, h1, vgprWriteMaskP_run, h2] at hl
  cases hl

/-- The shapes that write a scalar word: the compares, the carries, MAD64 and the lane reads. -/
def Shape.writesScalar : Shape → Bool
  | .cmp .. | .fcmp .. | .carry .. | .mad64 .. | .readLane .. => true
  | _ => false

theorem shapeCell_not_scalar {g : Loc → BitVec 64} {sp : Shape} (hs : sp.writesScalar = false)
    {x : Loc} (hx : ScalarCell x) : ¬ ShapeCell c g sp x := by
  intro h
  have hv : ∀ r l, x ≠ .cell (.vgpr r l) := by
    rintro r l rfl
    exact (hx : False)
  cases sp with
  | cmp => cases hs
  | fcmp => cases hs
  | carry => cases hs
  | mad64 => cases hs
  | readLane => cases hs
  | writeLane =>
    obtain ⟨r, l, h⟩ := h
    exact hv r l h
  | nop => exact h
  | clrexcp =>
    subst h
    exact (hx : False)
  | unary => obtain ⟨r, l, h⟩ := LaneCell.vgpr h; exact hv r l h
  | binary => obtain ⟨r, l, h⟩ := LaneCell.vgpr h; exact hv r l h
  | ternary => obtain ⟨r, l, h⟩ := LaneCell.vgpr h; exact hv r l h
  | int16 => obtain ⟨r, l, h⟩ := LaneCell.vgpr h; exact hv r l h
  | cndmask => obtain ⟨r, l, h⟩ := LaneCell.vgpr h; exact hv r l h
  | shift64 => obtain ⟨r, l, h⟩ := LaneCell.vgpr h; exact hv r l h
  | shiftAdd64 => obtain ⟨r, l, h⟩ := LaneCell.vgpr h; exact hv r l h
  | pairMove => obtain ⟨r, l, h⟩ := LaneCell.vgpr h; exact hv r l h
  | qsad => obtain ⟨r, l, h⟩ := LaneCell.vgpr h; exact hv r l h
  | perm => obtain ⟨r, l, h⟩ := LaneCell.vgpr h; exact hv r l h
  | swap => obtain ⟨r, l, h⟩ := LaneCell.vgpr h; exact hv r l h
  | permlaneSwap => obtain ⟨r, l, h⟩ := LaneCell.vgpr h; exact hv r l h
  | dsPermute => obtain ⟨r, l, h⟩ := LaneCell.vgpr h; exact hv r l h
  | dsSwizzle => obtain ⟨r, l, h⟩ := LaneCell.vgpr h; exact hv r l h

/-- At the callback boundary, a VINT shape that declares no scalar destination leaves every
scalar word (SGPRs, VCC, EXEC, M0, FLAT_SCRATCH, TTMPs) unchanged. -/
theorem vint_scalar_unchanged {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} (hc : i.cls ∈ Families.Vint.classes)
    (hm : Families.DppSdwa.modifierPath i = false)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) :
    ∃ sp : Spec, Families.Vint.table i.cls = some (specForm sp) ∧
      (sp.shape.writesScalar = false → ∀ x : Cell, ScalarCell (.cell x) →
        t.readCell x = s.readCell x) := by
  obtain ⟨sp, hf, hu⟩ := vint_executeInstruction_frame hc hm h
  exact ⟨sp, hf, fun hs x hx => hu x (shapeCell_not_scalar hs hx)⟩

theorem vccCell_ne_execLo (c : WaveConfig) (b : Bool) : c.vccCell b ≠ .execLo := by
  unfold WaveConfig.vccCell
  split
  · nofun
  · split <;> nofun

theorem vccCell_ne_execHi (c : WaveConfig) (b : Bool) : c.vccCell b ≠ .execHi := by
  unfold WaveConfig.vccCell
  split
  · nofun
  · split <;> nofun

/-- The mask commit of a compare shape. -/
def Shape.maskCommit? : Shape → Option MaskCommit
  | .cmp _ _ _ _ _ _ m _ => some m
  | .fcmp _ _ _ _ _ m _ => some m
  | _ => none

theorem shapeCell_exec_vcc {g : Loc → BitVec 64} {sp : Shape} (hm : sp.maskCommit? = some .vcc)
    {x : Cell} (hx : x = .execLo ∨ x = .execHi) : ¬ ShapeCell c g sp (.cell x) := by
  have hv : ¬ MaskCell c .vcc (.cell x) := by
    rintro (h | h) <;> simp only [Loc.cell.injEq] at h <;> rcases hx with rfl | rfl
    · exact vccCell_ne_execLo c _ h.symm
    · exact vccCell_ne_execHi c _ h.symm
    · exact vccCell_ne_execLo c _ h.symm
    · exact vccCell_ne_execHi c _ h.symm
  intro h
  cases sp
  case cmp m _ _ _ _ _ _ _ =>
    simp only [Shape.maskCommit?, Option.some.injEq] at hm
    subst hm
    exact hv h
  case fcmp m _ _ _ _ _ _ =>
    simp only [Shape.maskCommit?, Option.some.injEq] at hm
    subst hm
    rcases h with h | h
    · exact hv h
    · rcases hx with rfl | rfl <;> cases h
  all_goals cases hm

/-- At the callback boundary, a compare that commits with `set_vcc_mask` (VOPC, not CMPX) leaves
EXEC unchanged. -/
theorem vint_vcc_compare_exec {i : Decode.DecodedInst} {s t : WaveState c} {e : Effects}
    {al : List Allow} (hc : i.cls ∈ Families.Vint.classes)
    (hm : Families.DppSdwa.modifierPath i = false)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) :
    ∃ sp : Spec, Families.Vint.table i.cls = some (specForm sp) ∧
      (sp.shape.maskCommit? = some .vcc →
        t.readCell .execLo = s.readCell .execLo ∧ t.readCell .execHi = s.readCell .execHi) := by
  obtain ⟨sp, hf, hu⟩ := vint_executeInstruction_frame hc hm h
  exact ⟨sp, hf, fun hm =>
    ⟨hu _ (shapeCell_exec_vcc hm (.inl rfl)), hu _ (shapeCell_exec_vcc hm (.inr rfl))⟩⟩




/-! ## Compare masks: lanes outside EXEC

In Wave64 every compare commit replaces whole registers: `set_vcc_mask` writes the VCC pair,
`set_exec` the EXEC pair, `write_wave_mask_scalar` the SDST pair. The entry's mask is 0 on every
lane outside EXEC (`VintMask.cmpMirror_le_exec`), so after a compare those lanes read 0; they do
not keep their old value. -/

theorem execMaskP_readLoc (s : WaveState c) : (execMaskP c).run (readLoc s) = s.execMask := by
  rw [execMaskP_run, execRawP_run]
  rfl

theorem vccCell_ne_trapsts (c : WaveConfig) (b : Bool) : c.vccCell b ≠ .trapsts := by
  unfold WaveConfig.vccCell
  split
  · nofun
  · split <;> nofun

theorem vccRaw_applyWrites_of {s : WaveState c} {ws : List Write}
    (h : ∀ x ∈ writeSet ws, x = .cell .trapsts) : (applyWrites s ws).vccRaw = s.vccRaw := by
  have hb : ∀ b, Loc.cell (c.vccCell b) ∉ writeSet ws := fun b hm => by
    have := h _ hm
    simp only [Loc.cell.injEq] at this
    exact vccCell_ne_trapsts c b this
  simp only [WaveState.vccRaw, readCell_applyWrites (hb true), readCell_applyWrites (hb false)]

theorem vccRaw_applyWrites_nil {s : WaveState c} {ws : List Write} (h : writeSet ws = []) :
    (applyWrites s ws).vccRaw = s.vccRaw :=
  vccRaw_applyWrites_of (by simp [h])

theorem vccRaw_setExec (s : WaveState c) (v : BitVec 64) : (s.setExec v).vccRaw = s.vccRaw := by
  simp only [WaveState.vccRaw,
    WaveState.readCell_setExec _ (vccCell_ne_execLo c true) (vccCell_ne_execHi c true),
    WaveState.readCell_setExec _ (vccCell_ne_execLo c false) (vccCell_ne_execHi c false)]

theorem vccRaw_raiseAluCauses (s : WaveState c) (causes : BitVec 32) :
    (Step.raiseAluCauses s causes).vccRaw = s.vccRaw := by
  simp only [WaveState.vccRaw, readCell_raiseAluCauses]

theorem vccRaw_afterBody (s : WaveState c) (r : Result) :
    (Step.afterBody s r).vccRaw = s.vccRaw := by
  simp only [WaveState.vccRaw, Step.afterBody, readCell_applyEvents, readCell_raiseAluCauses]

/-- A compare that commits with `set_vcc_mask` (VOPC) in Wave64 replaces VCC with the entry's
mask: every lane outside EXEC (`E = EXEC & lane_mask` on the valuation `g`, `s.execMask` for
`g = readLoc s`) reads 0 afterwards. Otherwise (a failed read, an unsupported operand value) it
writes nothing. -/
theorem executeCompare_vcc_w64 (hw : c.waveSize = .w64) (name : String) (m : CmpMirror)
    (bA bB : Nat) (mods : BitVec 64) (a b : Opnd) (constant : Bool) (sd : Opnd)
    (g : Loc → BitVec 64) (s : WaveState c) (r : Result)
    (hr : (ExceptT.run (executeCompare c name m bA bB mods a b constant
      (runMaskCommit c sd .vcc))).run g = .ok r) :
    writeSet r.writes = [] ∨
      (applyWrites s r.writes).vccRaw &&& ~~~((execMaskP c).run g) = 0 := by
  obtain ⟨ws, hws, h | ⟨d, hd, h⟩⟩ :=
    executeCompare_mask c name m bA bB mods a b constant _ _ r hr
  · exact .inl (h ▸ hws)
  · right
    simp only [h, runMaskCommit, Rd.run_pure', applyWrites_append, applyWrites_setVccW,
      WaveState.vccRaw_setVcc_w64 _ hw]
    exact hd

/-- `V_CMPX` (VOPC) in Wave64: VCC and EXEC both become the entry's mask, which lies in the old
EXEC (lanes outside it read 0 in both). -/
theorem executeCompare_vccExec_w64 (hw : c.waveSize = .w64) (name : String) (m : CmpMirror)
    (bA bB : Nat) (mods : BitVec 64) (a b : Opnd) (constant : Bool) (sd : Opnd)
    (g : Loc → BitVec 64) (s : WaveState c) (r : Result)
    (hr : (ExceptT.run (executeCompare c name m bA bB mods a b constant
      (runMaskCommit c sd .vccExec))).run g = .ok r) :
    writeSet r.writes = [] ∨
      ((applyWrites s r.writes).vccRaw = (applyWrites s r.writes).execRaw ∧
        (applyWrites s r.writes).execRaw &&& ~~~((execMaskP c).run g) = 0) := by
  obtain ⟨ws, hws, h | ⟨d, hd, h⟩⟩ :=
    executeCompare_mask c name m bA bB mods a b constant _ _ r hr
  · exact .inl (h ▸ hws)
  · right
    simp only [h, runMaskCommit, Rd.run_pure', applyWrites_append, applyWrites_setVccW,
      applyWrites_setExecW, vccRaw_setExec, WaveState.vccRaw_setVcc_w64 _ hw,
      WaveState.execRaw_setExec_w64 _ hw]
    exact ⟨trivial, hd⟩

/-- The floating compares (`set_vcc_mask`, then TRAPSTS) in Wave64: as `executeCompare_vcc_w64`. -/
theorem executeFloatCompare_vcc_w64 (hw : c.waveSize = .w64) (name : String) (m : CmpMirror)
    (bits : Nat) (mods : BitVec 64) (a b : Opnd) (sd : Opnd) (g : Loc → BitVec 64)
    (s : WaveState c) (r : Result)
    (hr : (ExceptT.run (executeFloatCompare c name m bits mods a b
      (runMaskCommit c sd .vcc))).run g = .ok r) :
    writeSet r.writes = [] ∨
      (applyWrites s r.writes).vccRaw &&& ~~~((execMaskP c).run g) = 0 := by
  obtain ⟨ws, tw, hws, htw, h | ⟨d, hd, h⟩⟩ :=
    executeFloatCompare_mask c name m bits mods a b _ _ r hr
  · exact .inl (h ▸ hws)
  · right
    simp only [h, runMaskCommit, Rd.run_pure', applyWrites_append, applyWrites_setVccW,
      vccRaw_applyWrites_of htw, WaveState.vccRaw_setVcc_w64 _ hw]
    exact hd

/-- At the callback boundary, a VINT compare that commits with `set_vcc_mask` (VOPC, integer or
floating) in Wave64 either leaves VCC unchanged (the instruction wrote nothing: discarded, a
failed read, an unsupported operand value) or leaves VCC 0 on every lane outside EXEC. -/
theorem vint_vcc_compare_w64 (hw : c.waveSize = .w64) {i : Decode.DecodedInst}
    {s t : WaveState c} {e : Effects} {al : List Allow} (hc : i.cls ∈ Families.Vint.classes)
    (hm : Families.DppSdwa.modifierPath i = false)
    (h : Step.executeInstruction c i s Table.forms = .done t e al) :
    ∃ sp : Spec, Families.Vint.table i.cls = some (specForm sp) ∧
      (sp.shape.maskCommit? = some .vcc →
        t.vccRaw = s.vccRaw ∨ t.vccRaw &&& ~~~s.execMask = 0) := by
  rw [vint_exec_table hc hm] at h
  unfold Step.executeInstruction at h
  split at h
  · cases h
  rename_i f hf
  obtain ⟨sp, rfl⟩ := vint_table_spec hf
  refine ⟨sp, hf, fun hm => ?_⟩
  split at h
  · cases h
  rename_i t' r hrun
  simp only [Outcome.done.injEq] at h
  obtain ⟨rfl, -, -⟩ := h
  obtain ⟨hr, rfl⟩ := runBody_ok_iff.1 hrun
  rw [vccRaw_afterBody]
  unfold Step.lockedBody Step.lockedX at hr
  simp only [specForm, run_bindX, run_liftRd, runX_ite, run_pureX, preserveSccP_valu,
    Bool.false_eq_true, ↓reduceIte] at hr
  split at hr
  · simp only [Except.ok.injEq] at hr
    subst hr
    exact .inl (vccRaw_applyWrites_nil (by simp [Write.locs]))
  split at hr
  case h_2 => cases hr
  rename_i r' hr'
  simp only [Except.ok.injEq] at hr
  subst hr
  simp only [List.append_nil, applyWrites_cons]
  have hcl : (applyWrite s .clearError).vccRaw = s.vccRaw :=
    vccRaw_applyWrites_nil (ws := [.clearError]) (by simp [Write.locs])
  rw [← hcl, ← execMaskP_readLoc s]
  simp only [Cdna4.Form.callback, specBody] at hr'
  split at hr'
  · simp at hr'
  obtain ⟨name, entry, isValu, vskip, modPath, shape⟩ := sp
  cases shape
  case cmp m bA bB mods a b cm sd =>
    simp only [Shape.maskCommit?, Option.some.injEq] at hm
    subst hm
    rcases executeCompare_vcc_w64 hw _ _ _ _ _ _ _ _ _ _ (applyWrite s .clearError) r' hr'
      with h0 | h0
    · exact .inl (vccRaw_applyWrites_nil h0)
    · exact .inr h0
  case fcmp m bits mods a b cm sd =>
    simp only [Shape.maskCommit?, Option.some.injEq] at hm
    subst hm
    rcases executeFloatCompare_vcc_w64 hw _ _ _ _ _ _ _ _ (applyWrite s .clearError) r' hr'
      with h0 | h0
    · exact .inl (vccRaw_applyWrites_nil h0)
    · exact .inr h0
  all_goals simp [Shape.maskCommit?] at hm




/-- The V1 frame instantiated for every class of the family: its form is a descriptor's
`specForm`, whose callback writes only the cells of the descriptor's shape. -/
theorem classes_frame : ∀ k ∈ Families.Vint.classes, ∃ sp : Spec,
    Families.Vint.table k = some (specForm sp) ∧
    ∀ (c : WaveConfig) (i : Decode.DecodedInst) (g : Loc → BitVec 64) (r : Result),
      (ExceptT.run ((specForm sp).callback c i)).run g = .ok r →
        ∀ x ∈ writeSet r.writes, ShapeCell c g sp.shape x := by
  intro k hk
  have := List.all_eq_true.1 vint_classes_tables k hk
  simp only [Bool.and_eq_true] at this
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 this.2
  obtain ⟨sp, rfl⟩ := vint_table_spec hf
  exact ⟨sp, hf, fun c i g r hr => specBody_frame sp c i _ _ g r hr⟩

end RjIsa.Exec.Vint
