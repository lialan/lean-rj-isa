-- SPDX-License-Identifier: MIT
import RjIsa.Verify.Cdna5Wmma
import RjIsa.Verify.ExecVint
import RjIsa.Verify.ExecDppSdwaFrame
import RjIsa.Verify.OperandCdna5
import RjIsa.Glue.Cdna5.VintLane

/-!
# V1 base for the cdna5 families (p8-v1)

The cdna5 counterparts of the cdna4 V1 building blocks (`RjIsa.Verify.ExecPilot`,
`RjIsa.Verify.ExecVint`, `RjIsa.Verify.ExecDppSdwaFrame`), over the cdna5 operand layer
(`RjIsa.Operand.Cdna5`) and the sources with their DPP read delegates (`RjIsa.Exec.Cdna5.Src`):

* Reads write nothing: the operand reads (`readLanesAux_locs5`, `vectorInput32P_locs5`,
  `readWaveMaskScalarP_locs5`), the source reads (`srcLane32P_locs`, ..., `srcInput64P_locs`) and
  the DPP16/DPP8 staging (`stageDppP_locs5`, `applySignsP_locs`, `stageOpndP_locs`) report errors
  only.
* Lane writes (P155): `writeLanes32P_frame5`, `writeLane64P_lane5`, `writeLanes64P_frame5` and
  `writeLanesBytesP_frame5` write only VGPR words of their lanes that the VGPR write mask enables
  (`LaneCell`); `writeScalar32P_scalar5`, `writeScalar64P_scalar5` and
  `writeWaveMaskScalarP_scalar5` write only scalar words (`AllScalar`).
* Publication: `write_vector32_result` / `write_vector64_result` write only lane cells of their
  lanes (`vector32ResultP_frame5`, `vector64ResultP_frame5`).
* The DPP modifier template (`Dpp.modifierBody`, `Dpp.body`): a tail frame that survives the
  write-mask scope (`NarrowMono`) holds for the template (`modifierBody_frame`, `dppBody_frame`).
* The callback boundary of `Table.forms5` for any VALU body form with a frame: every cell outside
  it keeps its value (`boundary_unchanged`).
-/

namespace RjIsa.Verify.Cdna5V1

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Cdna5
open RjIsa.Verify.Cdna5Wmma (readScalar32P_locs5 readScalar64P_locs5 readLane32P_locs5
  readLane64P_locs5 boundary_body lockedBody_valu_frame readCell_clearHazard)
open RjIsa.Exec.DppSdwa (narrowG withWm_run execMaskP_narrowG LaneCell.narrow withPre_frame)

variable {c : WaveConfig}

/-! ## cdna5 operand reads write nothing -/

theorem readLanesAux_locs5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (lanes : BitVec 64)
    (g : Loc → BitVec 64) :
    ∀ ls, writeSet ((Operand.Cdna5.readLanesAux c o lanes ls).run g).2 = []
  | [] => rfl
  | l :: ls => by
    simp only [Operand.Cdna5.readLanesAux, Rd.run_bind, Rd.run_pure', run_ite, snd_ite,
      writeSet_ite, writeSet_append, List.nil_append, readLanesAux_locs5 c o lanes g ls,
      List.append_nil, readLane32P_locs5, ite_self]

theorem vectorInput32P_locs5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (exec : BitVec 64)
    (g : Loc → BitVec 64) : writeSet ((Operand.Cdna5.vectorInput32P c o exec).run g).2 = [] := by
  unfold Operand.Cdna5.vectorInput32P
  split
  · rfl
  · exact readLanesAux_locs5 c o exec g _

theorem readWaveMaskScalarP_locs5 (c : WaveConfig) (o : Operand.Cdna5.Opnd)
    (g : Loc → BitVec 64) : writeSet ((Operand.Cdna5.readWaveMaskScalarP c o).run g).2 = [] := by
  unfold Operand.Cdna5.readWaveMaskScalarP
  split
  · simp only [Rd.run_map]
    exact readScalar32P_locs5 c o g
  · exact readScalar64P_locs5 c o g

/-! ## Source reads write nothing -/

theorem srcLane32P_locs (c : WaveConfig) (s : Src) (lane : Nat) (g : Loc → BitVec 64) :
    writeSet ((Hand.Cdna5.srcLane32P c s lane).run g).2 = [] := by
  unfold Hand.Cdna5.srcLane32P
  split
  · rfl
  · exact readLane32P_locs5 c _ lane g

theorem srcLane64P_locs (c : WaveConfig) (s : Src) (lane : Nat) (g : Loc → BitVec 64) :
    writeSet ((Hand.Cdna5.srcLane64P c s lane).run g).2 = [] := by
  unfold Hand.Cdna5.srcLane64P
  split
  · rfl
  · exact readLane64P_locs5 c _ lane g

theorem srcScalar32P_locs (c : WaveConfig) (s : Src) (g : Loc → BitVec 64) :
    writeSet ((Hand.Cdna5.srcScalar32P c s).run g).2 = [] := by
  unfold Hand.Cdna5.srcScalar32P
  split
  · rfl
  · exact readScalar32P_locs5 c _ g

theorem srcScalar64P_locs (c : WaveConfig) (s : Src) (g : Loc → BitVec 64) :
    writeSet ((Hand.Cdna5.srcScalar64P c s).run g).2 = [] := by
  unfold Hand.Cdna5.srcScalar64P
  split
  · rfl
  · exact readScalar64P_locs5 c _ g

theorem srcInput32P_locs (c : WaveConfig) (s : Src) (exec : BitVec 64) (g : Loc → BitVec 64) :
    writeSet ((Hand.Cdna5.srcInput32P c s exec).run g).2 = [] := by
  unfold Hand.Cdna5.srcInput32P
  split
  · rfl
  · exact vectorInput32P_locs5 c _ exec g

theorem srcInput32BytesP_locs (c : WaveConfig) (s : Src) (exec : BitVec 64) (bm : BitVec 4)
    (g : Loc → BitVec 64) : writeSet ((Hand.Cdna5.srcInput32BytesP c s exec bm).run g).2 = [] := by
  unfold Hand.Cdna5.srcInput32BytesP
  simp only [Rd.run_bind, Rd.run_pure']
  split
  · exact srcInput32P_locs c s exec g
  · exact srcInput32P_locs c s exec g

theorem srcLanes64P_locs (c : WaveConfig) (s : Src) (lanes : BitVec 64) (g : Loc → BitVec 64) :
    ∀ ls, writeSet ((Hand.Cdna5.srcLanes64P c s lanes ls).run g).2 = []
  | [] => rfl
  | l :: ls => by
    simp only [Hand.Cdna5.srcLanes64P, Rd.run_bind, Rd.run_pure', run_ite, snd_ite, writeSet_ite,
      writeSet_append, srcLanes64P_locs c s lanes g ls, List.append_nil, srcLane64P_locs,
      Exec.writeSet_nil, ite_self]

theorem srcInput64P_locs (c : WaveConfig) (s : Src) (exec : BitVec 64) (g : Loc → BitVec 64) :
    writeSet ((Hand.Cdna5.srcInput64P c s exec).run g).2 = [] := by
  unfold Hand.Cdna5.srcInput64P
  split
  · rfl
  · exact srcLanes64P_locs c s exec g _

/-! ## DPP16/DPP8 staging writes nothing -/

theorem stageLanes_locs5 (f : Nat → Rd (BitVec 64 × List Write)) (g : Loc → BitVec 64)
    (hf : ∀ l, writeSet ((f l).run g).2 = []) :
    ∀ ls, writeSet ((Hand.Cdna5.Dpp.stageLanes f ls).run g).2 = []
  | [] => rfl
  | l :: ls => by
    have ih := stageLanes_locs5 f g hf ls
    simp only [Hand.Cdna5.Dpp.stageLanes, Rd.run_bind, Rd.run_pure', writeSet_append, hf, ih,
      List.nil_append]

theorem viewLaneP_locs5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (base : Option Nat)
    (bm : BitVec 4) (lane : Nat) (g : Loc → BitVec 64) :
    writeSet ((Hand.Cdna5.Dpp.viewLaneP c o base bm lane).run g).2 = [] := by
  simp only [Hand.Cdna5.Dpp.viewLaneP, Rd.run_bind, Rd.run_pure', readLane32P_locs5]

theorem stageDppP_locs5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (p : DppSdwa.DppPlan)
    (dest : BitVec 64) (bm : Option (BitVec 4)) (g : Loc → BitVec 64) :
    writeSet ((Hand.Cdna5.Dpp.stageDppP c o p dest bm).run g).2 = [] := by
  unfold Hand.Cdna5.Dpp.stageDppP
  split
  · simp only [Rd.run_bind, Rd.run_pure']
    refine stageLanes_locs5 _ g (fun l => ?_) _
    split
    · exact readLane64P_locs5 c o _ g
    · split
      · exact readLane64P_locs5 c o _ g
      · rfl
  · split
    · simp only [Rd.run_bind, Rd.run_pure']
      refine stageLanes_locs5 _ g (fun l => ?_) _
      split
      · simp only [Rd.run_map, readLane32P_locs5]
      · rfl
    · simp only [Rd.run_bind, Rd.run_pure']
      refine stageLanes_locs5 _ g (fun l => ?_) _
      split
      · exact viewLaneP_locs5 c o _ _ _ g
      · split
        · exact viewLaneP_locs5 c o _ _ _ g
        · rfl

theorem sourceModsP_locs (c : WaveConfig) (o : Operand.Cdna5.Opnd)
    (staged : Option (Array (BitVec 64))) (sign : BitVec 64) (absM negM k : Nat)
    (g : Loc → BitVec 64) :
    writeSet ((Hand.Cdna5.Dpp.sourceModsP c o staged sign absM negM k).run g).2 = [] := by
  unfold Hand.Cdna5.Dpp.sourceModsP
  by_cases hab : (!absM.testBit k && !negM.testBit k) = true
  · simp only [hab, ↓reduceIte, Rd.run_pure']
    rfl
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    cases staged with
    | some d =>
      simp only [Rd.run_bind, Rd.run_pure']
      rfl
    | none =>
      simp only [Rd.run_bind]
      split
      · simp only [Rd.run_bind, Rd.run_pure']
        exact stageLanes_locs5 _ g (fun l => readLane64P_locs5 c o l g) _
      · split
        · simp only [Rd.run_bind, Rd.run_pure']
          refine stageLanes_locs5 _ g (fun l => ?_) _
          split
          · simp only [Rd.run_map, readLane32P_locs5]
          · rfl
        · simp only [Rd.run_bind, Rd.run_pure']
          exact stageLanes_locs5 _ g (fun l => viewLaneP_locs5 c o _ _ l g) _

theorem applySignsP_locs (c : WaveConfig) (absM negM : Nat) (g : Loc → BitVec 64) :
    ∀ (gs : List Dpp.Sign) (ss : List Src),
      writeSet ((Hand.Cdna5.Dpp.applySignsP c absM negM gs ss).run g).2 = []
  | [], _ => rfl
  | _ :: gs, ss => by
    simp only [Hand.Cdna5.Dpp.applySignsP, Rd.run_bind, Rd.run_pure', writeSet_append,
      sourceModsP_locs, applySignsP_locs c absM negM g gs, List.append_nil]

theorem stageOpndP_locs (c : WaveConfig) (d : Decode.Cdna5.DecodedInst) (o : Operand.Cdna5.Opnd)
    (g : Loc → BitVec 64) : writeSet ((Hand.Cdna5.Dpp.stageOpndP c d o).run g).2 = [] := by
  unfold Hand.Cdna5.Dpp.stageOpndP
  split
  · split
    · rfl
    · simp only [Rd.run_bind, Rd.run_map]
      exact stageDppP_locs5 c o _ _ _ g
  · rfl

/-! ## Lane writes (P155) -/

theorem writeLanes32P_frame5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((Operand.Cdna5.writeLanes32P c o lanes vals).run g), LaneCell c g lanes x := by
  intro x hx
  simp only [writeSet, List.mem_flatMap] at hx
  obtain ⟨w, hw, hxw⟩ := hx
  obtain ⟨l, -, h1, r, hr, h2⟩ := Operand.Cdna5.writeLanesAux_lane g o lanes vals _ w hw x hxw
  exact ⟨r, l, hr, h1, h2⟩

theorem writeLane64ExecP_lane5 (g : Loc → BitVec 64) (o : Operand.Cdna5.Opnd) (lane : Nat)
    (v : BitVec 64) : ∀ w ∈ (Operand.Cdna5.writeLane64ExecP c o lane v).run g, LaneW c g lane w := by
  intro w hw
  simp only [Operand.Cdna5.writeLane64ExecP] at hw
  split at hw
  · simp at hw
  · simp only [Rd.run_bind] at hw
    split at hw
    · simp only [Rd.run_bind] at hw
      exact Vint.writeVgpr64P_lane g _ lane v w hw
    · simp only [Rd.run_pure', List.mem_singleton] at hw
      subst hw
      exact LaneW.error g lane _

theorem writeLane64P_lane5 (g : Loc → BitVec 64) (o : Operand.Cdna5.Opnd) (lane : Nat)
    (v : BitVec 64) : ∀ w ∈ (Operand.Cdna5.writeLane64P c o lane v).run g, LaneW c g lane w := by
  intro w hw
  simp only [Operand.Cdna5.writeLane64P, Rd.run_bind] at hw
  split at hw
  · split at hw
    · simp at hw
    · simp only [Rd.run_bind, vgprWriteMaskP_run] at hw
      split at hw
      · simp at hw
      · exact writeLane64ExecP_lane5 g o lane v w hw
  · exact writeLane64ExecP_lane5 g o lane v w hw

theorem writeLanes64Aux_lane5 (g : Loc → BitVec 64) (o : Operand.Cdna5.Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 64) : ∀ (ls : List Nat),
      ∀ w ∈ (Glue.Cdna5.writeLanes64Aux c o lanes vals ls).run g, ∀ x ∈ w.locs,
        ∃ l ∈ ls, lanes.getLsbD l = true ∧
          ∃ r, x = .cell (.vgpr r l) ∧ (g .vgprWriteMask &&& c.laneMask).getLsbD l = true
  | [] => by intro w hw; simp [Glue.Cdna5.writeLanes64Aux] at hw
  | l :: ls => by
    intro w hw x hx
    simp only [Glue.Cdna5.writeLanes64Aux] at hw
    split at hw
    · rename_i hl
      simp only [Rd.run_bind, Rd.run_pure', List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨r, hr, hm⟩ := writeLane64P_lane5 g o l (vals l) w hw x hx
        exact ⟨l, List.mem_cons.2 (Or.inl rfl), hl, r, hr, hm⟩
      · obtain ⟨l', hl', h1, h2⟩ := writeLanes64Aux_lane5 g o lanes vals ls w hw x hx
        exact ⟨l', List.mem_cons.2 (Or.inr hl'), h1, h2⟩
    · simp only [Rd.run_bind, Rd.run_pure', List.nil_append] at hw
      obtain ⟨l', hl', h1, h2⟩ := writeLanes64Aux_lane5 g o lanes vals ls w hw x hx
      exact ⟨l', List.mem_cons.2 (Or.inr hl'), h1, h2⟩

theorem writeLanes64P_frame5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 64) (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((Glue.Cdna5.writeLanes64P c o lanes vals).run g), LaneCell c g lanes x := by
  intro x hx
  simp only [writeSet, List.mem_flatMap] at hx
  obtain ⟨w, hw, hxw⟩ := hx
  obtain ⟨l, -, h1, r, hr, h2⟩ := writeLanes64Aux_lane5 g o lanes vals _ w hw x hxw
  exact ⟨r, l, hr, h1, h2⟩

theorem writeLanesMaskedAux_lane5 (g : Loc → BitVec 64) (o : Operand.Cdna5.Opnd)
    (lanes : BitVec 64) (vals : Nat → BitVec 32) (bm : BitVec 4) : ∀ (ls : List Nat),
      ∀ w ∈ (Glue.Cdna5.writeLanesMaskedAux c o lanes vals bm ls).run g, ∀ x ∈ w.locs,
        ∃ l ∈ ls, lanes.getLsbD l = true ∧
          ∃ r, x = .cell (.vgpr r l) ∧ (g .vgprWriteMask &&& c.laneMask).getLsbD l = true
  | [] => by intro w hw; simp [Glue.Cdna5.writeLanesMaskedAux] at hw
  | l :: ls => by
    intro w hw x hx
    simp only [Glue.Cdna5.writeLanesMaskedAux] at hw
    split at hw
    · rename_i hl
      simp only [Rd.run_bind, Rd.run_pure', List.mem_append] at hw
      rcases hw with hw | hw
      · obtain ⟨r, hr, hm⟩ := Operand.Cdna5.writeLaneMaskedP_lane g o l (vals l) bm w hw x hx
        exact ⟨l, List.mem_cons.2 (Or.inl rfl), hl, r, hr, hm⟩
      · obtain ⟨l', hl', h1, h2⟩ := writeLanesMaskedAux_lane5 g o lanes vals bm ls w hw x hx
        exact ⟨l', List.mem_cons.2 (Or.inr hl'), h1, h2⟩
    · simp only [Rd.run_bind, Rd.run_pure', List.nil_append] at hw
      obtain ⟨l', hl', h1, h2⟩ := writeLanesMaskedAux_lane5 g o lanes vals bm ls w hw x hx
      exact ⟨l', List.mem_cons.2 (Or.inr hl'), h1, h2⟩

theorem writeLanesBytesP_frame5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (lanes : BitVec 64)
    (vals : Nat → BitVec 32) (bm : BitVec 4) (g : Loc → BitVec 64) :
    ∀ x ∈ writeSet ((Glue.Cdna5.writeLanesBytesP c o lanes vals bm).run g),
      LaneCell c g lanes x := by
  unfold Glue.Cdna5.writeLanesBytesP
  split
  · exact writeLanes32P_frame5 c o lanes vals g
  · intro x hx
    simp only [writeSet, List.mem_flatMap] at hx
    obtain ⟨w, hw, hxw⟩ := hx
    obtain ⟨l, -, h1, r, hr, h2⟩ := writeLanesMaskedAux_lane5 g o lanes vals _ _ w hw x hxw
    exact ⟨r, l, hr, h1, h2⟩

/-- A lane cell of `lanes` is one of any superset of the lanes (within the lane mask). -/
theorem laneCell_mono {g : Loc → BitVec 64} {lanes E : BitVec 64} {x : Loc}
    (h : ∀ l, lanes.getLsbD l = true → c.laneMask.getLsbD l = true → E.getLsbD l = true)
    (hx : LaneCell c g lanes x) : LaneCell c g E x :=
  Vint.LaneCell.mono h hx

theorem laneCell_and_left {g : Loc → BitVec 64} {E F : BitVec 64} {x : Loc}
    (hx : LaneCell c g (E &&& F) x) : LaneCell c g E x :=
  Vint.LaneCell.and_left hx

/-! ## Scalar writes -/

theorem writeScalarExecP_scalar5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (v : BitVec 32)
    (g : Loc → BitVec 64) : AllScalar ((Operand.Cdna5.writeScalarExecP c o v).run g) := by
  unfold Operand.Cdna5.writeScalarExecP
  split
  · exact .nil
  · exact resolveDstWriteP_scalar c _ _ _ g

theorem writeScalar32P_scalar5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (v : BitVec 32)
    (g : Loc → BitVec 64) : AllScalar ((Operand.Cdna5.writeScalar32P c o v).run g) := by
  unfold Operand.Cdna5.writeScalar32P
  split
  · simp only [Rd.run_bind]
    split
    · split
      · exact .nil
      · exact writeScalarExecP_scalar5 c o v g
    · exact writeScalarExecP_scalar5 c o v g
  · exact writeScalarExecP_scalar5 c o v g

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

theorem writeWaveMaskScalarP_scalar5 (c : WaveConfig) (o : Operand.Cdna5.Opnd) (v : BitVec 64)
    (g : Loc → BitVec 64) : AllScalar ((Operand.Cdna5.writeWaveMaskScalarP c o v).run g) := by
  unfold Operand.Cdna5.writeWaveMaskScalarP
  split
  · exact writeScalar32P_scalar5 c _ _ g
  · exact writeScalar64P_scalar5 c _ _ g

/-! ## Publication -/

/-- Unfold the binds, reads and branches of a body-run hypothesis `h` into one goal per path. -/
macro "v1_paths" h:ident : tactic =>
  `(tactic| repeat' (first
    | (simp only [run_bindX, run_liftRd, runX_ite, run_pureX, run_ite] at $h:ident)
    | (split at $h:ident)))

theorem vector32ResultP_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst : Operand.Cdna5.Opnd) (lanes : BitVec 64) (rs : List Write)
    (ops : List (String × RjArith.Operand)) (ad : Bool) (bm : BitVec 4)
    (fixed : Option (BitVec 64)) (pres : Bool) (g : Loc → BitVec 64)
    {a : List Write × Option RjArith.MirrorOut} (hrs : writeSet rs = [])
    (h : (ExceptT.run (Glue.Cdna5.vector32ResultP c name m flags mods dst lanes rs ops ad bm fixed
      pres)).run g = .ok a) :
    ∀ x ∈ writeSet a.1, LaneCell c g lanes x := by
  unfold Glue.Cdna5.vector32ResultP at h
  intro x hx
  v1_paths h
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq] at h; subst h; simp [hrs, Write.locs] at hx; done)
    | (simp only [Except.ok.injEq] at h; subst h
       simp only [writeSet_append, hrs, List.nil_append] at hx
       first
       | exact writeLanes32P_frame5 c dst lanes _ g x hx
       | exact writeLanesBytesP_frame5 c dst lanes _ bm g x hx)

theorem vector64ResultP_frame5 (c : WaveConfig) (name : String) (m : RjArith.Mirror)
    (flags mods : BitVec 64) (dst : Operand.Cdna5.Opnd) (lanes : BitVec 64) (rs : List Write)
    (ops : List (String × RjArith.Operand)) (ad : Bool) (fixed : Option (BitVec 64))
    (g : Loc → BitVec 64) {a : List Write × Option RjArith.MirrorOut} (hrs : writeSet rs = [])
    (h : (ExceptT.run (Glue.Cdna5.vector64ResultP c name m flags mods dst lanes rs ops ad
      fixed)).run g = .ok a) :
    ∀ x ∈ writeSet a.1, LaneCell c g lanes x := by
  unfold Glue.Cdna5.vector64ResultP at h
  intro x hx
  v1_paths h
  all_goals first
    | (cases h; done)
    | (simp only [Except.ok.injEq] at h; subst h; simp [hrs, Write.locs] at hx; done)
    | (simp only [Except.ok.injEq] at h; subst h
       simp only [writeSet_append, hrs, List.nil_append] at hx
       exact writeLanes64P_frame5 c dst lanes _ g x hx)

/-! ## The DPP16/DPP8 modifier template -/

/-- A frame (a predicate on the valuation and the location) that the write-mask scope cannot
widen: whatever holds on the valuation a `ScopedVgprWriteMask` shows (`narrowG`) holds on the
valuation itself. -/
def NarrowMono (P : (Loc → BitVec 64) → Loc → Prop) : Prop :=
  ∀ g m x, P (narrowG .vgprWriteMask m g) x → P g x

/-- Lane cells of EXEC (`LaneCell c g (EXEC & lane_mask)`) are such a frame: the scope narrows the
VGPR write mask and keeps EXEC. -/
theorem narrowMono_exec (Q : Loc → Prop) :
    NarrowMono fun g x => LaneCell c g ((execMaskP c).run g) x ∨ Q x := by
  intro g m x h
  rcases h with h | h
  · rw [execMaskP_narrowG] at h
    exact .inl (laneCell_and_left (LaneCell.narrow h))
  · exact .inr h

/-- The DPP modifier template writes only what its tail may write on any valuation, when the
frame survives the write-mask scope: the staging and the source modifiers read only (their
error reports write nothing), and the tail runs on the valuation or on its scoped narrowing. -/
theorem modifierBody_frame (name : String) (m : Dpp.Spec) (c : WaveConfig)
    (d : Decode.Cdna5.DecodedInst) (srcs : List Operand.Cdna5.Opnd)
    (tail : Dpp.Ctx → List Src → Body) (P : (Loc → BitVec 64) → Loc → Prop) (hP : NarrowMono P)
    (ht : ∀ g' x ss r, (ExceptT.run (tail x ss)).run g' = .ok r → ∀ y ∈ writeSet r.writes, P g' y)
    (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (Hand.Cdna5.Dpp.modifierBody name m c d srcs tail)).run g = .ok r) :
    ∀ y ∈ writeSet r.writes, P g y := by
  unfold Hand.Cdna5.Dpp.modifierBody at h
  split at h
  · simp only [run_bindX, run_liftRd] at h
    refine withPre_frame _ _ g r _ ?_ (fun r' hr' y hy => ?_) h
    · rw [writeSet_append, applySignsP_locs, List.append_nil]
      split
      · rfl
      · split
        · rfl
        · rw [Rd.run_map]
          exact stageDppP_locs5 c _ _ _ _ g
    · split at hr'
      · rw [withWm_run] at hr'
        exact hP g _ y (ht _ _ _ r' hr' y hy)
      · exact ht g _ _ r' hr' y hy
  · rw [DppSdwa.run_gap] at h
    cases h

/-- `Dpp.body` (the modifier dispatch of `execute_impl`) writes only what its tail may write. -/
theorem dppBody_frame (name : String) (m : Dpp.Spec) (c : WaveConfig)
    (d : Decode.Cdna5.DecodedInst) (srcs : List Operand.Cdna5.Opnd)
    (tail : Dpp.Ctx → List Src → Body) (P : (Loc → BitVec 64) → Loc → Prop) (hP : NarrowMono P)
    (ht : ∀ g' x ss r, (ExceptT.run (tail x ss)).run g' = .ok r → ∀ y ∈ writeSet r.writes, P g' y)
    (g : Loc → BitVec 64) (r : Result)
    (h : (ExceptT.run (Hand.Cdna5.Dpp.body name m c d srcs tail)).run g = .ok r) :
    ∀ y ∈ writeSet r.writes, P g y := by
  unfold Hand.Cdna5.Dpp.body at h
  split at h
  · exact modifierBody_frame name m c d srcs tail P hP ht g r h
  · exact ht g _ _ r h

/-! ## The callback boundary -/

/-- At the callback boundary of `Table.forms5`, a VALU body form whose body (on the pre-state's
locations) writes only locations satisfying `P` changes no other cell. -/
theorem boundary_unchanged {i : Inst} {s t : WaveState c} {e : Effects} {al : List Allow}
    {f : Form} {b : WaveConfig → Inst → Body} (hf : Table.forms5 i.cls = some f)
    (hb : f.kernel = .body b) (hs : f.isSalu = false) (hm : f.setVgprMsb = false)
    (P : Loc → Prop)
    (hfr : ∀ r, (ExceptT.run (b c i)).run (readLoc s) = .ok r → ∀ x ∈ writeSet r.writes, P x)
    (h : Step.Cdna5.executeInstruction c i s Table.forms5 = .done t e al) {x : Cell}
    (hx : ¬ P (.cell x)) : t.readCell x = s.readCell x := by
  obtain ⟨r, hr, rfl⟩ := boundary_body hf hb hm h
  rw [Step.afterBody, readCell_applyEvents, readCell_raiseAluCauses]
  refine (readCell_applyWrites ?_).trans (by rw [readCell_clearHazard, readCell_clearExecError])
  intro hmem
  exact hx (lockedBody_valu_frame f i _ _ P r hs hfr hr _ hmem)

end RjIsa.Verify.Cdna5V1
