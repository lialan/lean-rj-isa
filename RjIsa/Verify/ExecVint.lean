-- SPDX-License-Identifier: MIT
import RjIsa.Verify.ExecPilot
import RjIsa.Verify.VintMask
import RjIsa.Exec.Families.Vint

namespace RjIsa.Exec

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

end RjIsa.Exec
