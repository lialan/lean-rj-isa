-- SPDX-License-Identifier: MIT
import RjIsa.Verify.ExecVint

/-!
# The DPP write-mask frame of the VINT modifier paths (U-DPPSDWA)

On a DPP encoding a VINT modifier body (`Hand.Cdna4.DppSdwa.dppBody`) plans the DPP controls on
EXEC, stages the permuted source (reads only: `stageDppP_locs`) and runs its tail under the
write-mask scope bound to `EXEC & row_bank_mask & source_write_mask` (`dppMask`). For a tail that
runs the class's shape, every written cell is in the shape's frame on the scoped valuation
(`dppBody_frame`), and every written VGPR cell is a lane of `EXEC & dppMask` that the VGPR write
mask enables (`dppBody_lanes`): lanes outside EXEC ∧ the DPP write mask are unchanged.
-/

namespace RjIsa.Exec.DppSdwa

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Vint RjIsa.Exec.Hand.Cdna4.Vint
  RjIsa.Exec.Hand.Cdna4.DppSdwa RjIsa.Glue.DppSdwa

variable {c : WaveConfig}

theorem stageLanes_locs (f : Nat → Rd (BitVec 64 × List Write)) (g : Loc → BitVec 64)
    (hf : ∀ l, writeSet ((f l).run g).2 = []) :
    ∀ ls, writeSet ((stageLanes f ls).run g).2 = []
  | [] => rfl
  | l :: ls => by
    have ih := stageLanes_locs f g hf ls
    simp only [stageLanes, Rd.run_bind, Rd.run_pure', writeSet_append, hf, ih, List.nil_append]

theorem viewLaneP_locs (c : WaveConfig) (o : Opnd) (base : Option Nat) (bm : BitVec 4)
    (lane : Nat) (g : Loc → BitVec 64) : writeSet ((viewLaneP c o base bm lane).run g).2 = [] := by
  simp only [viewLaneP, Rd.run_bind, Rd.run_pure', readLane32P_locs]

/-- Staging a DPP source reads only. -/
theorem stageDppP_locs (c : WaveConfig) (o : Opnd) (p : DppPlan) (dest : BitVec 64)
    (g : Loc → BitVec 64) : writeSet ((stageDppP c o p dest).run g).2 = [] := by
  unfold stageDppP
  split
  · simp only [Rd.run_bind, Rd.run_pure']
    refine stageLanes_locs _ g (fun l => ?_) _
    split
    · exact readLane64P_locs c o _ g
    · split
      · exact readLane64P_locs c o _ g
      · rfl
  · split
    · simp only [Rd.run_bind, Rd.run_pure']
      refine stageLanes_locs _ g (fun l => ?_) _
      split
      · simp only [Rd.run_map, readLane32P_locs]
      · rfl
    · simp only [Rd.run_bind, Rd.run_pure']
      refine stageLanes_locs _ g (fun l => ?_) _
      split
      · exact viewLaneP_locs c o _ _ _ g
      · split
        · exact viewLaneP_locs c o _ _ _ g
        · rfl

theorem run_gap {α : Type} (s : String) (g : Loc → BitVec 64) :
    (ExceptT.run (gap s : BodyM α)).run g = .error { reason := s } := rfl

/-- A body after reads-only staging writes (`withPre`) writes only the body's cells. -/
theorem withPre_frame (pre : List Write) (b : Body) (g : Loc → BitVec 64) (r : Result)
    (P : Loc → Prop) (hp : writeSet pre = [])
    (hb : ∀ r', (ExceptT.run b).run g = .ok r' → ∀ x ∈ writeSet r'.writes, P x)
    (h : (ExceptT.run (withPre pre b)).run g = .ok r) : ∀ x ∈ writeSet r.writes, P x := by
  intro x hx
  rcases withPre_writes pre b g r h with h' | ⟨r', hr', h'⟩
  · rw [h', hp] at hx
    simp at hx
  · rw [h', writeSet_append, hp, List.nil_append] at hx
    exact hb r' hr' x hx

/-- The DPP write mask of a decoded instruction on the valuation `g`: `EXEC & row_bank_mask &
source_write_mask` of its DPP plan (`dpp_write_mask_scope_`). -/
def dppMask (c : WaveConfig) (i : Decode.DecodedInst) (g : Loc → BitVec 64) : BitVec 64 :=
  match i.dpp with
  | some d =>
    let exec := (execMaskP c).run g
    let plan := makeDppPlan c.lanes d.ctrl d.rowMask d.bankMask d.boundCtrl d.fi exec true
    exec &&& plan.rowBank &&& plan.sw
  | none => 0

/-- A VINT DPP body whose tail runs the class's shape writes only the shape's cells on the
valuation the write-mask scope shows (`narrowG`, bound to `dppMask`). -/
theorem dppBody_frame (m : ModSpec) (sp : Spec) (i : Decode.DecodedInst) (srcs dsts : List Opnd)
    (g : Loc → BitVec 64) (r : Result) (h1 : m.tail ≠ .move32) (h2 : m.tail ≠ .carry)
    (hr : (ExceptT.run (dppBody m (some sp) c i srcs dsts)).run g = .ok r) :
    ∀ x ∈ writeSet r.writes, ShapeCell c (narrowG .vgprWriteMask (dppMask c i g) g) sp.shape x := by
  unfold dppBody at hr
  unfold dppMask
  generalize i.dpp = dp at hr ⊢
  cases dp with
  | none =>
    simp only at hr
    rw [run_gap] at hr
    cases hr
  | some d =>
    simp only [run_bindX, run_liftRd] at hr
    simp only
    generalize (execMaskP c).run g = exec at hr ⊢
    generalize makeDppPlan c.lanes d.ctrl d.rowMask d.bankMask d.boundCtrl d.fi exec true = plan
      at hr ⊢
    have hp := stageDppP_locs c (Cdna4.opnd srcs m.dppSrc) plan exec g
    generalize (stageDppP c (Cdna4.opnd srcs m.dppSrc) plan exec).run g = st at hr hp
    have ht : ∀ s e o v, dppTail m (some sp) c i s dsts e o v =
        runShape sp.shape sp.entry c i s dsts := by
      intro s e o v
      unfold dppTail
      split <;> simp_all
    simp only [ht] at hr
    refine withPre_frame st.2 _ g r _ hp (fun r' hr' x hx => ?_) hr
    rw [withWm_run] at hr'
    exact runShape_frame sp.shape sp.entry c i _ _ _ r' hr' x hx

/-- Lanes outside EXEC ∧ the DPP write mask are unchanged: every VGPR cell a VINT DPP body (a
tail running the class's shape, not `V_WRITELANE`) writes is a lane of `EXEC & dppMask` that the
VGPR write mask enables. -/
theorem dppBody_lanes (m : ModSpec) (sp : Spec) (i : Decode.DecodedInst) (srcs dsts : List Opnd)
    (g : Loc → BitVec 64) (r : Result) (h1 : m.tail ≠ .move32) (h2 : m.tail ≠ .carry)
    (hw : sp.shape.isWriteLane = false)
    (hr : (ExceptT.run (dppBody m (some sp) c i srcs dsts)).run g = .ok r) {reg l : Nat}
    (hx : .cell (.vgpr reg l) ∈ writeSet r.writes) :
    LaneCell c g ((execMaskP c).run g &&& dppMask c i g) (.cell (.vgpr reg l)) := by
  have h := shapeCell_vgpr hw (dppBody_frame m sp i srcs dsts g r h1 h2 hr _ hx)
  rw [execMaskP_narrowG] at h
  exact LaneCell.narrow h

end RjIsa.Exec.DppSdwa
