-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.V5.Run

/-!
# V5: llvm/llvm-project#248230, `llvm.amdgcn.update.dpp` with a zero row mask

PR #248230 ("[AMDGPU] Fold `llvm.amdgcn.update.dpp` with a zero row or bank mask", merged as
b3e940ab1551bbc7fb8776baaa65ec557213dc92; head eab0bbb180148ba069434ad42e3b517343c988ed). The
fold is an InstCombine fold: `update.dpp(old, src, ctrl, row_mask = 0, ...)` is `old`.

Test: `llvm/test/Transforms/InstCombine/AMDGPU/amdgcn-intrinsics.ll`, function
`update_dpp_row_mask_zero`:

    %r = call i32 @llvm.amdgcn.update.dpp.i32(i32 %old, i32 %src, i32 1, i32 0, i32 15, i1 false)
    ; CHECK-NEXT:    ret i32 [[OLD:%.*]]

The test is IR to IR. The windows are reconstructed: the test's input IR (before) and its
CHECK'd output IR (`ret i32 %old`, after) compiled for gfx950
(`llc -mtriple=amdgcn -mcpu=gfx950`); encodings are `llvm-mc -show-encoding` of that output.

    before: v_mov_b32_dpp v0, v1 quad_perm:[1,0,0,0] row_mask:0x0 bank_mask:0xf
            ; class 265 on its DPP modifier path (`src0` = 250, `RjIsa.Exec.Gen.Cdna4.DppSdwa.c265`)
    after:  (nothing; `%old` is already in `v0`)

Live-out: every lane of `v0`. The proof runs the DPP body: the plan's row/bank mask is 0, so the
write-mask scope (`EXEC & row_bank_mask & source_write_mask`) is empty and `execute_move32`
writes no lane; the staged reads of `v1` report nothing.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.V5.Pr248230

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Verify.V5
open RjIsa.Logic.WaveAlu RjIsa.Logic.Examples.V5 RjIsa.Exec.DppSdwa RjIsa.Glue.DppSdwa
open RjIsa.Exec.Hand.Cdna4.DppSdwa

/-- The gfx950 code before the PR. -/
def before : Array (BitVec 32) := #[0x7e0002fa#32, 0x0f000101#32]

/-- The gfx950 code after the PR: empty. -/
def after : Array (BitVec 32) := #[]

/-- `v_mov_b32_dpp v0, v1 quad_perm:[1,0,0,0] row_mask:0x0 bank_mask:0xf`. -/
def iDpp : Decode.DecodedInst := { cls := 265, words := #[0x7e0002fa#32, 0x0f000101#32] }

/-- `v1` as the DPP `src0`. -/
def vSrc : Opnd := { type := .vgpr, size := 32, ev := 1, role := .src0 }

theorem dec_b0 : Decode.decodeWindow (before.extract 0 before.size) = .ok (iDpp, 2) := by rfl

theorem cb_dpp : Pilot.fMov.callback cfg iDpp =
    dppBody Gen.Cdna4.DppSdwa.c265 none cfg iDpp [vSrc] [vD 0] := by rfl

theorem dsts_dpp : dstOperandsMeta iDpp = [vD 0] := by rfl

theorem dpp_ctrl : ∃ d, iDpp.dpp = some d ∧ d.ctrl = 1 ∧ d.rowMask = 0 ∧ d.bankMask = 15 ∧
    d.boundCtrl = 0 ∧ d.fi = 0 :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem vsrc_v1 : VSrc vSrc 1 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The plan and the staging -/

/-- A zero row mask enables no lane. -/
theorem rowBank_zero (exec : BitVec 64) : (makeDppPlan 64 1 0 15 0 0 exec true).rowBank = 0 := by
  unfold makeDppPlan
  dsimp only
  split
  · rename_i h
    exact absurd h (by decide)
  · split <;> rfl

theorem stageLanes_nil (f : Nat → Rd (BitVec 64 × List Write)) (g : Loc → BitVec 64)
    (h : ∀ l, ((f l).run g).2 = []) : ∀ ls, ((stageLanes f ls).run g).2 = []
  | [] => rfl
  | l :: ls => by
    simp only [stageLanes, Rd.run_bind, Rd.run_pure', h l, stageLanes_nil f g h ls,
      List.nil_append]

/-- Staging `v1` reads only. -/
theorem stage_nil {s : WaveState cfg} (hg : s.gprIdxEn = false) (p : DppPlan) (dest : BitVec 64) :
    ((stageDppP cfg vSrc p dest).run (readLoc s)).2 = [] := by
  have hv : ∀ l, ((viewLaneP cfg vSrc ((simdVgprBaseP cfg vSrc false).run (readLoc s))
      0xF l).run (readLoc s)).2 = [] := by
    intro l
    simp only [viewLaneP, Rd.run_bind, Rd.run_pure', vsrc_v1.read hg]
  have hsz : ¬ (32 < vSrc.size) := by decide
  have hcap : Glue.simdCapable cfg vSrc = true := rfl
  have hbm : (if vSrc.size == 16 then (0x3 : BitVec 4) else 0xF) = 0xF := rfl
  simp only [stageDppP, hsz, ↓reduceIte, hcap, Bool.not_true, Bool.false_eq_true, hbm,
    Rd.run_bind, Rd.run_pure']
  refine stageLanes_nil _ _ (fun l => ?_) _
  split
  · exact hv _
  · split
    · exact hv _
    · rfl

/-! ## The tail under the empty write-mask scope -/

theorem and_zero64 (x : BitVec 64) : x &&& 0 = 0 := BitVec.and_zero
theorem zero_and64 (x : BitVec 64) : 0 &&& x = 0 := BitVec.zero_and

/-- Under the empty scope the VGPR write mask reads 0. -/
theorem wm_narrow0 (g : Loc → BitVec 64) :
    (vgprWriteMaskP cfg).run (narrowG .vgprWriteMask 0 g) = 0 := by
  show (g .vgprWriteMask &&& 0) &&& cfg.laneMask = 0
  rw [and_zero64, zero_and64]

/-- A whole-word VGPR destination writes no lane when the VGPR write mask reads 0. -/
theorem writeLanesAux_wm0 (o : Opnd) (g : Loc → BitVec 64) (hbm : o.writeByteMask = 0xF)
    (hrv : o.readsValue = true) {r : Nat} (hv : resolvedVgprOffset o.type o.ev = some r)
    (hwm : (vgprWriteMaskP cfg).run g = 0) (lanes : BitVec 64) (vals : Nat → BitVec 32) :
    ∀ ls, (writeLanesAux cfg o lanes vals ls).run g = []
  | [] => rfl
  | l :: ls => by
    have hl : (writeLane32P cfg o l (vals l)).run g = [] := by
      simp only [writeLane32P, hbm, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        Rd.run_bind, simdVgprBaseP, Bool.not_true, Bool.false_and, hrv, hv, Rd.run_map]
      split
      · rfl
      · simp only [Rd.run_bind, hwm, zero_getLsbD, Bool.not_false, ↓reduceIte]
        rfl
    have ih := writeLanesAux_wm0 o g hbm hrv hv hwm lanes vals ls
    simp only [writeLanesAux]
    split <;> simp [hl, ih]

/-- `execute_move32` of `v0` under the empty scope: no writes. -/
theorem move_nop (g : Loc → BitVec 64) (o : Opnd) (st : Array (BitVec 64))
    (ho : o.delegate = some st) :
    ∃ r, (ExceptT.run (Glue.executeMove32 cfg false (vD 0) o)).run
      (narrowG .vgprWriteMask 0 g) = .ok r ∧ r.causes = 0 ∧ r.writes = [] ∧ r.events = [] := by
  generalize hg' : narrowG .vgprWriteMask 0 g = g'
  have hrd : ∀ l, (readLane32P cfg o l).run g' = (lo32 (stagedLane st l), []) := by
    intro l
    simp [readLane32P, simdVgprBaseP, ho, readLaneExecP]
  have hwm : (vgprWriteMaskP cfg).run g' = 0 := by rw [← hg']; exact wm_narrow0 g
  by_cases he : (execMaskP cfg).run g' = 0
  · exact ⟨{ writes := [] }, by simp [Glue.executeMove32, Glue.executeUnary32, he], rfl, rfl,
      rfl⟩
  · have he' : ((execMaskP cfg).run g' == 0) = false := by simpa using he
    obtain ⟨a, ha, -⟩ := vectorInput32P_uniform o g' (fun l => lo32 (stagedLane st l)) hrd
      ((execMaskP cfg).run g')
    simp only [Glue.executeMove32, Bool.false_eq_true, ↓reduceIte, Glue.executeUnary32,
      run_bindX, run_liftRd, he', ha, failed, List.any_nil]
    rw [show callMirror _ RjArith.Api.rj_arith_v_mov_b32_w64 _ =
        pure (some (RjArith.Lane.out1 "d"
          (RjArith.Vgpr.mapExec ((execMaskP cfg).run g') (vgprOf fun _ => 0)
            fun i => (vgprOf a)[i]))) by
      simp only [callMirror, RjArith.Api.rj_arith_v_mov_b32_w64_eq, Pilot.flags_mov, bind,
        Except.bind, moveWave64_plain _ _ _ _ Pilot.validate_mov he, Functor.map, Except.map]]
    simp only [run_pureX, run_bindX, run_liftRd]
    refine ⟨_, rfl, rfl, ?_, rfl⟩
    show [] ++ (writeLanes32P cfg (vD 0) _ _).run g' = []
    rw [List.nil_append, writeLanes32P, writeLanesAux_wm0 (vD 0) g' rfl rfl (r := 0) rfl hwm]

/-! ## The DPP body -/

/-- The `move32` tail of class 265. -/
theorem tail_dpp (srcs : List Opnd) (e v w : BitVec 64) :
    dppTail Gen.Cdna4.DppSdwa.c265 none cfg iDpp srcs [vD 0] e v w =
      Glue.executeMove32 cfg false (vD 0) (Cdna4.opnd srcs 0) := rfl

/-- The DPP body of `v_mov_b32_dpp v0, v1 ... row_mask:0x0`: no writes. -/
theorem body_nop {s : WaveState cfg} (hg : s.gprIdxEn = false) :
    ∃ r, (ExceptT.run (dppBody Gen.Cdna4.DppSdwa.c265 none cfg iDpp [vSrc] [vD 0])).run
      (readLoc s) = .ok r ∧ r.causes = 0 ∧ r.writes = [] ∧ r.events = [] := by
  obtain ⟨d, hd, h1, h2, h3, h4, h5⟩ := dpp_ctrl
  unfold dppBody
  rw [hd]
  dsimp only
  simp only [run_bindX, run_liftRd]
  rw [h1, h2, h3, h4, h5]
  generalize hp : makeDppPlan cfg.lanes 1 0 15 0 0 ((execMaskP cfg).run (readLoc s)) true = p
  have hrb : p.rowBank = 0 := by rw [← hp]; exact rowBank_zero _
  have hst := stage_nil hg p ((execMaskP cfg).run (readLoc s))
  have ho : Cdna4.opnd [vSrc] Gen.Cdna4.DppSdwa.c265.dppSrc = vSrc := rfl
  rw [ho]
  generalize (stageDppP cfg vSrc p ((execMaskP cfg).run (readLoc s))).run (readLoc s) = st at hst
  obtain ⟨st, pre⟩ := st
  simp only at hst
  subst hst
  have hdel : delegateAt [vSrc] Gen.Cdna4.DppSdwa.c265.dppSrc (some st) =
      [{ vSrc with delegate := some st }] := rfl
  rw [hdel, hrb, and_zero64, zero_and64]
  simp only [withPre, failed, List.any_nil, Bool.false_eq_true, ↓reduceIte, run_bindX,
    withWm_run, run_pureX]
  rw [tail_dpp]
  obtain ⟨r, hr, hc, hw, he⟩ :=
    move_nop (readLoc s) (Cdna4.opnd [{ vSrc with delegate := some st }] 0) st rfl
  rw [hr]
  exact ⟨_, rfl, hc, by rw [hw]; rfl, he⟩

/-! ## The step and the regions -/

/-- The issue of `v_mov_b32_dpp v0, v1 ... row_mask:0x0`: only the error clear. -/
theorem step_dpp {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg} (hr : Ready s)
    (hfetch : Wave.fetch b code s.pc = some w) (hd : Decode.decodeWindow w = .ok (iDpp, 2)) :
    (aluMachine cfg).step b code s = .next (issuePost s [.clearError] 2) := by
  rw [Wave.machine_step hfetch]
  obtain ⟨r, hb, hc, hw, he⟩ := body_nop hr.2
  have hl : (ExceptT.run (Step.lockedBody cfg Pilot.fMov iDpp)).run (readLoc s) =
      .ok { r with writes := .clearError :: r.writes } := by
    rw [Step.lockedBody, Pilot.fMov_isValu, Pilot.fMov_isSalu, cb_dpp]
    refine lockedX_run _ _ _ _ _ _ ?_ ?_ hb
    · rw [dsts_dpp]
      exact discard_vdst hr.2 vD0
    · exact preserve_valu _ _
  have h := issue_alu_step (table := Table.forms) hd (by rfl) Pilot.forms_mov rfl rfl
    (by simp [hr.1]) hl hc
    (by rw [hw]; rfl) he (by rw [hw]; exact noPc dataW_nil)
    (by rw [hw]; exact (post_iss 2 dataW_nil).trans hr.3)
  rw [hw] at h
  exact h

theorem run_before {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b before).sys (aluMachine cfg))
      ((region b before).exitTest (aluMachine cfg))
      s (.exit t) ∧ ∀ l < 64, t.readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l) := by
  have hs : before.size < 2 ^ 32 := by decide
  -- v_mov_b32_dpp v0, v1 quad_perm:[1,0,0,0] row_mask:0x0 bank_mask:0xf
  have h1 := step_dpp (code := before) hr
    (by rw [hpc]; exact fetch_at b before 0 (by decide) hs) dec_b0
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_end (post_pc b _ 2 hpc) hs),
    fun l _ => ?_⟩
  exact post_cell (ws := []) (by simp [writeSet]) (by simp) (by simp)

theorem run_after {b : BitVec 64} {s : WaveState cfg} (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    Reach ((region b after).sys (aluMachine cfg)) ((region b after).exitTest (aluMachine cfg)) s
      (.exit s) :=
  reach_end hpc (by decide)

/-- `equiv` with the two windows at bases `b₁` and `b₂`, on the plain ALU issue machine.
`RjIsa.Logic.Examples.Machine.V5` lifts it to the wave machine. -/
theorem equivAt (b₁ b₂ : BitVec 64) :
    Equiv (aluMachine cfg) Ready (obs (lanes 0)) (region b₁ before)
      (region b₂ after) := by
  refine equiv_of_runs b₁ b₂ before after (lanes 0) fun s hr => ?_
  obtain ⟨t₁, h₁, e₁⟩ := run_before (b := b₁) (s := (region b₁ before).init (aluMachine cfg) s)
    (ready_init hr) (init_pc b₁ before s)
  refine ⟨t₁, _, h₁, run_after (init_pc b₂ after s), fun x hx => ?_⟩
  obtain ⟨l, hl, rfl⟩ := mem_lanes hx
  rw [e₁ l hl]
  rfl

/-- **V5, PR #248230.** From every `Ready` state the before gfx950 window (one DPP move with a
zero row mask) runs to its end without a model gap or an execution error, the empty after
window exits at once, and both agree on every lane of `v0`. -/
theorem equiv (b : BitVec 64) :
    Equiv (machine cfg) Ready (obs (lanes 0)) (region b before) (region b after) :=
  Equiv.of_alu (equivAt b b)

end RjIsa.Logic.Examples.V5.Pr248230
