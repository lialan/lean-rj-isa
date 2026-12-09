-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.V5.InstsDiv
import RjIsa.Logic.Examples.V5.Pr230701

/-!
# V5: llvm/llvm-project#230701, the divergent variant

PR #230701 (`Pr230701`) on the test's own divergent function `and_anyext_bool`
(`llvm/test/CodeGen/AMDGPU/combine-and-sext-bool.ll`,
`%and = and (sext (icmp eq %x, 0)), (lshr %y, 31)` with `%x` and `%y` in VGPRs), compiled for
gfx950 (`llc -mtriple=amdgcn -mcpu=gfx950`) with llc built at the base commit
c7886d5a6fa880331da06603cd4b4cbca48978d5 (before) and at the merge commit
23f90e54e7088e333ebaa5f217b67b2c016904ab (after). The compare is a VALU write of VCC, so gfx950
puts an `s_nop` before the `v_cndmask` that reads it. Encodings are `llvm-mc -show-encoding` of
that output; the windows are the function bodies between `s_waitcnt` and `s_setpc_b64`.

    before: v_cmp_eq_u32_e32 vcc, 0, v0        ; class 496
            v_lshrrev_b32_e32 v1, 31, v1       ; class 566
            s_nop 0                            ; class 74
            v_cndmask_b32_e64 v0, 0, 1, vcc    ; class 804
            v_and_b32_e32 v0, v0, v1           ; class 569
    after:  v_lshrrev_b32_e32 v1, 31, v1       ; class 566
            v_cmp_eq_u32_e32 vcc, 0, v0        ; class 496
            s_nop 1                            ; class 74
            v_cndmask_b32_e32 v0, 0, v1, vcc   ; class 550

Live-out: every lane of `v0`. `v1` and `VCC` end equal on both sides but are temporaries the
function does not return; SCC is not written.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.V5.Pr230701Div

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Verify.V5
open RjIsa.Logic.WaveAlu RjIsa.Logic.Examples.V5
open RjIsa.Logic.Examples.V5.Pr230701 (shr31 one_and_shr31)

/-- The gfx950 code before the PR. -/
def before : Array (BitVec 32) :=
  #[0x7d940080#32, 0x2002029f#32, 0xbf800000#32, 0xd1000000#32, 0x01a90280#32, 0x26000300#32]

/-- The gfx950 code after the PR. -/
def after : Array (BitVec 32) := #[0x2002029f#32, 0x7d940080#32, 0xbf800001#32, 0x00000280#32]

theorem dec_b0 : Decode.decodeWindow (before.extract 0 before.size) = .ok (iCmpEqV, 1) := by rfl
theorem dec_b1 : Decode.decodeWindow (before.extract 1 before.size) = .ok (iLshr31v1, 1) := by
  rfl
theorem dec_b2 : Decode.decodeWindow (before.extract 2 before.size) = .ok (iNop0, 1) := by rfl
theorem dec_b3 : Decode.decodeWindow (before.extract 3 before.size) = .ok (iCnd3_1, 2) := by rfl
theorem dec_b5 : Decode.decodeWindow (before.extract 5 before.size) = .ok (iAnd01, 1) := by rfl
theorem dec_a0 : Decode.decodeWindow (after.extract 0 after.size) = .ok (iLshr31v1, 1) := by rfl
theorem dec_a1 : Decode.decodeWindow (after.extract 1 after.size) = .ok (iCmpEqV, 1) := by rfl
theorem dec_a2 : Decode.decodeWindow (after.extract 2 after.size) = .ok (iNop1, 1) := by rfl
theorem dec_a3 : Decode.decodeWindow (after.extract 3 after.size) = .ok (iCnd0v1, 1) := by rfl

/-- Lane `l` of `v0` after the before code. -/
def resBefore (s : WaveState cfg) (l : Nat) : BitVec 32 :=
  if (act s).getLsbD l then
    (if (cmp0 .equal s).getLsbD l then 1 else 0) &&& shr31 (s.readCell (.vgpr 1 l))
  else s.readCell (.vgpr 0 l)

/-- Lane `l` of `v0` after the after code. -/
def resAfter (s : WaveState cfg) (l : Nat) : BitVec 32 :=
  if (act s).getLsbD l then
    (if (cmp0 .equal s).getLsbD l then shr31 (s.readCell (.vgpr 1 l)) else 0)
  else s.readCell (.vgpr 0 l)

theorem run_before {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b before).sys (aluMachine cfg))
      ((region b before).exitTest (aluMachine cfg))
      s (.exit t) ∧ ∀ l < 64, t.readCell (.vgpr 0 l) = resBefore s l := by
  have hs : before.size < 2 ^ 32 := by decide
  -- v_cmp_eq_u32_e32 vcc, 0, v0
  have h1 := step_cmpEqV (code := before) hr
    (by rw [hpc]; exact fetch_at b before 0 (by decide) hs) dec_b0
  have p1 := post_pc b (.clearError :: setVccRawW cfg (cmp0 .equal s)) 1 hpc
  have r1 := post_ready 1 (dataW_vcc (cmp0 .equal s)) hr
  have m1 := vcc_post s (cmp0 .equal s) 1
  have a1 := act_post (s := s) 1 (dataW_vcc (cmp0 .equal s))
  have v1 : ∀ r l, (issuePost s (.clearError :: setVccRawW cfg (cmp0 .equal s)) 1).readCell
      (.vgpr r l) = s.readCell (.vgpr r l) := fun _ _ => lane_post 1 (nw_vcc _ (by simp) (by simp))
  generalize issuePost s (.clearError :: setVccRawW cfg (cmp0 .equal s)) 1 = s1
    at h1 p1 r1 m1 a1 v1
  -- v_lshrrev_b32_e32 v1, 31, v1
  have h2 := step_lshr31v1 (code := before) r1
    (by rw [p1]; exact fetch_at b before 1 (by decide) hs) dec_b1
  have p2 := post_pc b (.clearError :: vWrites 1 (act s1)
    (fun l => shr31 (s1.readCell (.vgpr 1 l))) (List.range 64)) 1 p1
  have r2 := post_ready 1 (dataW_vWrites 1 (act s1)
    (fun l => shr31 (s1.readCell (.vgpr 1 l))) (List.range 64)) r1
  have a2 := act_post (s := s1) 1 (dataW_vWrites 1 (act s1)
    (fun l => shr31 (s1.readCell (.vgpr 1 l))) (List.range 64))
  have m2 := vcc_keep (s := s1) 1
    (nw_vWrites (r := 1) (act s1) (fun l => shr31 (s1.readCell (.vgpr 1 l))) (List.range 64)
      (fun _ => by simp))
    (nw_vWrites (r := 1) (act s1) (fun l => shr31 (s1.readCell (.vgpr 1 l))) (List.range 64)
      (fun _ => by simp))
  have v2 : ∀ l < 64, (issuePost s1 (.clearError :: vWrites 1 (act s1)
      (fun l => shr31 (s1.readCell (.vgpr 1 l))) (List.range 64)) 1).readCell (.vgpr 1 l) =
      if (act s1).getLsbD l then shr31 (s1.readCell (.vgpr 1 l)) else s1.readCell (.vgpr 1 l) :=
    fun l hl => post_vgpr 1 _ _ 1 (by decide) hl
  have u2 : ∀ l, (issuePost s1 (.clearError :: vWrites 1 (act s1)
      (fun l => shr31 (s1.readCell (.vgpr 1 l))) (List.range 64)) 1).readCell (.vgpr 0 l) =
      s1.readCell (.vgpr 0 l) := fun _ =>
    lane_post 1 (nw_vWrites (r := 1) _ _ _ (fun _ => by simp))
  generalize issuePost s1 (.clearError :: vWrites 1 (act s1)
    (fun l => shr31 (s1.readCell (.vgpr 1 l))) (List.range 64)) 1 = s2 at h2 p2 r2 a2 m2 v2 u2
  -- s_nop 0
  have h3 := step_nop0 (code := before) r2
    (by rw [p2]; exact fetch_at b before 2 (by decide) hs) dec_b2
  have p3 := post_pc b [.clearError] 1 p2
  have r3 := post_ready 1 dataW_nil r2
  have m3 := vcc_keep (s := s2) (ws := []) 1 (by simp [writeSet]) (by simp [writeSet])
  have a3 := act_post (s := s2) 1 dataW_nil
  have v3 : ∀ r l, (issuePost s2 [.clearError] 1).readCell (.vgpr r l) =
      s2.readCell (.vgpr r l) := fun _ _ => lane_post 1 (by simp [writeSet])
  generalize issuePost s2 [.clearError] 1 = s3 at h3 p3 r3 m3 a3 v3
  -- v_cndmask_b32_e64 v0, 0, 1, vcc
  have h4 := step_cnd3_1 (code := before) r3
    (by rw [p3]; exact fetch_at b before 3 (by decide) hs) dec_b3
  have p4 := post_pc b (.clearError :: vWrites 0 (act s3)
    (fun l => if s3.vccMask.getLsbD l then 1 else 0) (List.range 64)) 2 p3
  have r4 := post_ready 2 (dataW_vWrites 0 (act s3)
    (fun l => if s3.vccMask.getLsbD l then 1 else 0) (List.range 64)) r3
  have a4 := act_post (s := s3) 2 (dataW_vWrites 0 (act s3)
    (fun l => if s3.vccMask.getLsbD l then 1 else 0) (List.range 64))
  have v4 : ∀ l < 64, (issuePost s3 (.clearError :: vWrites 0 (act s3)
      (fun l => if s3.vccMask.getLsbD l then 1 else 0) (List.range 64)) 2).readCell
      (.vgpr 0 l) = if (act s3).getLsbD l then (if s3.vccMask.getLsbD l then 1 else 0)
        else s3.readCell (.vgpr 0 l) :=
    fun l hl => post_vgpr 0 _ _ 2 (by decide) hl
  have w4 : ∀ l, (issuePost s3 (.clearError :: vWrites 0 (act s3)
      (fun l => if s3.vccMask.getLsbD l then 1 else 0) (List.range 64)) 2).readCell
      (.vgpr 1 l) = s3.readCell (.vgpr 1 l) := fun _ =>
    lane_post 2 (nw_vWrites (r := 0) _ _ _ (fun _ => by simp))
  generalize issuePost s3 (.clearError :: vWrites 0 (act s3)
    (fun l => if s3.vccMask.getLsbD l then 1 else 0) (List.range 64)) 2 = s4
    at h4 p4 r4 a4 v4 w4
  -- v_and_b32_e32 v0, v0, v1
  have h5 := step_and01 (code := before) r4
    (by rw [p4]; exact fetch_at b before 5 (by decide) hs) dec_b5
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_next 1 p1 (by decide) hs h2
    (reach_next 2 p2 (by decide) hs h3 (reach_next 3 p3 (by decide) hs h4
      (reach_next 5 p4 (by decide) hs h5 (reach_end (post_pc b _ 1 p4) hs))))), fun l hl => ?_⟩
  rw [post_vgpr 0 _ _ 1 (by decide) hl, v4 l hl, w4, v3, v3, v2 l hl, u2, a4, a3, m3, m2, m1, a2,
    a1]
  simp only [v1]
  unfold resBefore
  cases (act s).getLsbD l <;> rfl

theorem run_after {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b after).sys (aluMachine cfg)) ((region b after).exitTest (aluMachine cfg))
      s (.exit t) ∧ ∀ l < 64, t.readCell (.vgpr 0 l) = resAfter s l := by
  have hs : after.size < 2 ^ 32 := by decide
  -- v_lshrrev_b32_e32 v1, 31, v1
  have h1 := step_lshr31v1 (code := after) hr
    (by rw [hpc]; exact fetch_at b after 0 (by decide) hs) dec_a0
  have p1 := post_pc b (.clearError :: vWrites 1 (act s)
    (fun l => shr31 (s.readCell (.vgpr 1 l))) (List.range 64)) 1 hpc
  have r1 := post_ready 1 (dataW_vWrites 1 (act s)
    (fun l => shr31 (s.readCell (.vgpr 1 l))) (List.range 64)) hr
  have a1 := act_post (s := s) 1 (dataW_vWrites 1 (act s)
    (fun l => shr31 (s.readCell (.vgpr 1 l))) (List.range 64))
  have e1 := post_execMask (s := s) 1 (dataW_vWrites 1 (act s)
    (fun l => shr31 (s.readCell (.vgpr 1 l))) (List.range 64))
  have v1 : ∀ l < 64, (issuePost s (.clearError :: vWrites 1 (act s)
      (fun l => shr31 (s.readCell (.vgpr 1 l))) (List.range 64)) 1).readCell (.vgpr 1 l) =
      if (act s).getLsbD l then shr31 (s.readCell (.vgpr 1 l)) else s.readCell (.vgpr 1 l) :=
    fun l hl => post_vgpr 1 _ _ 1 (by decide) hl
  have u1 : ∀ l, (issuePost s (.clearError :: vWrites 1 (act s)
      (fun l => shr31 (s.readCell (.vgpr 1 l))) (List.range 64)) 1).readCell (.vgpr 0 l) =
      s.readCell (.vgpr 0 l) := fun _ =>
    lane_post 1 (nw_vWrites (r := 1) _ _ _ (fun _ => by simp))
  generalize issuePost s (.clearError :: vWrites 1 (act s)
    (fun l => shr31 (s.readCell (.vgpr 1 l))) (List.range 64)) 1 = s1 at h1 p1 r1 a1 e1 v1 u1
  have c1 : cmp0 .equal s1 = cmp0 .equal s := cmp0_congr _ e1 u1
  -- v_cmp_eq_u32_e32 vcc, 0, v0
  have h2 := step_cmpEqV (code := after) r1
    (by rw [p1]; exact fetch_at b after 1 (by decide) hs) dec_a1
  have p2 := post_pc b (.clearError :: setVccRawW cfg (cmp0 .equal s1)) 1 p1
  have r2 := post_ready 1 (dataW_vcc (cmp0 .equal s1)) r1
  have m2 := vcc_post s1 (cmp0 .equal s1) 1
  have a2 := act_post (s := s1) 1 (dataW_vcc (cmp0 .equal s1))
  have v2 : ∀ r l, (issuePost s1 (.clearError :: setVccRawW cfg (cmp0 .equal s1)) 1).readCell
      (.vgpr r l) = s1.readCell (.vgpr r l) := fun _ _ => lane_post 1 (nw_vcc _ (by simp) (by simp))
  generalize issuePost s1 (.clearError :: setVccRawW cfg (cmp0 .equal s1)) 1 = s2
    at h2 p2 r2 m2 a2 v2
  -- s_nop 1
  have h3 := step_nop1 (code := after) r2
    (by rw [p2]; exact fetch_at b after 2 (by decide) hs) dec_a2
  have p3 := post_pc b [.clearError] 1 p2
  have r3 := post_ready 1 dataW_nil r2
  have m3 := vcc_keep (s := s2) (ws := []) 1 (by simp [writeSet]) (by simp [writeSet])
  have a3 := act_post (s := s2) 1 dataW_nil
  have v3 : ∀ r l, (issuePost s2 [.clearError] 1).readCell (.vgpr r l) =
      s2.readCell (.vgpr r l) := fun _ _ => lane_post 1 (by simp [writeSet])
  generalize issuePost s2 [.clearError] 1 = s3 at h3 p3 r3 m3 a3 v3
  -- v_cndmask_b32_e32 v0, 0, v1, vcc
  have h4 := step_cnd0v1 (code := after) r3
    (by rw [p3]; exact fetch_at b after 3 (by decide) hs) dec_a3
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_next 1 p1 (by decide) hs h2
    (reach_next 2 p2 (by decide) hs h3 (reach_next 3 p3 (by decide) hs h4
      (reach_end (post_pc b _ 1 p3) hs)))), fun l hl => ?_⟩
  rw [post_vgpr 0 _ _ 1 (by decide) hl, v3, v3, v2, v2, v1 l hl, u1, a3, a2, m3, m2, c1, a1]
  unfold resAfter
  cases (act s).getLsbD l <;> rfl

/-- The two lane results agree. -/
theorem res_eq (s : WaveState cfg) {l : Nat} : resBefore s l = resAfter s l := by
  unfold resBefore resAfter
  split
  · cases (cmp0 .equal s).getLsbD l
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_and32]
    · simp only [↓reduceIte, one_and_shr31]
  · rfl

/-- `equiv` with the two windows at bases `b₁` and `b₂`, on the plain ALU issue machine.
`RjIsa.Logic.Examples.Machine.V5` lifts it to the wave machine. -/
theorem equivAt (b₁ b₂ : BitVec 64) :
    Equiv (aluMachine cfg) Ready (obs (lanes 0)) (region b₁ before)
      (region b₂ after) := by
  refine equiv_of_runs b₁ b₂ before after (lanes 0) fun s hr => ?_
  obtain ⟨t₁, h₁, e₁⟩ := run_before (b := b₁) (s := (region b₁ before).init (aluMachine cfg) s)
    (ready_init hr) (init_pc b₁ before s)
  obtain ⟨t₂, h₂, e₂⟩ := run_after (b := b₂) (s := (region b₂ after).init (aluMachine cfg) s)
    (ready_init hr) (init_pc b₂ after s)
  refine ⟨t₁, t₂, h₁, h₂, fun x hx => ?_⟩
  obtain ⟨l, hl, rfl⟩ := mem_lanes hx
  rw [e₁ l hl, e₂ l hl]
  exact res_eq _

/-- **V5, PR #230701, divergent variant.** From every `Ready` state the before and after gfx950
windows of the test's divergent function both run to their end without a model gap or an
execution error, and agree on every lane of `v0`. -/
theorem equiv (b : BitVec 64) :
    Equiv (machine cfg) Ready (obs (lanes 0)) (region b before) (region b after) :=
  Equiv.of_alu (equivAt b b)

end RjIsa.Logic.Examples.V5.Pr230701Div
