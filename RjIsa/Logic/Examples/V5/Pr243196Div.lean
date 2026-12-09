-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.V5.InstsDiv

/-!
# V5: llvm/llvm-project#243196, the divergent variant

PR #243196 (`Pr243196`) on the divergent function `or_sext_bool`
(`%or = or (sext (icmp eq %x, 0)), %y` with `%x` and `%y` in VGPRs, the shape of `or.ll`'s
`or_sext_bool`), compiled for gfx950 (`llc -mtriple=amdgcn -mcpu=gfx950`) with llc built at the
base commit 734611009f6805047f1ab9d14563347cb473fe43 (before) and at the merge commit
94ae05ac4149f10f432db8cf42c6026276c9c062 (after). The compare is a VALU write of VCC, so gfx950
puts an `s_nop` before the `v_cndmask` that reads it. Encodings are `llvm-mc -show-encoding` of
that output; the windows are the function bodies between `s_waitcnt` and `s_setpc_b64`.

    before: v_cmp_eq_u32_e32 vcc, 0, v0        ; class 496
            s_nop 1                            ; class 74
            v_cndmask_b32_e64 v0, 0, -1, vcc   ; class 804
            v_or_b32_e32 v0, v0, v1            ; class 570
    after:  v_cmp_ne_u32_e32 vcc, 0, v0        ; class 499
            s_nop 1                            ; class 74
            v_cndmask_b32_e32 v0, -1, v1, vcc  ; class 550

Live-out: every lane of `v0`. `VCC` is a temporary on both sides; SCC is not written.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.V5.Pr243196Div

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Verify.V5
open RjIsa.Logic.WaveAlu RjIsa.Logic.Examples.V5

/-- The gfx950 code before the PR. -/
def before : Array (BitVec 32) :=
  #[0x7d940080#32, 0xbf800001#32, 0xd1000000#32, 0x01a98280#32, 0x28000300#32]

/-- The gfx950 code after the PR. -/
def after : Array (BitVec 32) := #[0x7d9a0080#32, 0xbf800001#32, 0x000002c1#32]

theorem dec_b0 : Decode.decodeWindow (before.extract 0 before.size) = .ok (iCmpEqV, 1) := by rfl
theorem dec_b1 : Decode.decodeWindow (before.extract 1 before.size) = .ok (iNop1, 1) := by rfl
theorem dec_b2 : Decode.decodeWindow (before.extract 2 before.size) = .ok (iCnd3_M1, 2) := by rfl
theorem dec_b4 : Decode.decodeWindow (before.extract 4 before.size) = .ok (iOr01, 1) := by rfl
theorem dec_a0 : Decode.decodeWindow (after.extract 0 after.size) = .ok (iCmpNeV, 1) := by rfl
theorem dec_a1 : Decode.decodeWindow (after.extract 1 after.size) = .ok (iNop1, 1) := by rfl
theorem dec_a2 : Decode.decodeWindow (after.extract 2 after.size) = .ok (iCndM1v1, 1) := by rfl

/-- Lane `l` of `v0` after the before code. -/
def resBefore (s : WaveState cfg) (l : Nat) : BitVec 32 :=
  if (act s).getLsbD l then
    (if (cmp0 .equal s).getLsbD l then -1 else 0) ||| s.readCell (.vgpr 1 l)
  else s.readCell (.vgpr 0 l)

/-- Lane `l` of `v0` after the after code. -/
def resAfter (s : WaveState cfg) (l : Nat) : BitVec 32 :=
  if (act s).getLsbD l then
    (if (cmp0 .notEqual s).getLsbD l then s.readCell (.vgpr 1 l) else -1)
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
  -- s_nop 1
  have h2 := step_nop1 (code := before) r1
    (by rw [p1]; exact fetch_at b before 1 (by decide) hs) dec_b1
  have p2 := post_pc b [.clearError] 1 p1
  have r2 := post_ready 1 dataW_nil r1
  have m2 := vcc_keep (s := s1) (ws := []) 1 (by simp [writeSet]) (by simp [writeSet])
  have a2 := act_post (s := s1) 1 dataW_nil
  have v2 : ∀ r l, (issuePost s1 [.clearError] 1).readCell (.vgpr r l) =
      s1.readCell (.vgpr r l) := fun _ _ => lane_post 1 (by simp [writeSet])
  generalize issuePost s1 [.clearError] 1 = s2 at h2 p2 r2 m2 a2 v2
  -- v_cndmask_b32_e64 v0, 0, -1, vcc
  have h3 := step_cnd3_M1 (code := before) r2
    (by rw [p2]; exact fetch_at b before 2 (by decide) hs) dec_b2
  have p3 := post_pc b (.clearError :: vWrites 0 (act s2)
    (fun l => if s2.vccMask.getLsbD l then -1 else 0) (List.range 64)) 2 p2
  have r3 := post_ready 2 (dataW_vWrites 0 (act s2)
    (fun l => if s2.vccMask.getLsbD l then -1 else 0) (List.range 64)) r2
  have a3 := act_post (s := s2) 2 (dataW_vWrites 0 (act s2)
    (fun l => if s2.vccMask.getLsbD l then -1 else 0) (List.range 64))
  have v3 : ∀ l < 64, (issuePost s2 (.clearError :: vWrites 0 (act s2)
      (fun l => if s2.vccMask.getLsbD l then -1 else 0) (List.range 64)) 2).readCell
      (.vgpr 0 l) = if (act s2).getLsbD l then (if s2.vccMask.getLsbD l then -1 else 0)
        else s2.readCell (.vgpr 0 l) :=
    fun l hl => post_vgpr 0 _ _ 2 (by decide) hl
  have w3 : ∀ l, (issuePost s2 (.clearError :: vWrites 0 (act s2)
      (fun l => if s2.vccMask.getLsbD l then -1 else 0) (List.range 64)) 2).readCell
      (.vgpr 1 l) = s2.readCell (.vgpr 1 l) := fun _ =>
    lane_post 2 (nw_vWrites (r := 0) _ _ _ (fun _ => by simp))
  generalize issuePost s2 (.clearError :: vWrites 0 (act s2)
    (fun l => if s2.vccMask.getLsbD l then -1 else 0) (List.range 64)) 2 = s3
    at h3 p3 r3 a3 v3 w3
  -- v_or_b32_e32 v0, v0, v1
  have h4 := step_or01 (code := before) r3
    (by rw [p3]; exact fetch_at b before 4 (by decide) hs) dec_b4
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_next 1 p1 (by decide) hs h2
    (reach_next 2 p2 (by decide) hs h3 (reach_next 4 p3 (by decide) hs h4
      (reach_end (post_pc b _ 1 p3) hs)))), fun l hl => ?_⟩
  rw [post_vgpr 0 _ _ 1 (by decide) hl, v3 l hl, w3, a3, a2, a1, m2, m1]
  simp only [v2, v1]
  unfold resBefore
  cases (act s).getLsbD l <;> rfl

theorem run_after {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b after).sys (aluMachine cfg)) ((region b after).exitTest (aluMachine cfg))
      s (.exit t) ∧ ∀ l < 64, t.readCell (.vgpr 0 l) = resAfter s l := by
  have hs : after.size < 2 ^ 32 := by decide
  -- v_cmp_ne_u32_e32 vcc, 0, v0
  have h1 := step_cmpNeV (code := after) hr
    (by rw [hpc]; exact fetch_at b after 0 (by decide) hs) dec_a0
  have p1 := post_pc b (.clearError :: setVccRawW cfg (cmp0 .notEqual s)) 1 hpc
  have r1 := post_ready 1 (dataW_vcc (cmp0 .notEqual s)) hr
  have m1 := vcc_post s (cmp0 .notEqual s) 1
  have a1 := act_post (s := s) 1 (dataW_vcc (cmp0 .notEqual s))
  have v1 : ∀ r l, (issuePost s (.clearError :: setVccRawW cfg (cmp0 .notEqual s)) 1).readCell
      (.vgpr r l) = s.readCell (.vgpr r l) := fun _ _ => lane_post 1 (nw_vcc _ (by simp) (by simp))
  generalize issuePost s (.clearError :: setVccRawW cfg (cmp0 .notEqual s)) 1 = s1
    at h1 p1 r1 m1 a1 v1
  -- s_nop 1
  have h2 := step_nop1 (code := after) r1
    (by rw [p1]; exact fetch_at b after 1 (by decide) hs) dec_a1
  have p2 := post_pc b [.clearError] 1 p1
  have r2 := post_ready 1 dataW_nil r1
  have m2 := vcc_keep (s := s1) (ws := []) 1 (by simp [writeSet]) (by simp [writeSet])
  have a2 := act_post (s := s1) 1 dataW_nil
  have v2 : ∀ r l, (issuePost s1 [.clearError] 1).readCell (.vgpr r l) =
      s1.readCell (.vgpr r l) := fun _ _ => lane_post 1 (by simp [writeSet])
  generalize issuePost s1 [.clearError] 1 = s2 at h2 p2 r2 m2 a2 v2
  -- v_cndmask_b32_e32 v0, -1, v1, vcc
  have h3 := step_cndM1v1 (code := after) r2
    (by rw [p2]; exact fetch_at b after 2 (by decide) hs) dec_a2
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_next 1 p1 (by decide) hs h2
    (reach_next 2 p2 (by decide) hs h3 (reach_end (post_pc b _ 1 p2) hs))), fun l hl => ?_⟩
  rw [post_vgpr 0 _ _ 1 (by decide) hl, a2, a1, m2, m1]
  simp only [v2, v1]
  unfold resAfter
  cases (act s).getLsbD l <;> rfl

/-- The two lane results agree. -/
theorem res_eq (s : WaveState cfg) {l : Nat} (hl : l < 64) : resBefore s l = resAfter s l := by
  unfold resBefore resAfter
  split
  · rename_i ha
    rw [cmp0_act .equal hl ha, cmp0_act .notEqual hl ha, cmpBit_equal, cmpBit_notEqual]
    cases (0 : BitVec 32) == s.readCell (.vgpr 0 l)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, zero_or32]
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, neg_one_or]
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
  exact res_eq _ hl

/-- **V5, PR #243196, divergent variant.** From every `Ready` state the before and after gfx950
windows of the divergent function both run to their end without a model gap or an execution
error, and agree on every lane of `v0`. -/
theorem equiv (b : BitVec 64) :
    Equiv (machine cfg) Ready (obs (lanes 0)) (region b before) (region b after) :=
  Equiv.of_alu (equivAt b b)

end RjIsa.Logic.Examples.V5.Pr243196Div
