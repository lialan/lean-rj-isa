-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.V5.Run

/-!
# V5: llvm/llvm-project#243196, `OR` of a sign-extended SGPR boolean to `SELECT`

PR #243196 ("[AMDGPU] Fold `OR` of `{SIGN|ANY}_EXTEND`ed SGPR booleans to `SELECT`", merged as
94ae05ac4149f10f432db8cf42c6026276c9c062 on 734611009f6805047f1ab9d14563347cb473fe43).

Test: `llvm/test/CodeGen/AMDGPU/or.ll`, function `or_sext_bool_uniform_cond`
(`%or = or (sext (icmp eq %x, 0)), %y`, `%x` inreg). The test's RUN lines are GFX6 and GFX8
only; its CHECK lines after the PR are

    s_cmp_lg_u32 s16, 0
    s_cselect_b64 vcc, -1, 0
    v_cndmask_b32_e32 v0, -1, v0, vcc

The windows below are that function compiled for gfx950 (`llc -mtriple=amdgcn -mcpu=gfx950`)
with llc built at the base commit (before) and at the merge commit (after); on gfx950 `%x`
arrives in `s0`. Encodings are `llvm-mc -show-encoding` of that output.

    before: s_cmp_eq_u32 s0, 0          ; class 60
            s_cselect_b32 s0, -1, 0     ; class 137
            v_or_b32_e32 v0, s0, v0     ; class 570
    after:  s_cmp_lg_u32 s0, 0          ; class 61
            s_cselect_b64 vcc, -1, 0    ; class 138
            v_cndmask_b32_e32 v0, -1, v0, vcc  ; class 550

Live-out: every lane of `v0` (the return value). `s0` and `VCC` are temporaries the function
does not return (`s0` is overwritten only before, `VCC` only after) and SCC is dead at the
`s_setpc_b64`.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.V5.Pr243196

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Verify.V5
open RjIsa.Logic.WaveAlu RjIsa.Logic.Examples.V5

/-- The gfx950 code before the PR. -/
def before : Array (BitVec 32) := #[0xbf068000#32, 0x850080c1#32, 0x28000000#32]

/-- The gfx950 code after the PR. -/
def after : Array (BitVec 32) := #[0xbf078000#32, 0x85ea80c1#32, 0x000000c1#32]

theorem dec_b0 : Decode.decodeWindow (before.extract 0 before.size) = .ok (iCmpEq, 1) := by rfl
theorem dec_b1 : Decode.decodeWindow (before.extract 1 before.size) = .ok (iSelM1, 1) := by rfl
theorem dec_b2 : Decode.decodeWindow (before.extract 2 before.size) = .ok (iOrS0, 1) := by rfl
theorem dec_a0 : Decode.decodeWindow (after.extract 0 after.size) = .ok (iCmpLg, 1) := by rfl
theorem dec_a1 : Decode.decodeWindow (after.extract 1 after.size) = .ok (iSelVcc, 1) := by rfl
theorem dec_a2 : Decode.decodeWindow (after.extract 2 after.size) = .ok (iCndM1, 1) := by rfl

/-- Lane `l` of `v0` after the before code. -/
def resBefore (s : WaveState cfg) (l : Nat) : BitVec 32 :=
  if (act s).getLsbD l then
    (if s.readCell (.sgpr 0) == 0 then -1 else 0) ||| s.readCell (.vgpr 0 l)
  else s.readCell (.vgpr 0 l)

/-- Lane `l` of `v0` after the after code. -/
def resAfter (s : WaveState cfg) (l : Nat) : BitVec 32 :=
  if (act s).getLsbD l then
    (if (if s.readCell (.sgpr 0) != 0 then (-1 : BitVec 64) else 0).getLsbD l then
      s.readCell (.vgpr 0 l) else -1)
  else s.readCell (.vgpr 0 l)

theorem run_before {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b before).sys (aluMachine cfg))
      ((region b before).exitTest (aluMachine cfg))
      s (.exit t) ∧ ∀ l < 64, t.readCell (.vgpr 0 l) = resBefore s l := by
  have hs : before.size < 2 ^ 32 := by decide
  -- s_cmp_eq_u32 s0, 0
  have h1 := step_cmpEq (code := before) hr
    (by rw [hpc]; exact fetch_at b before 0 (by decide) hs) dec_b0
  have p1 := post_pc b (.clearError :: writeSccW (s.readCell (.sgpr 0) == 0)) 1 hpc
  have r1 := post_ready 1 (dataW_scc (s.readCell (.sgpr 0) == 0)) hr
  have c1 := scc_post s (s.readCell (.sgpr 0) == 0) 1
  have a1 := act_post (s := s) 1 (dataW_scc (s.readCell (.sgpr 0) == 0))
  have v1 : ∀ l, (issuePost s (.clearError :: writeSccW (s.readCell (.sgpr 0) == 0)) 1).readCell
      (.vgpr 0 l) = s.readCell (.vgpr 0 l) := fun l => lane_post 1 (nw_scc _ (by simp))
  generalize issuePost s (.clearError :: writeSccW (s.readCell (.sgpr 0) == 0)) 1 = s1
    at h1 p1 r1 c1 a1 v1
  -- s_cselect_b32 s0, -1, 0
  have h2 := step_selM1 (code := before) r1
    (by rw [p1]; exact fetch_at b before 1 (by decide) hs) dec_b1
  have p2 := post_pc b (.clearError :: [.word (.sgpr 0) (if s1.readScc then -1 else 0)]) 1 p1
  have r2 := post_ready 1 (dataW_sgpr 0 (if s1.readScc then -1 else 0)) r1
  have g2 := sgpr_post s1 0 (by decide) (if s1.readScc then -1 else 0) 1
  have a2 := act_post (s := s1) 1 (dataW_sgpr 0 (if s1.readScc then -1 else 0))
  have v2 : ∀ l, (issuePost s1 (.clearError :: [.word (.sgpr 0) (if s1.readScc then -1 else 0)])
      1).readCell (.vgpr 0 l) = s1.readCell (.vgpr 0 l) := fun l =>
    lane_post 1 (nw_word _ (by simp))
  generalize issuePost s1 (.clearError :: [.word (.sgpr 0) (if s1.readScc then -1 else 0)]) 1 = s2
    at h2 p2 r2 g2 a2 v2
  -- v_or_b32_e32 v0, s0, v0
  have h3 := step_orS0 (code := before) r2
    (by rw [p2]; exact fetch_at b before 2 (by decide) hs) dec_b2
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_next 1 p1 (by decide) hs h2
    (reach_next 2 p2 (by decide) hs h3 (reach_end (post_pc b _ 1 p2) hs))), fun l hl => ?_⟩
  rw [post_vgpr 0 _ _ 1 (by decide) hl, a2, a1, g2, c1, v2, v1]
  rfl

theorem run_after {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b after).sys (aluMachine cfg)) ((region b after).exitTest (aluMachine cfg))
      s (.exit t) ∧ ∀ l < 64, t.readCell (.vgpr 0 l) = resAfter s l := by
  have hs : after.size < 2 ^ 32 := by decide
  -- s_cmp_lg_u32 s0, 0
  have h1 := step_cmpLg (code := after) hr
    (by rw [hpc]; exact fetch_at b after 0 (by decide) hs) dec_a0
  have p1 := post_pc b (.clearError :: writeSccW (s.readCell (.sgpr 0) != 0)) 1 hpc
  have r1 := post_ready 1 (dataW_scc (s.readCell (.sgpr 0) != 0)) hr
  have c1 := scc_post s (s.readCell (.sgpr 0) != 0) 1
  have a1 := act_post (s := s) 1 (dataW_scc (s.readCell (.sgpr 0) != 0))
  have v1 : ∀ l, (issuePost s (.clearError :: writeSccW (s.readCell (.sgpr 0) != 0)) 1).readCell
      (.vgpr 0 l) = s.readCell (.vgpr 0 l) := fun l => lane_post 1 (nw_scc _ (by simp))
  generalize issuePost s (.clearError :: writeSccW (s.readCell (.sgpr 0) != 0)) 1 = s1
    at h1 p1 r1 c1 a1 v1
  -- s_cselect_b64 vcc, -1, 0
  have h2 := step_selVcc (code := after) r1
    (by rw [p1]; exact fetch_at b after 1 (by decide) hs) dec_a1
  have p2 := post_pc b (.clearError :: setVccRawW cfg (if s1.readScc then -1 else 0)) 1 p1
  have r2 := post_ready 1 (dataW_vcc (if s1.readScc then -1 else 0)) r1
  have m2 := vcc_post s1 (if s1.readScc then -1 else 0) 1
  have a2 := act_post (s := s1) 1 (dataW_vcc (if s1.readScc then -1 else 0))
  have v2 : ∀ l, (issuePost s1 (.clearError :: setVccRawW cfg (if s1.readScc then -1 else 0))
      1).readCell (.vgpr 0 l) = s1.readCell (.vgpr 0 l) := fun l =>
    lane_post 1 (nw_vcc _ (by simp) (by simp))
  generalize issuePost s1 (.clearError :: setVccRawW cfg (if s1.readScc then -1 else 0)) 1 = s2
    at h2 p2 r2 m2 a2 v2
  -- v_cndmask_b32_e32 v0, -1, v0, vcc
  have h3 := step_cndM1 (code := after) r2
    (by rw [p2]; exact fetch_at b after 2 (by decide) hs) dec_a2
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_next 1 p1 (by decide) hs h2
    (reach_next 2 p2 (by decide) hs h3 (reach_end (post_pc b _ 1 p2) hs))), fun l hl => ?_⟩
  rw [post_vgpr 0 _ _ 1 (by decide) hl, a2, a1, m2, c1, v2, v1]
  rfl

/-- The two lane results agree. -/
theorem res_eq (s : WaveState cfg) {l : Nat} (hl : l < 64) : resBefore s l = resAfter s l := by
  unfold resBefore resAfter
  split
  · cases h : s.readCell (.sgpr 0) == 0
    · have e : (s.readCell (.sgpr 0) != 0) = true := by rw [bne, h]; rfl
      simp only [e, ↓reduceIte, Bool.false_eq_true, neg_one_getLsbD hl, zero_or32]
    · have e : (s.readCell (.sgpr 0) != 0) = false := by rw [bne, h]; rfl
      simp only [e, ↓reduceIte, Bool.false_eq_true, neg_one_or, zero_getLsbD]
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

/-- **V5, PR #243196.** From every `Ready` state the before and after gfx950 windows both run
to their end without a model gap or an execution error, and agree on every lane of `v0`. -/
theorem equiv (b : BitVec 64) :
    Equiv (machine cfg) Ready (obs (lanes 0)) (region b before) (region b after) :=
  Equiv.of_alu (equivAt b b)

end RjIsa.Logic.Examples.V5.Pr243196
