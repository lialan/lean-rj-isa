-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.V5.Run

/-!
# V5: llvm/llvm-project#230701, `AND` of an any-extended SGPR boolean to `SELECT`

PR #230701 ("[AMDGPU] Fold `AND` of `ANY_EXTEND`ed SGPR booleans to `SELECT`", merged as
23f90e54e7088e333ebaa5f217b67b2c016904ab on c7886d5a6fa880331da06603cd4b4cbca48978d5).

Test: `llvm/test/CodeGen/AMDGPU/combine-and-sext-bool.ll`, function `and_anyext_bool`
(`%and = and (sext (icmp eq %x, 0)), (lshr %y, 31)`), whose CHECK lines after the PR are

    v_lshrrev_b32_e32 v1, 31, v1
    v_cmp_eq_u32_e32 vcc, 0, v0
    v_cndmask_b32_e32 v0, 0, v1, vcc

That test has a divergent condition (`v_cmp`), which gfx950 code cannot hand to the SALU
without a VALU-writes-VCC hazard the model does not cover. The windows below are reconstructed:
the same function with `%x` inreg (`and_anyext_bool_uniform_cond`, the shape of `or.ll`'s
`or_sext_bool_uniform_cond` from #243196), compiled for gfx950
(`llc -mtriple=amdgcn -mcpu=gfx950`) with llc built at the base commit (before) and at the merge
commit (after). Encodings are `llvm-mc -show-encoding` of that output.

    before: s_cmp_eq_u32 s0, 0          ; class 60
            s_cselect_b32 s0, 1, 0      ; class 137
            v_lshrrev_b32_e32 v0, 31, v0  ; class 566
            v_and_b32_e32 v0, s0, v0    ; class 569
    after:  s_cmp_eq_u32 s0, 0          ; class 60
            v_lshrrev_b32_e32 v0, 31, v0  ; class 566
            s_cselect_b64 vcc, -1, 0    ; class 138
            v_cndmask_b32_e32 v0, 0, v0, vcc  ; class 550

Live-out: every lane of `v0`. `s0` (before) and `VCC` (after) are temporaries; SCC is dead.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.V5.Pr230701

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Verify.V5
open RjIsa.Logic.WaveAlu RjIsa.Logic.Examples.V5

/-- The gfx950 code before the PR. -/
def before : Array (BitVec 32) := #[0xbf068000#32, 0x85008081#32, 0x2000009f#32, 0x26000000#32]

/-- The gfx950 code after the PR. -/
def after : Array (BitVec 32) := #[0xbf068000#32, 0x2000009f#32, 0x85ea80c1#32, 0x00000080#32]

theorem dec_b0 : Decode.decodeWindow (before.extract 0 before.size) = .ok (iCmpEq, 1) := by rfl
theorem dec_b1 : Decode.decodeWindow (before.extract 1 before.size) = .ok (iSel1, 1) := by rfl
theorem dec_b2 : Decode.decodeWindow (before.extract 2 before.size) = .ok (iLshr31, 1) := by rfl
theorem dec_b3 : Decode.decodeWindow (before.extract 3 before.size) = .ok (iAndS0, 1) := by rfl
theorem dec_a0 : Decode.decodeWindow (after.extract 0 after.size) = .ok (iCmpEq, 1) := by rfl
theorem dec_a1 : Decode.decodeWindow (after.extract 1 after.size) = .ok (iLshr31, 1) := by rfl
theorem dec_a2 : Decode.decodeWindow (after.extract 2 after.size) = .ok (iSelVcc, 1) := by rfl
theorem dec_a3 : Decode.decodeWindow (after.extract 3 after.size) = .ok (iCnd0, 1) := by rfl

/-- `v >> 31` (the shift amount masked to five bits). -/
abbrev shr31 (v : BitVec 32) : BitVec 32 := v >>> (31#32 &&& 31)

/-- Lane `l` of `v0` after the before code. -/
def resBefore (s : WaveState cfg) (l : Nat) : BitVec 32 :=
  if (act s).getLsbD l then
    (if s.readCell (.sgpr 0) == 0 then 1 else 0) &&& shr31 (s.readCell (.vgpr 0 l))
  else s.readCell (.vgpr 0 l)

/-- Lane `l` of `v0` after the after code. -/
def resAfter (s : WaveState cfg) (l : Nat) : BitVec 32 :=
  if (act s).getLsbD l then
    (if (if s.readCell (.sgpr 0) == 0 then (-1 : BitVec 64) else 0).getLsbD l then
      shr31 (s.readCell (.vgpr 0 l)) else 0)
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
  -- s_cselect_b32 s0, 1, 0
  have h2 := step_sel1 (code := before) r1
    (by rw [p1]; exact fetch_at b before 1 (by decide) hs) dec_b1
  have p2 := post_pc b (.clearError :: [.word (.sgpr 0) (if s1.readScc then 1 else 0)]) 1 p1
  have r2 := post_ready 1 (dataW_sgpr 0 (if s1.readScc then 1 else 0)) r1
  have g2 := sgpr_post s1 0 (by decide) (if s1.readScc then 1 else 0) 1
  have a2 := act_post (s := s1) 1 (dataW_sgpr 0 (if s1.readScc then 1 else 0))
  have v2 : ∀ l, (issuePost s1 (.clearError :: [.word (.sgpr 0) (if s1.readScc then 1 else 0)])
      1).readCell (.vgpr 0 l) = s1.readCell (.vgpr 0 l) := fun l =>
    lane_post 1 (nw_word _ (by simp))
  generalize issuePost s1 (.clearError :: [.word (.sgpr 0) (if s1.readScc then 1 else 0)]) 1 = s2
    at h2 p2 r2 g2 a2 v2
  -- v_lshrrev_b32_e32 v0, 31, v0
  have h3 := step_lshr31 (code := before) r2
    (by rw [p2]; exact fetch_at b before 2 (by decide) hs) dec_b2
  have p3 := post_pc b (.clearError :: vWrites 0 (act s2)
    (fun l => shr31 (s2.readCell (.vgpr 0 l))) (List.range 64)) 1 p2
  have r3 := post_ready 1 (dataW_vWrites 0 (act s2)
    (fun l => shr31 (s2.readCell (.vgpr 0 l))) (List.range 64)) r2
  have a3 := act_post (s := s2) 1 (dataW_vWrites 0 (act s2)
    (fun l => shr31 (s2.readCell (.vgpr 0 l))) (List.range 64))
  have g3 := sgpr_keep (s := s2) 1 (k := 0) (nw_vWrites (r := 0) (act s2)
    (fun l => shr31 (s2.readCell (.vgpr 0 l))) (List.range 64) (fun _ => by simp))
  have v3 : ∀ l < 64, (issuePost s2 (.clearError :: vWrites 0 (act s2)
      (fun l => shr31 (s2.readCell (.vgpr 0 l))) (List.range 64)) 1).readCell (.vgpr 0 l) =
      if (act s2).getLsbD l then shr31 (s2.readCell (.vgpr 0 l)) else s2.readCell (.vgpr 0 l) :=
    fun l hl => post_vgpr 0 _ _ 1 (by decide) hl
  generalize issuePost s2 (.clearError :: vWrites 0 (act s2)
    (fun l => shr31 (s2.readCell (.vgpr 0 l))) (List.range 64)) 1 = s3 at h3 p3 r3 a3 g3 v3
  -- v_and_b32_e32 v0, s0, v0
  have h4 := step_andS0 (code := before) r3
    (by rw [p3]; exact fetch_at b before 3 (by decide) hs) dec_b3
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_next 1 p1 (by decide) hs h2
    (reach_next 2 p2 (by decide) hs h3 (reach_next 3 p3 (by decide) hs h4
      (reach_end (post_pc b _ 1 p3) hs)))), fun l hl => ?_⟩
  rw [post_vgpr 0 _ _ 1 (by decide) hl, v3 l hl, g3, a3, a2, a1, g2, c1, v2, v1]
  unfold resBefore
  cases (act s).getLsbD l <;> rfl

theorem run_after {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b after).sys (aluMachine cfg)) ((region b after).exitTest (aluMachine cfg))
      s (.exit t) ∧ ∀ l < 64, t.readCell (.vgpr 0 l) = resAfter s l := by
  have hs : after.size < 2 ^ 32 := by decide
  -- s_cmp_eq_u32 s0, 0
  have h1 := step_cmpEq (code := after) hr
    (by rw [hpc]; exact fetch_at b after 0 (by decide) hs) dec_a0
  have p1 := post_pc b (.clearError :: writeSccW (s.readCell (.sgpr 0) == 0)) 1 hpc
  have r1 := post_ready 1 (dataW_scc (s.readCell (.sgpr 0) == 0)) hr
  have c1 := scc_post s (s.readCell (.sgpr 0) == 0) 1
  have a1 := act_post (s := s) 1 (dataW_scc (s.readCell (.sgpr 0) == 0))
  have v1 : ∀ l, (issuePost s (.clearError :: writeSccW (s.readCell (.sgpr 0) == 0)) 1).readCell
      (.vgpr 0 l) = s.readCell (.vgpr 0 l) := fun l => lane_post 1 (nw_scc _ (by simp))
  generalize issuePost s (.clearError :: writeSccW (s.readCell (.sgpr 0) == 0)) 1 = s1
    at h1 p1 r1 c1 a1 v1
  -- v_lshrrev_b32_e32 v0, 31, v0
  have h2 := step_lshr31 (code := after) r1
    (by rw [p1]; exact fetch_at b after 1 (by decide) hs) dec_a1
  have p2 := post_pc b (.clearError :: vWrites 0 (act s1)
    (fun l => shr31 (s1.readCell (.vgpr 0 l))) (List.range 64)) 1 p1
  have r2 := post_ready 1 (dataW_vWrites 0 (act s1)
    (fun l => shr31 (s1.readCell (.vgpr 0 l))) (List.range 64)) r1
  have a2 := act_post (s := s1) 1 (dataW_vWrites 0 (act s1)
    (fun l => shr31 (s1.readCell (.vgpr 0 l))) (List.range 64))
  have c2 := scc_keep (s := s1) 1 (nw_vWrites (r := 0) (act s1)
    (fun l => shr31 (s1.readCell (.vgpr 0 l))) (List.range 64) (fun _ => by simp))
  have v2 : ∀ l < 64, (issuePost s1 (.clearError :: vWrites 0 (act s1)
      (fun l => shr31 (s1.readCell (.vgpr 0 l))) (List.range 64)) 1).readCell (.vgpr 0 l) =
      if (act s1).getLsbD l then shr31 (s1.readCell (.vgpr 0 l)) else s1.readCell (.vgpr 0 l) :=
    fun l hl => post_vgpr 0 _ _ 1 (by decide) hl
  generalize issuePost s1 (.clearError :: vWrites 0 (act s1)
    (fun l => shr31 (s1.readCell (.vgpr 0 l))) (List.range 64)) 1 = s2 at h2 p2 r2 a2 c2 v2
  -- s_cselect_b64 vcc, -1, 0
  have h3 := step_selVcc (code := after) r2
    (by rw [p2]; exact fetch_at b after 2 (by decide) hs) dec_a2
  have p3 := post_pc b (.clearError :: setVccRawW cfg (if s2.readScc then -1 else 0)) 1 p2
  have r3 := post_ready 1 (dataW_vcc (if s2.readScc then -1 else 0)) r2
  have m3 := vcc_post s2 (if s2.readScc then -1 else 0) 1
  have a3 := act_post (s := s2) 1 (dataW_vcc (if s2.readScc then -1 else 0))
  have v3 : ∀ l, (issuePost s2 (.clearError :: setVccRawW cfg (if s2.readScc then -1 else 0))
      1).readCell (.vgpr 0 l) = s2.readCell (.vgpr 0 l) := fun l =>
    lane_post 1 (nw_vcc _ (by simp) (by simp))
  generalize issuePost s2 (.clearError :: setVccRawW cfg (if s2.readScc then -1 else 0)) 1 = s3
    at h3 p3 r3 m3 a3 v3
  -- v_cndmask_b32_e32 v0, 0, v0, vcc
  have h4 := step_cnd0 (code := after) r3
    (by rw [p3]; exact fetch_at b after 3 (by decide) hs) dec_a3
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_next 1 p1 (by decide) hs h2
    (reach_next 2 p2 (by decide) hs h3 (reach_next 3 p3 (by decide) hs h4
      (reach_end (post_pc b _ 1 p3) hs)))), fun l hl => ?_⟩
  rw [post_vgpr 0 _ _ 1 (by decide) hl, m3, v3, a3, v2 l hl, a2, a1, c2, c1, v1]
  unfold resAfter
  cases (act s).getLsbD l <;> rfl

/-- `1 & (v >> 31) = v >> 31`. -/
theorem one_and_shr31 (v : BitVec 32) : (1 : BitVec 32) &&& shr31 v = shr31 v := by
  have e : shr31 v = v >>> 31 := by
    simp only [shr31, BitVec.ushiftRight_eq']
    rfl
  rw [e]
  ext i hi
  rw [BitVec.getElem_and, BitVec.getElem_ushiftRight]
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp
  · have h1 : (1 : BitVec 32)[i] = false := by
      rw [show (1 : BitVec 32) = 1#32 from rfl, BitVec.getElem_one]
      simp only [decide_eq_false_iff_not]
      omega
    have h2 : v.getLsbD (31 + i) = false := BitVec.getLsbD_of_ge v _ (by omega)
    rw [h1, h2, Bool.false_and]

/-- The two lane results agree. -/
theorem res_eq (s : WaveState cfg) {l : Nat} (hl : l < 64) : resBefore s l = resAfter s l := by
  unfold resBefore resAfter
  split
  · cases h : s.readCell (.sgpr 0) == 0
    · simp only [↓reduceIte, Bool.false_eq_true, zero_getLsbD, zero_and32]
    · simp only [↓reduceIte, neg_one_getLsbD hl, one_and_shr31]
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

/-- **V5, PR #230701.** From every `Ready` state the before and after gfx950 windows both run
to their end without a model gap or an execution error, and agree on every lane of `v0`. -/
theorem equiv (b : BitVec 64) :
    Equiv (machine cfg) Ready (obs (lanes 0)) (region b before) (region b after) :=
  Equiv.of_alu (equivAt b b)

end RjIsa.Logic.Examples.V5.Pr230701
