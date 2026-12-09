-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Adapt
import RjIsa.Logic.Export.Gen.Pr230701_and_anyext_bool_uniform_cond
import RjIsa.Logic.Examples.V5.Pr230701

/-!
# Exported goal: PR #230701 `and_anyext_bool_uniform_cond`, proved directly

The exported region pair (`RjIsa.Logic.Export.Gen.Pr230701_and_anyext_bool_uniform_cond`) is the
`RjIsa.Logic.Examples.V5.Pr230701` window without its first instruction: rj_isa_diff's region
starts after the common `s_cmp_eq_u32 s0, 0`, so SCC is an input. No V5 theorem states this
window; `equivAt` below proves it with the V5 step equations (the runs of `Pr230701` from the
second instruction on), and `goal_of_v5` gives the exported goal.

    old: s_cselect_b32 s0, 1, 0; v_lshrrev_b32_e32 v0, 31, v0; v_and_b32_e32 v0, s0, v0
    new: v_lshrrev_b32_e32 v0, 31, v0; s_cselect_b64 vcc, -1, 0; v_cndmask_b32_e32 v0, 0, v0, vcc
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Export.Proofs.Pr230701_and_anyext_bool_uniform_cond

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Logic.WaveAlu
open RjIsa.Logic.Export RjIsa.Logic.Examples.V5
open RjIsa.Verify.V5 (vWrites)
open RjIsa.Logic.Examples.V5.Pr230701 (shr31 one_and_shr31)
open RjIsa.Logic.Export.Gen.Pr230701_and_anyext_bool_uniform_cond

theorem dec_o0 : Decode.decodeWindow (oldCode.extract 0 oldCode.size) = .ok (iSel1, 1) := by rfl
theorem dec_o1 : Decode.decodeWindow (oldCode.extract 1 oldCode.size) = .ok (iLshr31, 1) := by
  rfl
theorem dec_o2 : Decode.decodeWindow (oldCode.extract 2 oldCode.size) = .ok (iAndS0, 1) := by
  rfl
theorem dec_n0 : Decode.decodeWindow (newCode.extract 0 newCode.size) = .ok (iLshr31, 1) := by
  rfl
theorem dec_n1 : Decode.decodeWindow (newCode.extract 1 newCode.size) = .ok (iSelVcc, 1) := by
  rfl
theorem dec_n2 : Decode.decodeWindow (newCode.extract 2 newCode.size) = .ok (iCnd0, 1) := by rfl

/-- Lane `l` of `v0` after the old code. -/
def resOld (s : WaveState cfg) (l : Nat) : BitVec 32 :=
  if (act s).getLsbD l then (if s.readScc then 1 else 0) &&& shr31 (s.readCell (.vgpr 0 l))
  else s.readCell (.vgpr 0 l)

/-- Lane `l` of `v0` after the new code. -/
def resNew (s : WaveState cfg) (l : Nat) : BitVec 32 :=
  if (act s).getLsbD l then
    (if (if s.readScc then (-1 : BitVec 64) else 0).getLsbD l then
      shr31 (s.readCell (.vgpr 0 l)) else 0)
  else s.readCell (.vgpr 0 l)

theorem run_old {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b oldCode).sys (aluMachine cfg))
      ((region b oldCode).exitTest (aluMachine cfg))
      s (.exit t) ∧ ∀ l < 64, t.readCell (.vgpr 0 l) = resOld s l := by
  have hs : oldCode.size < 2 ^ 32 := by decide
  -- s_cselect_b32 s0, 1, 0
  have h1 := step_sel1 (code := oldCode) hr
    (by rw [hpc]; exact fetch_at b oldCode 0 (by decide) hs) dec_o0
  have p1 := post_pc b (.clearError :: [.word (.sgpr 0) (if s.readScc then 1 else 0)]) 1 hpc
  have r1 := post_ready 1 (dataW_sgpr 0 (if s.readScc then 1 else 0)) hr
  have g1 := sgpr_post s 0 (by decide) (if s.readScc then 1 else 0) 1
  have a1 := act_post (s := s) 1 (dataW_sgpr 0 (if s.readScc then 1 else 0))
  have v1 : ∀ l, (issuePost s (.clearError :: [.word (.sgpr 0) (if s.readScc then 1 else 0)])
      1).readCell (.vgpr 0 l) = s.readCell (.vgpr 0 l) := fun l =>
    lane_post 1 (nw_word _ (by simp))
  generalize issuePost s (.clearError :: [.word (.sgpr 0) (if s.readScc then 1 else 0)]) 1 = s1
    at h1 p1 r1 g1 a1 v1
  -- v_lshrrev_b32_e32 v0, 31, v0
  have h2 := step_lshr31 (code := oldCode) r1
    (by rw [p1]; exact fetch_at b oldCode 1 (by decide) hs) dec_o1
  have p2 := post_pc b (.clearError :: vWrites 0 (act s1)
    (fun l => shr31 (s1.readCell (.vgpr 0 l))) (List.range 64)) 1 p1
  have r2 := post_ready 1 (dataW_vWrites 0 (act s1)
    (fun l => shr31 (s1.readCell (.vgpr 0 l))) (List.range 64)) r1
  have a2 := act_post (s := s1) 1 (dataW_vWrites 0 (act s1)
    (fun l => shr31 (s1.readCell (.vgpr 0 l))) (List.range 64))
  have g2 := sgpr_keep (s := s1) 1 (k := 0) (nw_vWrites (r := 0) (act s1)
    (fun l => shr31 (s1.readCell (.vgpr 0 l))) (List.range 64) (fun _ => by simp))
  have v2 : ∀ l < 64, (issuePost s1 (.clearError :: vWrites 0 (act s1)
      (fun l => shr31 (s1.readCell (.vgpr 0 l))) (List.range 64)) 1).readCell (.vgpr 0 l) =
      if (act s1).getLsbD l then shr31 (s1.readCell (.vgpr 0 l)) else s1.readCell (.vgpr 0 l) :=
    fun l hl => post_vgpr 0 _ _ 1 (by decide) hl
  generalize issuePost s1 (.clearError :: vWrites 0 (act s1)
    (fun l => shr31 (s1.readCell (.vgpr 0 l))) (List.range 64)) 1 = s2 at h2 p2 r2 a2 g2 v2
  -- v_and_b32_e32 v0, s0, v0
  have h3 := step_andS0 (code := oldCode) r2
    (by rw [p2]; exact fetch_at b oldCode 2 (by decide) hs) dec_o2
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_next 1 p1 (by decide) hs h2
    (reach_next 2 p2 (by decide) hs h3 (reach_end (post_pc b _ 1 p2) hs))), fun l hl => ?_⟩
  rw [post_vgpr 0 _ _ 1 (by decide) hl, v2 l hl, g2, a2, a1, g1, v1]
  unfold resOld
  cases (act s).getLsbD l <;> rfl

theorem run_new {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b newCode).sys (aluMachine cfg))
      ((region b newCode).exitTest (aluMachine cfg))
      s (.exit t) ∧ ∀ l < 64, t.readCell (.vgpr 0 l) = resNew s l := by
  have hs : newCode.size < 2 ^ 32 := by decide
  -- v_lshrrev_b32_e32 v0, 31, v0
  have h1 := step_lshr31 (code := newCode) hr
    (by rw [hpc]; exact fetch_at b newCode 0 (by decide) hs) dec_n0
  have p1 := post_pc b (.clearError :: vWrites 0 (act s)
    (fun l => shr31 (s.readCell (.vgpr 0 l))) (List.range 64)) 1 hpc
  have r1 := post_ready 1 (dataW_vWrites 0 (act s)
    (fun l => shr31 (s.readCell (.vgpr 0 l))) (List.range 64)) hr
  have a1 := act_post (s := s) 1 (dataW_vWrites 0 (act s)
    (fun l => shr31 (s.readCell (.vgpr 0 l))) (List.range 64))
  have c1 := scc_keep (s := s) 1 (nw_vWrites (r := 0) (act s)
    (fun l => shr31 (s.readCell (.vgpr 0 l))) (List.range 64) (fun _ => by simp))
  have v1 : ∀ l < 64, (issuePost s (.clearError :: vWrites 0 (act s)
      (fun l => shr31 (s.readCell (.vgpr 0 l))) (List.range 64)) 1).readCell (.vgpr 0 l) =
      if (act s).getLsbD l then shr31 (s.readCell (.vgpr 0 l)) else s.readCell (.vgpr 0 l) :=
    fun l hl => post_vgpr 0 _ _ 1 (by decide) hl
  generalize issuePost s (.clearError :: vWrites 0 (act s)
    (fun l => shr31 (s.readCell (.vgpr 0 l))) (List.range 64)) 1 = s1 at h1 p1 r1 a1 c1 v1
  -- s_cselect_b64 vcc, -1, 0
  have h2 := step_selVcc (code := newCode) r1
    (by rw [p1]; exact fetch_at b newCode 1 (by decide) hs) dec_n1
  have p2 := post_pc b (.clearError :: setVccRawW cfg (if s1.readScc then -1 else 0)) 1 p1
  have r2 := post_ready 1 (dataW_vcc (if s1.readScc then -1 else 0)) r1
  have m2 := vcc_post s1 (if s1.readScc then -1 else 0) 1
  have a2 := act_post (s := s1) 1 (dataW_vcc (if s1.readScc then -1 else 0))
  have v2 : ∀ l, (issuePost s1 (.clearError :: setVccRawW cfg (if s1.readScc then -1 else 0))
      1).readCell (.vgpr 0 l) = s1.readCell (.vgpr 0 l) := fun l =>
    lane_post 1 (nw_vcc _ (by simp) (by simp))
  generalize issuePost s1 (.clearError :: setVccRawW cfg (if s1.readScc then -1 else 0)) 1 = s2
    at h2 p2 r2 m2 a2 v2
  -- v_cndmask_b32_e32 v0, 0, v0, vcc
  have h3 := step_cnd0 (code := newCode) r2
    (by rw [p2]; exact fetch_at b newCode 2 (by decide) hs) dec_n2
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_next 1 p1 (by decide) hs h2
    (reach_next 2 p2 (by decide) hs h3 (reach_end (post_pc b _ 1 p2) hs))), fun l hl => ?_⟩
  rw [post_vgpr 0 _ _ 1 (by decide) hl, m2, v2, a2, v1 l hl, a1, c1]
  unfold resNew
  cases (act s).getLsbD l <;> rfl

theorem res_eq (s : WaveState cfg) {l : Nat} (hl : l < 64) : resOld s l = resNew s l := by
  unfold resOld resNew
  split
  · cases h : s.readScc
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_getLsbD, zero_and32]
    · simp only [↓reduceIte, neg_one_getLsbD hl, one_and_shr31]
  · rfl

/-- The exported window as a V5-style equivalence: every lane of `v0` agrees from every `Ready`
state, on the plain ALU issue step. -/
theorem equivAt (b₁ b₂ : BitVec 64) :
    Equiv (aluMachine cfg) Ready (obs (lanes 0)) (region b₁ oldCode) (region b₂ newCode) := by
  refine equiv_of_runs b₁ b₂ oldCode newCode (lanes 0) fun s hr => ?_
  obtain ⟨t₁, h₁, e₁⟩ := run_old (b := b₁) (s := (region b₁ oldCode).init (aluMachine cfg) s)
    (ready_init hr) (init_pc b₁ oldCode s)
  obtain ⟨t₂, h₂, e₂⟩ := run_new (b := b₂) (s := (region b₂ newCode).init (aluMachine cfg) s)
    (ready_init hr) (init_pc b₂ newCode s)
  refine ⟨t₁, t₂, h₁, h₂, fun x hx => ?_⟩
  obtain ⟨l, hl, rfl⟩ := mem_lanes hx
  rw [e₁ l hl, e₂ l hl]
  exact res_eq _ hl

/-- The footprint of both sides: the PC, VCC, `s0` and `v0`. -/
def fp : Footprint
  | .pcLo | .pcHi | .vccLo | .vccHi => true
  | .sgpr i => i == 0
  | .vgpr r _ => r == 0
  | _ => false

theorem progOld : Prog oldBase oldCode fp [(0, 1), (1, 1), (2, 1)] where
  steps := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> intro s hr hpc
    · exact ⟨_, dataW_sgpr 0 _, fun x hx => nw_word _ (ne_of_footprint hx rfl),
        step_sel1 hr (by rw [hpc]; exact fetch_at _ oldCode 0 (by decide) (by decide)) dec_o0⟩
    · exact ⟨_, dataW_vWrites 0 _ _ _, fun x hx => nw_vWrites _ _ _ fun _ =>
        ne_of_footprint hx rfl,
        step_lshr31 hr (by rw [hpc]; exact fetch_at _ oldCode 1 (by decide) (by decide)) dec_o1⟩
    · exact ⟨_, dataW_vWrites 0 _ _ _, fun x hx => nw_vWrites _ _ _ fun _ =>
        ne_of_footprint hx rfl,
        step_andS0 hr (by rw [hpc]; exact fetch_at _ oldCode 2 (by decide) (by decide)) dec_o2⟩
  next := by decide
  start := by decide
  size := by decide
  pc := ⟨rfl, rfl⟩

theorem progNew : Prog newBase newCode fp [(0, 1), (1, 1), (2, 1)] where
  steps := by
    intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> intro s hr hpc
    · exact ⟨_, dataW_vWrites 0 _ _ _, fun x hx => nw_vWrites _ _ _ fun _ =>
        ne_of_footprint hx rfl,
        step_lshr31 hr (by rw [hpc]; exact fetch_at _ newCode 0 (by decide) (by decide)) dec_n0⟩
    · exact ⟨_, dataW_vcc _, fun x hx => nw_vcc _ (ne_of_footprint hx rfl)
        (ne_of_footprint hx rfl),
        step_selVcc hr (by rw [hpc]; exact fetch_at _ newCode 1 (by decide) (by decide)) dec_n1⟩
    · exact ⟨_, dataW_vWrites 0 _ _ _, fun x hx => nw_vWrites _ _ _ fun _ =>
        ne_of_footprint hx rfl,
        step_cnd0 hr (by rw [hpc]; exact fetch_at _ newCode 2 (by decide) (by decide)) dec_n2⟩
  next := by decide
  start := by decide
  size := by decide
  pc := ⟨rfl, rfl⟩

/-- **The exported goal holds.** -/
theorem goal_holds : goal :=
  goal_of_v5 (equivAt oldBase newBase) rfl rfl (by decide) (by decide) (lanes_cover 0) progOld
    progNew (by decide)

end RjIsa.Logic.Export.Proofs.Pr230701_and_anyext_bool_uniform_cond
