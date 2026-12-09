-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.V5.Run

/-!
# V5: llvm/llvm-project#241946, conditional increments into carry ops

PR #241946 ("[AMDGPU] Fold conditional increments and decrements into carry ops", open; head
80af25b6f55170c0352ac904f0d12074f4ceb2fa on base a22c93a4fac0ed974414b36bfa9da04ac44eed87,
the base the llc pair was built at).

Test: `llvm/test/CodeGen/AMDGPU/combine-carry-into-uadde-usube.ll`, function
`s_select_inc_icmp` (`select (icmp uge %a, %b), %x + 1, %x`, all inreg), added by the PR. Its
RUN lines are GFX9 and GFX12; the GFX9-SDAG CHECK lines are

    s_cmp_ge_u32 s16, s17
    s_addc_u32 s4, s18, 0
    v_mov_b32_e32 v0, s4

The windows below are that function compiled for gfx950 (`llc -mtriple=amdgcn -mcpu=gfx950`)
with llc built at the PR's base (before) and head (after); on gfx950 the arguments arrive in
`s0`-`s2`. Encodings are `llvm-mc -show-encoding` of that output.

    before: s_add_i32 s3, s2, 1         ; class 129
            s_cmp_ge_u32 s0, s1         ; class 63
            s_cselect_b32 s0, s3, s2    ; class 137
            v_mov_b32_e32 v0, s0        ; class 265
    after:  s_cmp_ge_u32 s0, s1         ; class 63
            s_addc_u32 s0, s2, 0        ; class 131
            v_mov_b32_e32 v0, s0        ; class 265

Live-out: `s0` and every lane of `v0` (`v0` is the return value; `s0` is kept to show the
scalar results agree too). `s3` is a temporary only the before code writes; SCC differs (the
compare result before, the carry-out after) and is dead at the `s_setpc_b64`.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.V5.Pr241946

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Verify.V5
open RjIsa.Logic.WaveAlu RjIsa.Logic.Examples.V5

/-- The gfx950 code before the PR. -/
def before : Array (BitVec 32) := #[0x81038102#32, 0xbf090100#32, 0x85000203#32, 0x7e000200#32]

/-- The gfx950 code after the PR. -/
def after : Array (BitVec 32) := #[0xbf090100#32, 0x82008002#32, 0x7e000200#32]

theorem dec_b0 : Decode.decodeWindow (before.extract 0 before.size) = .ok (iAddI, 1) := by rfl
theorem dec_b1 : Decode.decodeWindow (before.extract 1 before.size) = .ok (iCmpGe, 1) := by rfl
theorem dec_b2 : Decode.decodeWindow (before.extract 2 before.size) = .ok (iSelS3S2, 1) := by rfl
theorem dec_b3 : Decode.decodeWindow (before.extract 3 before.size) = .ok (Pilot.iMov, 1) := by
  rfl
theorem dec_a0 : Decode.decodeWindow (after.extract 0 after.size) = .ok (iCmpGe, 1) := by rfl
theorem dec_a1 : Decode.decodeWindow (after.extract 1 after.size) = .ok (iAddc, 1) := by rfl
theorem dec_a2 : Decode.decodeWindow (after.extract 2 after.size) = .ok (Pilot.iMov, 1) := by
  rfl

/-- `s0 >= s1` (unsigned). -/
abbrev ge (s : WaveState cfg) : Bool := !(decide (s.readCell (.sgpr 0) < s.readCell (.sgpr 1)))

/-- `s0` after the before code. -/
def sBefore (s : WaveState cfg) : BitVec 32 :=
  if ge s then s.readCell (.sgpr 2) + 1 else s.readCell (.sgpr 2)

/-- `s0` after the after code. -/
def sAfter (s : WaveState cfg) : BitVec 32 :=
  s.readCell (.sgpr 2) + 0 + (if ge s then 1 else 0)

/-- Lane `l` of `v0` after a `v_mov_b32 v0, s0` that moved `x`. -/
def lane (x : BitVec 32) (s : WaveState cfg) (l : Nat) : BitVec 32 :=
  if (act s).getLsbD l then x else s.readCell (.vgpr 0 l)

theorem run_before {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b before).sys (aluMachine cfg))
      ((region b before).exitTest (aluMachine cfg))
      s (.exit t) ∧ t.readCell (.sgpr 0) = sBefore s ∧
      ∀ l < 64, t.readCell (.vgpr 0 l) = lane (sBefore s) s l := by
  have hs : before.size < 2 ^ 32 := by decide
  -- s_add_i32 s3, s2, 1
  have h1 := step_addI (code := before) hr
    (by rw [hpc]; exact fetch_at b before 0 (by decide) hs) dec_b0
  have w1 := DataW.append (dataW_sgpr 3 (s.readCell (.sgpr 2) + 1))
    (dataW_scc ((RjArith.Scalar.addCoI32 (s.readCell (.sgpr 2)) 1).2 != 0#32))
  have n1 : ∀ x : Cell, x ≠ .sgpr 3 → x ≠ .status →
      Loc.cell x ∉ writeSet ([.word (.sgpr 3) (s.readCell (.sgpr 2) + 1)] ++
        writeSccW ((RjArith.Scalar.addCoI32 (s.readCell (.sgpr 2)) 1).2 != 0#32)) :=
    fun _ h h' => nw_append (nw_word _ h) (nw_scc _ h')
  have p1 := post_pc b (.clearError :: ([.word (.sgpr 3) (s.readCell (.sgpr 2) + 1)] ++
    writeSccW ((RjArith.Scalar.addCoI32 (s.readCell (.sgpr 2)) 1).2 != 0#32))) 1 hpc
  have r1 := post_ready 1 w1 hr
  have a1 := act_post (s := s) 1 w1
  have g1 := sgpr_post_scc s 3 (by decide) (s.readCell (.sgpr 2) + 1)
    ((RjArith.Scalar.addCoI32 (s.readCell (.sgpr 2)) 1).2 != 0#32) 1
  have k1_0 := sgpr_keep (s := s) 1 (n1 (.sgpr 0) (by simp) (by simp))
  have k1_1 := sgpr_keep (s := s) 1 (n1 (.sgpr 1) (by simp) (by simp))
  have k1_2 := sgpr_keep (s := s) 1 (n1 (.sgpr 2) (by simp) (by simp))
  have v1 : ∀ l, _ := fun l => lane_post (s := s) 1 (n1 (.vgpr 0 l) (by simp) (by simp))
  generalize issuePost s (.clearError :: ([.word (.sgpr 3) (s.readCell (.sgpr 2) + 1)] ++
    writeSccW ((RjArith.Scalar.addCoI32 (s.readCell (.sgpr 2)) 1).2 != 0#32))) 1 = s1
    at h1 p1 r1 a1 g1 k1_0 k1_1 k1_2 v1
  -- s_cmp_ge_u32 s0, s1
  have h2 := step_cmpGe (code := before) r1
    (by rw [p1]; exact fetch_at b before 1 (by decide) hs) dec_b1
  have p2 := post_pc b (.clearError :: writeSccW (ge s1)) 1 p1
  have r2 := post_ready 1 (dataW_scc (ge s1)) r1
  have a2 := act_post (s := s1) 1 (dataW_scc (ge s1))
  have c2 := scc_post s1 (ge s1) 1
  have k2_2 := sgpr_keep (s := s1) 1 (k := 2) (nw_scc (ge s1) (by simp))
  have k2_3 := sgpr_keep (s := s1) 1 (k := 3) (nw_scc (ge s1) (by simp))
  have v2 : ∀ l, _ := fun l => lane_post (s := s1) 1 (r := 0) (l := l) (nw_scc (ge s1) (by simp))
  generalize issuePost s1 (.clearError :: writeSccW (ge s1)) 1 = s2
    at h2 p2 r2 a2 c2 k2_2 k2_3 v2
  -- s_cselect_b32 s0, s3, s2
  have h3 := step_selS3S2 (code := before) r2
    (by rw [p2]; exact fetch_at b before 2 (by decide) hs) dec_b2
  have p3 := post_pc b (.clearError :: [.word (.sgpr 0)
    (if s2.readScc then s2.readCell (.sgpr 3) else s2.readCell (.sgpr 2))]) 1 p2
  have r3 := post_ready 1 (dataW_sgpr 0
    (if s2.readScc then s2.readCell (.sgpr 3) else s2.readCell (.sgpr 2))) r2
  have a3 := act_post (s := s2) 1 (dataW_sgpr 0
    (if s2.readScc then s2.readCell (.sgpr 3) else s2.readCell (.sgpr 2)))
  have g3 := sgpr_post s2 0 (by decide)
    (if s2.readScc then s2.readCell (.sgpr 3) else s2.readCell (.sgpr 2)) 1
  have v3 : ∀ l, _ := fun l => lane_post (s := s2) 1 (r := 0) (l := l)
    (nw_word (y := .sgpr 0) (if s2.readScc then s2.readCell (.sgpr 3) else s2.readCell (.sgpr 2))
      (by simp))
  generalize issuePost s2 (.clearError :: [.word (.sgpr 0)
    (if s2.readScc then s2.readCell (.sgpr 3) else s2.readCell (.sgpr 2))]) 1 = s3
    at h3 p3 r3 a3 g3 v3
  -- v_mov_b32_e32 v0, s0
  have h4 := step_movS0 (code := before) r3
    (by rw [p3]; exact fetch_at b before 3 (by decide) hs) dec_b3
  have g4 := sgpr_keep (s := s3) 1 (k := 0) (nw_vWrites (r := 0) (act s3)
    (fun _ => s3.readCell (.sgpr 0)) (List.range 64) (fun _ => by simp))
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_next 1 p1 (by decide) hs h2
    (reach_next 2 p2 (by decide) hs h3 (reach_next 3 p3 (by decide) hs h4
      (reach_end (post_pc b _ 1 p3) hs)))), ?_, fun l hl => ?_⟩
  · rw [g4, g3, c2, k2_2, k2_3, g1]
    unfold ge
    rw [k1_0, k1_1, k1_2]
    rfl
  · rw [post_vgpr 0 _ _ 1 (by decide) hl, a3, a2, a1, v3, v2, v1, g3, c2, k2_2, k2_3, g1]
    unfold ge
    rw [k1_0, k1_1, k1_2]
    rfl

theorem run_after {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b after).sys (aluMachine cfg)) ((region b after).exitTest (aluMachine cfg))
      s (.exit t) ∧ t.readCell (.sgpr 0) = sAfter s ∧
      ∀ l < 64, t.readCell (.vgpr 0 l) = lane (sAfter s) s l := by
  have hs : after.size < 2 ^ 32 := by decide
  -- s_cmp_ge_u32 s0, s1
  have h1 := step_cmpGe (code := after) hr
    (by rw [hpc]; exact fetch_at b after 0 (by decide) hs) dec_a0
  have p1 := post_pc b (.clearError :: writeSccW (ge s)) 1 hpc
  have r1 := post_ready 1 (dataW_scc (ge s)) hr
  have a1 := act_post (s := s) 1 (dataW_scc (ge s))
  have c1 := scc_post s (ge s) 1
  have k1_2 := sgpr_keep (s := s) 1 (k := 2) (nw_scc (ge s) (by simp))
  have v1 : ∀ l, _ := fun l => lane_post (s := s) 1 (r := 0) (l := l) (nw_scc (ge s) (by simp))
  generalize issuePost s (.clearError :: writeSccW (ge s)) 1 = s1 at h1 p1 r1 a1 c1 k1_2 v1
  -- s_addc_u32 s0, s2, 0
  have h2 := step_addc (code := after) r1
    (by rw [p1]; exact fetch_at b after 1 (by decide) hs) dec_a1
  have w2 := DataW.append
    (dataW_sgpr 0 (s1.readCell (.sgpr 2) + 0 + (if s1.readScc then 1 else 0)))
    (dataW_scc (decide ((s1.readCell (.sgpr 2)).toNat + (0 : BitVec 32).toNat +
      s1.readScc.toNat ≥ 2 ^ 32)))
  have p2 := post_pc b (.clearError ::
    ([.word (.sgpr 0) (s1.readCell (.sgpr 2) + 0 + (if s1.readScc then 1 else 0))] ++
      writeSccW (decide ((s1.readCell (.sgpr 2)).toNat + (0 : BitVec 32).toNat +
        s1.readScc.toNat ≥ 2 ^ 32)))) 1 p1
  have r2 := post_ready 1 w2 r1
  have a2 := act_post (s := s1) 1 w2
  have g2 := sgpr_post_scc s1 0 (by decide)
    (s1.readCell (.sgpr 2) + 0 + (if s1.readScc then 1 else 0))
    (decide ((s1.readCell (.sgpr 2)).toNat + (0 : BitVec 32).toNat +
      s1.readScc.toNat ≥ 2 ^ 32)) 1
  have v2 : ∀ l, _ := fun l => lane_post (s := s1) 1 (r := 0) (l := l)
    (nw_append (nw_word (y := .sgpr 0)
      (s1.readCell (.sgpr 2) + 0 + (if s1.readScc then 1 else 0)) (by simp))
      (nw_scc (decide ((s1.readCell (.sgpr 2)).toNat + (0 : BitVec 32).toNat +
        s1.readScc.toNat ≥ 2 ^ 32)) (by simp)))
  generalize issuePost s1 (.clearError ::
    ([.word (.sgpr 0) (s1.readCell (.sgpr 2) + 0 + (if s1.readScc then 1 else 0))] ++
      writeSccW (decide ((s1.readCell (.sgpr 2)).toNat + (0 : BitVec 32).toNat +
        s1.readScc.toNat ≥ 2 ^ 32)))) 1 = s2 at h2 p2 r2 a2 g2 v2
  -- v_mov_b32_e32 v0, s0
  have h3 := step_movS0 (code := after) r2
    (by rw [p2]; exact fetch_at b after 2 (by decide) hs) dec_a2
  have g3 := sgpr_keep (s := s2) 1 (k := 0) (nw_vWrites (r := 0) (act s2)
    (fun _ => s2.readCell (.sgpr 0)) (List.range 64) (fun _ => by simp))
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_next 1 p1 (by decide) hs h2
    (reach_next 2 p2 (by decide) hs h3 (reach_end (post_pc b _ 1 p2) hs))), ?_, fun l hl => ?_⟩
  · rw [g3, g2, c1, k1_2]
    rfl
  · rw [post_vgpr 0 _ _ 1 (by decide) hl, a2, a1, v2, v1, g2, c1, k1_2]
    rfl

theorem add_zero32 (x : BitVec 32) : x + 0 = x := BitVec.add_zero x

/-- `s2 + 0 + carry` is the before code's select. -/
theorem s_eq (s : WaveState cfg) : sBefore s = sAfter s := by
  unfold sBefore sAfter
  cases ge s
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero32]
  · simp only [↓reduceIte, add_zero32]

/-- `equiv` with the two windows at bases `b₁` and `b₂`, on the plain ALU issue machine.
`RjIsa.Logic.Examples.Machine.V5` lifts it to the wave machine. -/
theorem equivAt (b₁ b₂ : BitVec 64) :
    Equiv (aluMachine cfg) Ready (obs (.sgpr 0 :: lanes 0)) (region b₁ before)
      (region b₂ after) := by
  refine equiv_of_runs b₁ b₂ before after _ fun s hr => ?_
  obtain ⟨t₁, h₁, e₁, f₁⟩ := run_before (b := b₁) (s := (region b₁ before).init (aluMachine cfg) s)
    (ready_init hr) (init_pc b₁ before s)
  obtain ⟨t₂, h₂, e₂, f₂⟩ := run_after (b := b₂) (s := (region b₂ after).init (aluMachine cfg) s)
    (ready_init hr) (init_pc b₂ after s)
  refine ⟨t₁, t₂, h₁, h₂, fun x hx => ?_⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · rw [e₁, e₂]
    exact s_eq _
  · obtain ⟨l, hl, rfl⟩ := mem_lanes hx
    rw [f₁ l hl, f₂ l hl, s_eq]
    rfl

/-- **V5, PR #241946.** From every `Ready` state the before and after gfx950 windows both run
to their end without a model gap or an execution error, and agree on `s0` and every lane of
`v0`. -/
theorem equiv (b : BitVec 64) :
    Equiv (machine cfg) Ready (obs (.sgpr 0 :: lanes 0)) (region b before) (region b after) :=
  Equiv.of_alu (equivAt b b)

end RjIsa.Logic.Examples.V5.Pr241946
