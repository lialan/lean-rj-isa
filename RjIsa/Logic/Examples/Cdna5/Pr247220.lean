-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.Cdna5.BodyPerm

/-!
# V5 on gfx1250: llvm/llvm-project#247220, a uniform PERMLANE16/X16 folds to its source

PR #247220 ("[AMDGPU] Fold `permlane16`/`permlanex16` of a uniform value", lialan, draft; head
b87bcbc7 on main 4bfe5ade): `llvm.amdgcn.permlane16`/`permlanex16` without FI and BOUND_CTRL whose
`old` and `src0` are one uniform value is that value. The windows are the gfx1250 llc output
(`llc -mtriple=amdgcn -mcpu=gfx1250`, SelectionDAG and GlobalISel alike) of

    define i32 @permlane16_uniform(i32 inreg %src0, i32 inreg %src1, i32 inreg %src2) {
      %v = call i32 @llvm.amdgcn.permlane16.i32(i32 %src0, i32 %src0, i32 %src1, i32 %src2,
                                                i1 false, i1 false)
      ret i32 %v
    }

(and `@permlanex16_uniform`) before the PR (llc 4bfe5ade) and after it (llc b87bcbc7), without the
identical `s_wait_*` prologue and `s_set_pc_i64` return:

    before: v_mov_b32_e32 v0, s0                ; 0x7e000200, class 292
            s_delay_alu instid0(VALU_DEP_1)     ; 0xbf870001, class 143
            v_permlane16_b32 v0, v0, s1, s2     ; 0xd65b0000 0x00080300, class 842
              (v_permlanex16_b32: 0xd65c0000 0x00080300, class 843)
    after:  v_mov_b32_e32 v0, s0                ; 0x7e000200, class 292

Live-out: lanes 0-31 of `v0`. The move writes `s0` to the EXEC lanes; the permutation writes a lane
only when it and its source lane are in EXEC (no FI: an inactive source is skipped; no
BOUND_CTRL: the lane is then not written), and then with the source lane's `v0`, which is `s0`
(`body_perm`). So both windows leave `v0 = s0` on the EXEC lanes and the old `v0` elsewhere.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.Cdna5.Pr247220

open RjIsa RjIsa.Exec RjIsa.Logic RjIsa.Logic.Cdna5 RjIsa.Logic.Examples.Cdna5
open RjIsa.Logic.Examples.V5 (fetch_at)
open RjIsa.Operand (Write)

/-- The gfx1250 code before the PR (`cross`: PERMLANEX16). -/
def before (cross : Bool) : Array (BitVec 32) :=
  #[0x7e000200#32, 0xbf870001#32, if cross then 0xd65c0000#32 else 0xd65b0000#32, 0x00080300#32]

/-- The gfx1250 code after the PR. -/
def after : Array (BitVec 32) := #[0x7e000200#32]

set_option maxHeartbeats 4000000 in
theorem dec_b0 (cross : Bool) : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features
    ((before cross).extract 0 (before cross).size) = .ok (dMov, 1) := by
  cases cross <;> rfl

set_option maxHeartbeats 4000000 in
theorem dec_b1 (cross : Bool) : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features
    ((before cross).extract 1 (before cross).size) = .ok (dDelay, 1) := by
  cases cross <;> rfl

set_option maxHeartbeats 4000000 in
theorem dec_b2 (cross : Bool) : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features
    ((before cross).extract 2 (before cross).size) = .ok (dPerm cross, 2) := by
  cases cross <;> rfl

theorem dec_a0 : Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features
    (after.extract 0 after.size) = .ok (dMov, 1) := by
  rfl

/-- Lane `l` of `v0` after the move: `s0` on EXEC, the old value elsewhere. -/
def movVal (s : WaveState cfg) (l : Nat) : BitVec 32 :=
  if (execOf s).getLsbD l then s.readCell (.sgpr 0) else s.readCell (.vgpr 0 l)

/-- The windows' result on `v0`. -/
def Res (s t : WaveState cfg) : Prop := ∀ l < 32, t.readCell (.vgpr 0 l) = movVal s l

theorem mov_lane {s : WaveState cfg} (hr : Ready s) {l : Nat} (hl : l < 32) :
    (issuePost s (movWrites s) 1).readCell (.vgpr 0 l) = movVal s l := by
  rw [movWrites, post_v0 _ _ _ _ hl, movVal, BitVec.getLsbD_and]
  cases he : (execOf s).getLsbD l
  · rfl
  · simp [hr.wm l he]

theorem run_after {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b after).sys (aluMachine cfg))
      ((region b after).exitTest (aluMachine cfg)) s (.exit t) ∧ Res s t := by
  have hs : after.size < 2 ^ 32 := by decide
  have h1 := step_mov (code := after) hr (by rw [hpc]; exact fetch_at b after 0 (by decide) hs)
    dec_a0
  exact ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_end (post_pc b _ 1 hpc) hs),
    fun l hl => mov_lane hr hl⟩

theorem run_before (cross : Bool) {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b (before cross)).sys (aluMachine cfg))
      ((region b (before cross)).exitTest (aluMachine cfg)) s (.exit t) ∧ Res s t := by
  have hs : (before cross).size < 2 ^ 32 := by cases cross <;> decide
  have hsz : (before cross).size = 4 := by cases cross <;> rfl
  -- v_mov_b32_e32 v0, s0
  have h1 := step_mov (code := before cross) hr
    (by rw [hpc]; exact fetch_at b _ 0 (by omega) hs) (dec_b0 cross)
  have w1 : VgprW (movWrites s) := vgprW_vWrites _ _ _ _
  have p1 := post_pc b (movWrites s) 1 hpc
  have r1 := ready_post 1 hr w1
  -- s_delay_alu
  have h2 := step_delay (code := before cross) r1
    (by rw [p1]; exact fetch_at b _ 1 (by omega) hs) (dec_b1 cross)
  have p2 := post_pc b ([] : List Write) 1 p1
  have r2 := ready_post 1 r1 vgprW_nil
  -- v_permlane16_b32 / v_permlanex16_b32 v0, v0, s1, s2
  obtain ⟨M, F, h3, hMF⟩ := step_perm cross r2
    (by rw [p2]; exact fetch_at b _ 2 (by omega) hs) (dec_b2 cross)
  have p3 := post_pc b (vWrites 0 M F (List.range 32)) 2 p2
  refine ⟨_, reach_next 0 hpc (by omega) hs h1 (reach_next 1 p1 (by omega) hs h2
    (reach_next 2 p2 (by omega) hs h3 (reach_end (by rw [p3, hsz]) hs))), fun l hl => ?_⟩
  -- v0 after the delay is v0 after the move; EXEC is kept
  have v2 : ∀ k < 32, (issuePost (issuePost s (movWrites s) 1) [] 1).readCell (.vgpr 0 k) =
      movVal s k := fun k hk => by
    rw [readCell_issuePost _ _ _ (by simp) (by simp)]
    exact (readCell_issuePre _ _).trans (mov_lane hr hk)
  have e2 : execOf (issuePost (issuePost s (movWrites s) 1) [] 1) = execOf s := by
    rw [execOf_post 1 vgprW_nil, execOf_post 1 w1]
  rw [post_v0 _ _ _ _ hl, v2 l hl]
  cases hm : M.getLsbD l
  · rfl
  · obtain ⟨hel, k, hk, hek, hF⟩ := hMF l hm
    rw [e2] at hel hek
    simp only [↓reduceIte, hF, v2 k hk, movVal, hel, hek]

/-- `equiv` with the two windows at bases `b₁` and `b₂`, on the plain ALU issue machine.
`Machine.equiv247220` lifts it to the gfx1250 wave machine. -/
theorem equivAt (cross : Bool) (b₁ b₂ : BitVec 64) :
    Equiv (aluMachine cfg) Ready (obs (lanes 0)) (region b₁ (before cross)) (region b₂ after) := by
  refine equiv_of_runs b₁ b₂ (before cross) after (lanes 0) fun s hr => ?_
  obtain ⟨t₁, h₁, e₁⟩ := run_before cross (b := b₁)
    (s := (region b₁ (before cross)).init (aluMachine cfg) s) (ready_init hr)
    (init_pc b₁ (before cross) s)
  obtain ⟨t₂, h₂, e₂⟩ := run_after (b := b₂) (s := (region b₂ after).init (aluMachine cfg) s)
    (ready_init hr) (init_pc b₂ after s)
  refine ⟨t₁, t₂, h₁, h₂, fun x hx => ?_⟩
  obtain ⟨l, hl, rfl⟩ := mem_lanes hx
  rw [e₁ l hl, e₂ l hl]
  rfl

/-- **V5 on gfx1250, PR #247220.** From every `Ready` gfx1250 wave the before window (`v_mov_b32`,
`s_delay_alu`, `v_permlane16_b32`, or `v_permlanex16_b32` for `cross`) and the after window (the
`v_mov_b32` alone) both run to their end on the cdna5 issue machine without a model gap or an
execution error, and agree on lanes 0-31 of `v0`. -/
theorem equiv (cross : Bool) (b : BitVec 64) :
    Equiv (machine cfg) Ready (obs (lanes 0)) (region b (before cross)) (region b after) :=
  Equiv.of_alu (equivAt cross b b)

end RjIsa.Logic.Examples.Cdna5.Pr247220
