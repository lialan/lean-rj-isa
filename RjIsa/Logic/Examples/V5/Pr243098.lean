-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.V5.Run

/-!
# V5: llvm/llvm-project#243098, `V_BITOP3` only when it saves an instruction

PR #243098 ("[AMDGPU] Select `V_BITOP3` only when it saves an instruction", open; head
b3767e40c28097caa32a69db44c7038443942257 on base 53b6f95198243232fd77792c77621fc0346030d3).

Test: `llvm/test/CodeGen/AMDGPU/bitop3.ll`, which has gfx950 RUN lines; the windows are the
test's GFX950 CHECK lines, encoded with `llvm-mc -triple=amdgcn -mcpu=gfx950 -show-encoding`.

* `test_126` (`(a ^ b) | (a ^ c)`): before the PR GlobalISel emitted three VALU ops
  (`GFX950-GISEL` CHECK lines); after it both selectors emit one `V_BITOP3` (`GFX950`):

      before: v_xor_b32_e32 v1, v0, v1    ; class 571
              v_xor_b32_e32 v0, v0, v2    ; class 571
              v_or_b32_e32 v0, v1, v0     ; class 570
      after:  v_bitop3_b32 v0, v0, v2, v1 bitop3:0x7e  ; class 924

  Live-out: every lane of `v0`; `v1` is a temporary only the before code overwrites.

* `test_12` (`~a & b`): `V_BITOP3` was replaced by `V_BFI`:

      before: v_bitop3_b32 v0, v0, v1, v0 bitop3:0xc  ; class 924
      after:  v_bfi_b32 v0, v0, 0, v1                 ; class 864

  Live-out: every lane of `v0`.

The truth tables are evaluated by lane-wise `BitVec.ext` and Boolean case analysis on the
table words (`tableWords`, decided for the constant tables).
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.V5.Pr243098

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Logic RjIsa.Logic.WavePilot RjIsa.Verify.V5
open RjIsa.Logic.WaveAlu RjIsa.Logic.Examples.V5 RjArith.Int

/-! ## Truth tables -/

theorem tw_7e : tableWords ((0x7e : BitVec 64).setWidth 8) =
    #v[0, BitVec.allOnes 32, BitVec.allOnes 32, BitVec.allOnes 32, BitVec.allOnes 32,
      BitVec.allOnes 32, BitVec.allOnes 32, 0] := by decide

/-- Table `0x7e` is `(a ^ c) | (a ^ b)`. -/
theorem tt_7e (a b c : BitVec 32) :
    truthTable a b c ((0x7e : BitVec 64).setWidth 8) = (a ^^^ c) ||| (a ^^^ b) := by
  unfold truthTable truthTableWords
  rw [tw_7e]
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_xor,
    BitVec.getElem_allOnes, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_succ, List.getElem_cons_zero]
  cases a[i] <;> cases b[i] <;> cases c[i] <;> simp

theorem tw_0c : tableWords ((0x0c : BitVec 64).setWidth 8) =
    #v[0, 0, BitVec.allOnes 32, BitVec.allOnes 32, 0, 0, 0, 0] := by decide

/-- Table `0x0c` with `C = A` is `V_BFI_B32 A, 0, B`. -/
theorem tt_0c (a b : BitVec 32) :
    truthTable a b a ((0x0c : BitVec 64).setWidth 8) = (a &&& 0) ||| (~~~a &&& b) := by
  unfold truthTable truthTableWords
  rw [tw_0c]
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not,
    BitVec.getElem_allOnes, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_succ, List.getElem_cons_zero]
  cases a[i] <;> cases b[i] <;> simp

/-! ## `test_126` -/

/-- The gfx950 GlobalISel code before the PR. -/
def before126 : Array (BitVec 32) := #[0x2a020300#32, 0x2a000500#32, 0x28000101#32]

/-- The gfx950 code after the PR. -/
def after126 : Array (BitVec 32) := #[0xd2340700#32, 0xcc060500#32]

theorem dec_b0 : Decode.decodeWindow (before126.extract 0 before126.size) = .ok (iXor101, 1) := by
  rfl
theorem dec_b1 : Decode.decodeWindow (before126.extract 1 before126.size) = .ok (iXor002, 1) := by
  rfl
theorem dec_b2 : Decode.decodeWindow (before126.extract 2 before126.size) = .ok (iOr010, 1) := by
  rfl
theorem dec_a0 : Decode.decodeWindow (after126.extract 0 after126.size) = .ok (iB3x7e, 2) := by
  rfl

/-- Lane `l` of `v0` after the before code. -/
def res126 (s : WaveState cfg) (l : Nat) : BitVec 32 :=
  if (act s).getLsbD l then
    (s.readCell (.vgpr 0 l) ^^^ s.readCell (.vgpr 1 l)) |||
      (s.readCell (.vgpr 0 l) ^^^ s.readCell (.vgpr 2 l))
  else s.readCell (.vgpr 0 l)

theorem run_before126 {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b before126).sys (aluMachine cfg))
      ((region b before126).exitTest (aluMachine cfg)) s (.exit t) ∧
      ∀ l < 64, t.readCell (.vgpr 0 l) = res126 s l := by
  have hs : before126.size < 2 ^ 32 := by decide
  -- v_xor_b32_e32 v1, v0, v1
  have h1 := step_xor101 (code := before126) hr
    (by rw [hpc]; exact fetch_at b before126 0 (by decide) hs) dec_b0
  have p1 := post_pc b (.clearError :: vWrites 1 (act s)
    (fun l => s.readCell (.vgpr 0 l) ^^^ s.readCell (.vgpr 1 l)) (List.range 64)) 1 hpc
  have r1 := post_ready 1 (dataW_vWrites 1 (act s)
    (fun l => s.readCell (.vgpr 0 l) ^^^ s.readCell (.vgpr 1 l)) (List.range 64)) hr
  have a1 := act_post (s := s) 1 (dataW_vWrites 1 (act s)
    (fun l => s.readCell (.vgpr 0 l) ^^^ s.readCell (.vgpr 1 l)) (List.range 64))
  have v1_0 : ∀ l, (issuePost s (.clearError :: vWrites 1 (act s)
      (fun l => s.readCell (.vgpr 0 l) ^^^ s.readCell (.vgpr 1 l)) (List.range 64)) 1).readCell
      (.vgpr 0 l) = s.readCell (.vgpr 0 l) := fun l =>
    lane_post 1 (nw_vWrites (r := 1) _ _ _ (fun _ => by simp))
  have v1_2 : ∀ l, (issuePost s (.clearError :: vWrites 1 (act s)
      (fun l => s.readCell (.vgpr 0 l) ^^^ s.readCell (.vgpr 1 l)) (List.range 64)) 1).readCell
      (.vgpr 2 l) = s.readCell (.vgpr 2 l) := fun l =>
    lane_post 1 (nw_vWrites (r := 1) _ _ _ (fun _ => by simp))
  have v1_1 : ∀ l < 64, (issuePost s (.clearError :: vWrites 1 (act s)
      (fun l => s.readCell (.vgpr 0 l) ^^^ s.readCell (.vgpr 1 l)) (List.range 64)) 1).readCell
      (.vgpr 1 l) = if (act s).getLsbD l then s.readCell (.vgpr 0 l) ^^^ s.readCell (.vgpr 1 l)
        else s.readCell (.vgpr 1 l) :=
    fun l hl => post_vgpr 1 _ _ 1 (by decide) hl
  generalize issuePost s (.clearError :: vWrites 1 (act s)
    (fun l => s.readCell (.vgpr 0 l) ^^^ s.readCell (.vgpr 1 l)) (List.range 64)) 1 = s1
    at h1 p1 r1 a1 v1_0 v1_2 v1_1
  -- v_xor_b32_e32 v0, v0, v2
  have h2 := step_xor002 (code := before126) r1
    (by rw [p1]; exact fetch_at b before126 1 (by decide) hs) dec_b1
  have p2 := post_pc b (.clearError :: vWrites 0 (act s1)
    (fun l => s1.readCell (.vgpr 0 l) ^^^ s1.readCell (.vgpr 2 l)) (List.range 64)) 1 p1
  have r2 := post_ready 1 (dataW_vWrites 0 (act s1)
    (fun l => s1.readCell (.vgpr 0 l) ^^^ s1.readCell (.vgpr 2 l)) (List.range 64)) r1
  have a2 := act_post (s := s1) 1 (dataW_vWrites 0 (act s1)
    (fun l => s1.readCell (.vgpr 0 l) ^^^ s1.readCell (.vgpr 2 l)) (List.range 64))
  have v2_1 : ∀ l, (issuePost s1 (.clearError :: vWrites 0 (act s1)
      (fun l => s1.readCell (.vgpr 0 l) ^^^ s1.readCell (.vgpr 2 l)) (List.range 64)) 1).readCell
      (.vgpr 1 l) = s1.readCell (.vgpr 1 l) := fun l =>
    lane_post 1 (nw_vWrites (r := 0) _ _ _ (fun _ => by simp))
  have v2_0 : ∀ l < 64, (issuePost s1 (.clearError :: vWrites 0 (act s1)
      (fun l => s1.readCell (.vgpr 0 l) ^^^ s1.readCell (.vgpr 2 l)) (List.range 64)) 1).readCell
      (.vgpr 0 l) = if (act s1).getLsbD l then s1.readCell (.vgpr 0 l) ^^^ s1.readCell (.vgpr 2 l)
        else s1.readCell (.vgpr 0 l) :=
    fun l hl => post_vgpr 0 _ _ 1 (by decide) hl
  generalize issuePost s1 (.clearError :: vWrites 0 (act s1)
    (fun l => s1.readCell (.vgpr 0 l) ^^^ s1.readCell (.vgpr 2 l)) (List.range 64)) 1 = s2
    at h2 p2 r2 a2 v2_1 v2_0
  -- v_or_b32_e32 v0, v1, v0
  have h3 := step_or010 (code := before126) r2
    (by rw [p2]; exact fetch_at b before126 2 (by decide) hs) dec_b2
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_next 1 p1 (by decide) hs h2
    (reach_next 2 p2 (by decide) hs h3 (reach_end (post_pc b _ 1 p2) hs))), fun l hl => ?_⟩
  rw [post_vgpr 0 _ _ 1 (by decide) hl, v2_0 l hl, v2_1, a2, v1_1 l hl, a1, v1_0, v1_2]
  unfold res126
  cases (act s).getLsbD l <;> rfl

theorem run_after126 {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b after126).sys (aluMachine cfg))
      ((region b after126).exitTest (aluMachine cfg)) s (.exit t) ∧
      ∀ l < 64, t.readCell (.vgpr 0 l) = res126 s l := by
  have hs : after126.size < 2 ^ 32 := by decide
  -- v_bitop3_b32 v0, v0, v2, v1 bitop3:0x7e
  have h1 := step_b3x7e (code := after126) hr
    (by rw [hpc]; exact fetch_at b after126 0 (by decide) hs) dec_a0
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_end (post_pc b _ 2 hpc) hs),
    fun l hl => ?_⟩
  rw [post_vgpr 0 _ _ 2 (by decide) hl]
  unfold res126
  cases (act s).getLsbD l
  · rfl
  · exact tt_7e _ _ _

/-- `equiv126` with the two windows at bases `b₁` and `b₂`, on the plain ALU issue machine.
`RjIsa.Logic.Examples.Machine.V5` lifts it to the wave machine. -/
theorem equiv126At (b₁ b₂ : BitVec 64) :
    Equiv (aluMachine cfg) Ready (obs (lanes 0)) (region b₁ before126)
      (region b₂ after126) := by
  refine equiv_of_runs b₁ b₂ before126 after126 (lanes 0) fun s hr => ?_
  obtain ⟨t₁, h₁, e₁⟩ := run_before126 (b := b₁)
    (s := (region b₁ before126).init (aluMachine cfg) s)
    (ready_init hr) (init_pc b₁ before126 s)
  obtain ⟨t₂, h₂, e₂⟩ := run_after126 (b := b₂) (s := (region b₂ after126).init (aluMachine cfg) s)
    (ready_init hr) (init_pc b₂ after126 s)
  refine ⟨t₁, t₂, h₁, h₂, fun x hx => ?_⟩
  obtain ⟨l, hl, rfl⟩ := mem_lanes hx
  rw [e₁ l hl, e₂ l hl]
  rfl

/-- **V5, PR #243098, `test_126`.** From every `Ready` state the GlobalISel before code and the
`V_BITOP3` after code both run to their end without a model gap or an execution error, and
agree on every lane of `v0`. -/
theorem equiv126 (b : BitVec 64) :
    Equiv (machine cfg) Ready (obs (lanes 0)) (region b before126) (region b after126) :=
  Equiv.of_alu (equiv126At b b)

/-! ## `test_12` -/

/-- The gfx950 code before the PR. -/
def before12 : Array (BitVec 32) := #[0xd2340100#32, 0x84020300#32]

/-- The gfx950 code after the PR. -/
def after12 : Array (BitVec 32) := #[0xd1ca0000#32, 0x04050100#32]

theorem dec12_b0 : Decode.decodeWindow (before12.extract 0 before12.size) = .ok (iB3x0c, 2) := by
  rfl
theorem dec12_a0 : Decode.decodeWindow (after12.extract 0 after12.size) = .ok (iBfi, 2) := by
  rfl

/-- Lane `l` of `v0` after either code. -/
def res12 (s : WaveState cfg) (l : Nat) : BitVec 32 :=
  if (act s).getLsbD l then
    (s.readCell (.vgpr 0 l) &&& 0) ||| (~~~s.readCell (.vgpr 0 l) &&& s.readCell (.vgpr 1 l))
  else s.readCell (.vgpr 0 l)

theorem run_before12 {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b before12).sys (aluMachine cfg))
      ((region b before12).exitTest (aluMachine cfg)) s (.exit t) ∧
      ∀ l < 64, t.readCell (.vgpr 0 l) = res12 s l := by
  have hs : before12.size < 2 ^ 32 := by decide
  -- v_bitop3_b32 v0, v0, v1, v0 bitop3:0xc
  have h1 := step_b3x0c (code := before12) hr
    (by rw [hpc]; exact fetch_at b before12 0 (by decide) hs) dec12_b0
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_end (post_pc b _ 2 hpc) hs),
    fun l hl => ?_⟩
  rw [post_vgpr 0 _ _ 2 (by decide) hl]
  unfold res12
  cases (act s).getLsbD l
  · rfl
  · exact tt_0c _ _

theorem run_after12 {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b after12).sys (aluMachine cfg))
      ((region b after12).exitTest (aluMachine cfg)) s (.exit t) ∧
      ∀ l < 64, t.readCell (.vgpr 0 l) = res12 s l := by
  have hs : after12.size < 2 ^ 32 := by decide
  -- v_bfi_b32 v0, v0, 0, v1
  have h1 := step_bfi (code := after12) hr
    (by rw [hpc]; exact fetch_at b after12 0 (by decide) hs) dec12_a0
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_end (post_pc b _ 2 hpc) hs),
    fun l hl => ?_⟩
  rw [post_vgpr 0 _ _ 2 (by decide) hl]
  rfl

/-- `equiv12` with the two windows at bases `b₁` and `b₂`, on the plain ALU issue machine.
`RjIsa.Logic.Examples.Machine.V5` lifts it to the wave machine. -/
theorem equiv12At (b₁ b₂ : BitVec 64) :
    Equiv (aluMachine cfg) Ready (obs (lanes 0)) (region b₁ before12)
      (region b₂ after12) := by
  refine equiv_of_runs b₁ b₂ before12 after12 (lanes 0) fun s hr => ?_
  obtain ⟨t₁, h₁, e₁⟩ := run_before12 (b := b₁) (s := (region b₁ before12).init (aluMachine cfg) s)
    (ready_init hr) (init_pc b₁ before12 s)
  obtain ⟨t₂, h₂, e₂⟩ := run_after12 (b := b₂) (s := (region b₂ after12).init (aluMachine cfg) s)
    (ready_init hr) (init_pc b₂ after12 s)
  refine ⟨t₁, t₂, h₁, h₂, fun x hx => ?_⟩
  obtain ⟨l, hl, rfl⟩ := mem_lanes hx
  rw [e₁ l hl, e₂ l hl]
  rfl

/-- **V5, PR #243098, `test_12`.** From every `Ready` state the `V_BITOP3` before code and the
`V_BFI` after code both run to their end without a model gap or an execution error, and agree
on every lane of `v0`. -/
theorem equiv12 (b : BitVec 64) :
    Equiv (machine cfg) Ready (obs (lanes 0)) (region b before12) (region b after12) :=
  Equiv.of_alu (equiv12At b b)

end RjIsa.Logic.Examples.V5.Pr243098
