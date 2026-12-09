-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Examples.V5.Run
import RjIsa.Verify.VfpPairMove

/-!
# V5: llvm/llvm-project#237629, a register-pair shuffle as one `v_pk_mov_b32`

PR #237629 ("[AMDGPU] Use `v_pk_mov_b32` for 64-bit shuffles", lialan): a swap of the two
32-bit halves of a VGPR pair that the before compiler lowers to two moves becomes one
`v_pk_mov_b32` with `op_sel:[1,0]`. The windows are the gfx950 llc output of the PR's test
before and after the change (`~/p7v5b/237629/` on nod, llc 805c6514 and 647de95b):

    before: v_mov_b32_e32 v0, v3                    ; 0x7e000303, class 265
            v_mov_b32_e32 v1, v2                    ; 0x7e020302, class 265
    after:  v_pk_mov_b32 v[0:1], v[2:3], v[2:3] op_sel:[1,0]
                                                    ; 0xd3b34800 0x18020502, class 647

Live-out: every lane of `v0` and `v1`. On the lanes of `EXEC & vgpr_write_mask` both windows
leave `v0 = v3` and `v1 = v2` (the moves read `v2` after writing only `v0`; the packed move reads
both pairs before it writes); the other lanes keep their values.

The after step runs the functional spec of the class's glue (`RjIsa.Verify.V5.pairMove_spec`):
`op_sel` bit 0 selects `PK_LO_A_HIGH`, so D0 takes A's high register `v3` and D1 B's low register
`v2`; the lane values come from the lean-rj-arith entry `rj_arith_v_pk_mov_b32_w64`.
-/

set_option maxRecDepth 100000

namespace RjIsa.Logic.Examples.V5.Pr237629

open RjIsa RjIsa.Operand RjIsa.Exec RjIsa.Exec.Vfp RjIsa.Logic RjIsa.Logic.WavePilot
open RjIsa.Verify.V5 RjIsa.Logic.WaveAlu RjIsa.Logic.Examples.V5

/-- The gfx950 code before the PR. -/
def before : Array (BitVec 32) := #[0x7e000303#32, 0x7e020302#32]

/-- The gfx950 code after the PR. -/
def after : Array (BitVec 32) := #[0xd3b34800#32, 0x18020502#32]

/-- `v_mov_b32_e32 v0, v3`. -/
def iMov0 : Decode.DecodedInst := { cls := 265, words := #[0x7e000303#32] }
/-- `v_mov_b32_e32 v1, v2`. -/
def iMov1 : Decode.DecodedInst := { cls := 265, words := #[0x7e020302#32] }
/-- `v_pk_mov_b32 v[0:1], v[2:3], v[2:3] op_sel:[1,0]`. -/
def iPk : Decode.DecodedInst := { cls := 647, words := #[0xd3b34800#32, 0x18020502#32] }

/-- `v[0:1]` as the VOP3P destination. -/
def dPk : Opnd := { type := .vgpr, size := 64, ev := 0, role := .dst }
/-- `v[2:3]` as `src0`. -/
def aPk : Opnd := { type := .srcNolit, size := 64, ev := 258, role := .src0 }
/-- `v[2:3]` as `src1`. -/
def bPk : Opnd := { type := .srcSimple, size := 64, ev := 258, role := .src1 }

/-- The table's form of class 647 (no modifier path joins it). -/
abbrev fPk : Cdna4.Form :=
  Families.DppSdwa.compose 647 (Families.Vfp.valu "v_pk_mov_b32" Gen.Cdna4.Vfp.vPkMovB32Vop3p)

theorem forms_pk : Table.forms 647 = some fPk := by rfl

theorem dec_b0 : Decode.decodeWindow (before.extract 0 before.size) = .ok (iMov0, 1) := by rfl
theorem dec_b1 : Decode.decodeWindow (before.extract 1 before.size) = .ok (iMov1, 1) := by rfl
theorem dec_a0 : Decode.decodeWindow (after.extract 0 after.size) = .ok (iPk, 2) := by rfl

theorem cb_mov0 :
    Pilot.fMov.callback cfg iMov0 = Hand.Cdna4.vMovB32Vop1 cfg 259 (vD 0) (vS0 259) := by rfl
theorem cb_mov1 :
    Pilot.fMov.callback cfg iMov1 = Hand.Cdna4.vMovB32Vop1 cfg 258 (vD 1) (vS0 258) := by rfl
theorem cb_pk :
    fPk.callback cfg iPk = Glue.Vfp.pairMove cfg true RjArith.pkLoAHigh dPk aPk (some bPk) := by
  rfl

theorem dsts_mov0 : dstOperandsMeta iMov0 = [vD 0] := by rfl
theorem dsts_mov1 : dstOperandsMeta iMov1 = [vD 1] := by rfl
theorem dsts_pk : dstOperandsMeta iPk = [dPk] := by rfl

theorem vs0_v3 : VSrc (vS0 259) 3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem vs0_v2 : VSrc (vS0 258) 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem dPk_v0 : VDst64 dPk 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem aPk_v2 : VSrc64 aPk 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem bPk_v2 : VSrc64 bPk 2 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## `v_mov_b32_e32` with a VGPR source -/

/-- `V_MOV_B32` (class 265) off its modifier path with a VGPR source `rs` and destination `rd`:
the source on the lanes of `EXEC & vgpr_write_mask`. -/
theorem body_movV {s : WaveState cfg} (hg : s.gprIdxEn = false) {f0 rd rs : Nat}
    {dst src : Opnd} (hmod : Hand.Cdna4.isModifierSrc0 f0 = false) (hdst : VDst dst rd)
    (hsrc : VSrc src rs) :
    ∃ r : Result, (ExceptT.run (Hand.Cdna4.vMovB32Vop1 cfg f0 dst src)).run (readLoc s) = .ok r ∧
      r.causes = 0 ∧ r.events = [] ∧
      r.writes = vWrites rd (act s) (fun l => s.readCell (.vgpr rs l)) (List.range 64) := by
  by_cases he : s.execMask = 0
  · refine ⟨{ writes := [] }, ?_, rfl, rfl, ?_⟩
    · simp [Hand.Cdna4.vMovB32Vop1, hmod, Glue.executeMove32, Glue.executeUnary32,
        Examples.Pilot.execMaskP_run_state, he]
    · simp only [act, he, zero_and64, vWrites_zero]
  · have hexec : (execMaskP cfg).run (readLoc s) ≠ 0 := by
      rwa [Examples.Pilot.execMaskP_run_state]
    obtain ⟨a, ha, ha'⟩ := vectorInput32P_uniform src (readLoc s)
      (fun l => s.readCell (.vgpr rs l)) (hsrc.read hg) ((execMaskP cfg).run (readLoc s))
    obtain ⟨r, hr, hw⟩ := vMovB32Vop1_copies cfg f0 dst src (readLoc s) hmod hexec ha rfl
      flags_cfg validate_zero
    have hr' := hr
    simp only [Hand.Cdna4.vMovB32Vop1, hmod, Bool.false_eq_true, ↓reduceIte,
      Glue.executeMove32] at hr'
    refine ⟨r, hr, Examples.Pilot.executeUnary32_causes _ _ _ _ _ _ _ _ r hr',
      Examples.Pilot.executeUnary32_events _ _ _ _ _ _ _ _ r hr', ?_⟩
    rw [hw, List.nil_append, writeLanes_vgpr hg dst hdst.bm hdst.rv hdst.off hdst.range hdst.wr
      hdst.own, Examples.Pilot.execMaskP_run_state]
    refine vWrites_congr _ _ _ _ _ fun l hl hm => ?_
    simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hm
    exact ha' l (List.mem_range.1 hl) (by rw [Examples.Pilot.execMaskP_run_state]; exact hm.1)

/-- The issue of `v_mov_b32_e32 vrd, vrs` (class 265, decoded `src0` field `f0` off the modifier
path). -/
theorem step_movV {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg}
    {i : Decode.DecodedInst} (hr : Ready s) (hfetch : Wave.fetch b code s.pc = some w)
    (hd : Decode.decodeWindow w = .ok (i, 1)) (hcls : i.cls = 265) {f0 rd rs : Nat}
    {dst src : Opnd} (hcb : Pilot.fMov.callback cfg i = Hand.Cdna4.vMovB32Vop1 cfg f0 dst src)
    (hmod : Hand.Cdna4.isModifierSrc0 f0 = false) (hds : dstOperandsMeta i = [dst])
    (hdst : VDst dst rd) (hsrc : VSrc src rs) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      vWrites rd (act s) (fun l => s.readCell (.vgpr rs l)) (List.range 64)) 1) := by
  have hf : Table.forms i.cls = some Pilot.fMov := by rw [hcls]; exact Pilot.forms_mov
  rw [Wave.machine_step hfetch]
  obtain ⟨r, hb, hc, hev, hw⟩ := body_movV hr.2 hmod hdst hsrc
  have hl : (ExceptT.run (Step.lockedBody cfg Pilot.fMov i)).run (readLoc s) =
      .ok { r with writes := .clearError :: r.writes } := by
    rw [Step.lockedBody, Pilot.fMov_isValu, Pilot.fMov_isSalu, hcb]
    exact lockedX_run _ _ _ _ _ _ (by rw [hds]; exact discard_vdst hr.2 hdst)
      (preserve_valu _ _) hb
  have hdw := dataW_vWrites rd (act s) (fun l => s.readCell (.vgpr rs l)) (List.range 64)
  have h := issue_alu_step (table := Table.forms) hd (by rw [hcls]; rfl) hf rfl rfl
    (by simp [hr.1]) hl hc
    (by
      show failed (.clearError :: r.writes) = false
      rw [hw]
      simpa [failed, Write.isError] using failed_vWrites rd (act s)
        (fun l => s.readCell (.vgpr rs l)) (List.range 64))
    hev (by show ∀ x ∈ writeSet (.clearError :: r.writes), _; rw [hw]; exact noPc hdw)
    (by show Step.issuable (issuePost s (.clearError :: r.writes) 1) = true
        rw [hw, post_iss 1 hdw]; exact hr.3)
  rw [show ({ r with writes := .clearError :: r.writes } : Result).writes =
    .clearError :: r.writes from rfl, hw] at h
  exact h

/-! ## `v_pk_mov_b32 v[0:1], v[2:3], v[2:3] op_sel:[1,0]` -/

theorem discard_pk {s : WaveState cfg} (hg : s.gprIdxEn = false) :
    (discardsValuResultP cfg true [dPk]).run (readLoc s) = false := by
  have hf : (cfg.family == .cdna1 || cfg.family == .cdna3 || cfg.family == .cdna4) = true := rfl
  have hdec : dPk.decodedVgpr = some (0, 2) := rfl
  have hs : (dPk.size != 0) = true := rfl
  have hacc : decide (IsaFamily.accVgprOffset ≤ 0) = false := rfl
  have hbank : (cfg.vgprBank false).contains 0 2 = true := rfl
  simp only [discardsValuResultP, hf, Bool.true_and, ↓reduceIte, Rd.run_map,
    valuDestinationsAllocatedP, valuDestinationsAllocatedP.go, Rd.run_bind,
    dstAllocatedP, hdec, hs, hacc, Bool.false_eq_true, Examples.Pilot.gprIdx_off hg,
    Rd.run_pure', hbank, Bool.not_true]

theorem dataW_regWords (base : Nat) (m : BitVec 64) (val : Nat → Nat → BitVec 32) (regs : Nat) :
    DataW (regWords base m val regs) := by
  refine ⟨fun x hx => ?_, fun u i _ => keep_status (fun hx => ?_) u i⟩
  · obtain ⟨r, -, l, -, -, he⟩ := mem_writeSet_regWords hx
    simp only [Loc.cell.injEq] at he
    subst he
    simp
  · obtain ⟨r, -, l, -, -, he⟩ := mem_writeSet_regWords hx
    simp at he

/-- The values `v_pk_mov_b32 v[0:1], v[2:3], v[2:3] op_sel:[1,0]` stores: `v3` into `v0`, `v2`
into `v1`. -/
theorem pkVal_eq (s : WaveState cfg) (l : Nat) :
    pkMovVal s RjArith.pkLoAHigh 2 2 0 l = s.readCell (.vgpr 3 l) ∧
      pkMovVal s RjArith.pkLoAHigh 2 2 1 l = s.readCell (.vgpr 2 l) := by
  constructor <;> rfl

/-- The issue of `v_pk_mov_b32 v[0:1], v[2:3], v[2:3] op_sel:[1,0]`. -/
theorem step_pk {b : BitVec 64} {code w : Array (BitVec 32)} {s : WaveState cfg} (hr : Ready s)
    (hfetch : Wave.fetch b code s.pc = some w) (hd : Decode.decodeWindow w = .ok (iPk, 2)) :
    (aluMachine cfg).step b code s = .next (issuePost s (.clearError ::
      regWords 0 (act s) (pkMovVal s RjArith.pkLoAHigh 2 2) 2) 2) := by
  rw [Wave.machine_step hfetch]
  obtain ⟨r, hb, hc, hev, hw⟩ :=
    pairMove_spec hr.2 RjArith.pkLoAHigh (by decide) dPk_v0 aPk_v2 bPk_v2
  have hl : (ExceptT.run (Step.lockedBody cfg fPk iPk)).run (readLoc s) =
      .ok { r with writes := .clearError :: r.writes } := by
    rw [Step.lockedBody, show fPk.isValu = true from rfl, show fPk.isSalu = false from rfl, cb_pk]
    exact lockedX_run _ _ _ _ _ _ (by rw [dsts_pk]; exact discard_pk hr.2)
      (preserve_valu _ _) hb
  have hdw := dataW_regWords 0 (act s) (pkMovVal s RjArith.pkLoAHigh 2 2) 2
  have h := issue_alu_step (table := Table.forms) hd (by rfl) forms_pk rfl rfl
    (by simp [hr.1]) hl hc
    (by
      show failed (.clearError :: r.writes) = false
      rw [hw]
      simpa [failed, Write.isError] using failed_regWords 0 (act s)
        (pkMovVal s RjArith.pkLoAHigh 2 2) 2)
    hev (by show ∀ x ∈ writeSet (.clearError :: r.writes), _; rw [hw]; exact noPc hdw)
    (by show Step.issuable (issuePost s (.clearError :: r.writes) 2) = true
        rw [hw, post_iss 2 hdw]; exact hr.3)
  rw [show ({ r with writes := .clearError :: r.writes } : Result).writes =
    .clearError :: r.writes from rfl, hw] at h
  exact h

/-! ## The regions -/

/-- The live-out lanes of both windows: `v3` into `v0` and `v2` into `v1` on the active lanes. -/
def Res (s t : WaveState cfg) : Prop :=
  ∀ l < 64,
    t.readCell (.vgpr 0 l) = (if (act s).getLsbD l then s.readCell (.vgpr 3 l)
      else s.readCell (.vgpr 0 l)) ∧
    t.readCell (.vgpr 1 l) = (if (act s).getLsbD l then s.readCell (.vgpr 2 l)
      else s.readCell (.vgpr 1 l))

theorem run_before {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b before).sys (aluMachine cfg))
      ((region b before).exitTest (aluMachine cfg)) s (.exit t) ∧ Res s t := by
  have hs : before.size < 2 ^ 32 := by decide
  -- v_mov_b32_e32 v0, v3
  have h1 := step_movV (code := before) hr
    (by rw [hpc]; exact fetch_at b before 0 (by decide) hs) dec_b0 rfl cb_mov0 rfl dsts_mov0 vD0
    vs0_v3
  have dw1 := dataW_vWrites 0 (act s) (fun l => s.readCell (.vgpr 3 l)) (List.range 64)
  have p1 := post_pc b (.clearError :: vWrites 0 (act s) (fun l => s.readCell (.vgpr 3 l))
    (List.range 64)) 1 hpc
  have r1 := post_ready 1 dw1 hr
  have a1 := act_post (s := s) 1 dw1
  have v0₁ : ∀ l < 64, (issuePost s (.clearError :: vWrites 0 (act s)
      (fun l => s.readCell (.vgpr 3 l)) (List.range 64)) 1).readCell (.vgpr 0 l) =
      if (act s).getLsbD l then s.readCell (.vgpr 3 l) else s.readCell (.vgpr 0 l) :=
    fun l hl => post_vgpr 0 _ _ 1 (by decide) hl
  have v1₁ : ∀ l, (issuePost s (.clearError :: vWrites 0 (act s)
      (fun l => s.readCell (.vgpr 3 l)) (List.range 64)) 1).readCell (.vgpr 1 l) =
      s.readCell (.vgpr 1 l) :=
    fun l => post_vgpr_other (fun k h => by simp at h) (by simp) (by simp)
  have v2₁ : ∀ l, (issuePost s (.clearError :: vWrites 0 (act s)
      (fun l => s.readCell (.vgpr 3 l)) (List.range 64)) 1).readCell (.vgpr 2 l) =
      s.readCell (.vgpr 2 l) :=
    fun l => post_vgpr_other (fun k h => by simp at h) (by simp) (by simp)
  generalize issuePost s (.clearError :: vWrites 0 (act s) (fun l => s.readCell (.vgpr 3 l))
    (List.range 64)) 1 = s1 at h1 p1 r1 a1 v0₁ v1₁ v2₁
  -- v_mov_b32_e32 v1, v2
  have h2 := step_movV (code := before) r1
    (by rw [p1]; exact fetch_at b before 1 (by decide) hs) dec_b1 rfl cb_mov1 rfl dsts_mov1 vD1
    vs0_v2
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_next 1 p1 (by decide) hs h2
    (reach_end (post_pc b _ 1 p1) hs)), fun l hl => ⟨?_, ?_⟩⟩
  · rw [post_vgpr_other (fun k h => by simp at h) (by simp) (by simp), v0₁ l hl]
  · rw [post_vgpr 1 _ _ 1 (by decide) hl, a1, v2₁, v1₁]

theorem run_after {b : BitVec 64} {s : WaveState cfg} (hr : Ready s)
    (hpc : s.pc = b + BitVec.ofNat 64 (4 * 0)) :
    ∃ t, Reach ((region b after).sys (aluMachine cfg))
      ((region b after).exitTest (aluMachine cfg)) s (.exit t) ∧ Res s t := by
  have hs : after.size < 2 ^ 32 := by decide
  -- v_pk_mov_b32 v[0:1], v[2:3], v[2:3] op_sel:[1,0]
  have h1 := step_pk (code := after) hr
    (by rw [hpc]; exact fetch_at b after 0 (by decide) hs) dec_a0
  refine ⟨_, reach_next 0 hpc (by decide) hs h1 (reach_end (post_pc b _ 2 hpc) hs),
    fun l hl => ⟨?_, ?_⟩⟩
  · rw [post_read _ 2 (by simp) (by simp)]
    have := readCell_regWords (pre s) 0 (act s) (pkMovVal s RjArith.pkLoAHigh 2 2) 2
      (r := 0) (by decide) (by decide) hl
    simp only [Nat.add_zero] at this
    rw [this, (pkVal_eq s l).1, pre_read]
  · rw [post_read _ 2 (by simp) (by simp)]
    have := readCell_regWords (pre s) 0 (act s) (pkMovVal s RjArith.pkLoAHigh 2 2) 2
      (r := 1) (by decide) (by decide) hl
    simp only [Nat.zero_add] at this
    rw [this, (pkVal_eq s l).2, pre_read]

/-- `equiv` with the two windows at bases `b₁` and `b₂`, on the plain ALU issue machine.
`RjIsa.Logic.Examples.Machine.V5` lifts it to the wave machine. -/
theorem equivAt (b₁ b₂ : BitVec 64) :
    Equiv (aluMachine cfg) Ready (obs (lanes 0 ++ lanes 1)) (region b₁ before)
      (region b₂ after) := by
  refine equiv_of_runs b₁ b₂ before after (lanes 0 ++ lanes 1) fun s hr => ?_
  obtain ⟨t₁, h₁, e₁⟩ := run_before (b := b₁) (s := (region b₁ before).init (aluMachine cfg) s)
    (ready_init hr) (init_pc b₁ before s)
  obtain ⟨t₂, h₂, e₂⟩ := run_after (b := b₂) (s := (region b₂ after).init (aluMachine cfg) s)
    (ready_init hr) (init_pc b₂ after s)
  refine ⟨t₁, t₂, h₁, h₂, fun x hx => ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨l, hl, rfl⟩ := mem_lanes hx
    rw [(e₁ l hl).1, (e₂ l hl).1]
    rfl
  · obtain ⟨l, hl, rfl⟩ := mem_lanes hx
    rw [(e₁ l hl).2, (e₂ l hl).2]
    rfl

/-- **V5, PR #237629.** From every `Ready` state the before gfx950 window (two `v_mov_b32`) and
the after window (one `v_pk_mov_b32 ... op_sel:[1,0]`) both run to their end without a model gap
or an execution error, and agree on every lane of `v0` and `v1`. -/
theorem equiv (b : BitVec 64) :
    Equiv (machine cfg) Ready (obs (lanes 0 ++ lanes 1)) (region b before) (region b after) :=
  Equiv.of_alu (equivAt b b)

end RjIsa.Logic.Examples.V5.Pr237629
