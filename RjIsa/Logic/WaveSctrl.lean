-- SPDX-License-Identifier: MIT
import RjIsa.Logic.WavePilot
import RjIsa.Verify.Decode
import RjIsa.Verify.ExecSctrl

/-!
# Branch step equations on the issue step

The relative branches of U-SCTRL on `RjIsa.Logic.WavePilot.issueStep`, as simp-friendly step
equations in the style of `issue_alu`:

* `issue_condBranch`: a form whose callback is `condBranch taken simm16 size` continues in
  `branchPost s (taken.run s) simm16 n`: the pre-issue state at the branch target
  `pc + 4 + 4 * int16(simm16)` when taken, at `pc + 4n` otherwise (`n` the instruction's words).
  The body writes the target minus the instruction size (`jumpW`); the issue step's PC advance
  lands on the target (`applyWrites_setPcW`, `bodyPost_writes`).
* `issue_branch` (`s_branch`, class 76): always taken. `issue_scc0` (`s_cbranch_scc0`, class 78):
  taken iff SCC is 0. `issue_scc1` (`s_cbranch_scc1`, class 79): taken iff SCC is 1. All three
  on the production table `RjIsa.Exec.Table.forms`.
* `readCell_branchPost`, `readScc_branchPost`, `issuable_branchPost`: a branch changes no cell but
  the PC and keeps issuability.

`RjIsa.Logic.Examples.CountedLoop` runs a counted loop over these equations with the loop rule.
-/

namespace RjIsa.Logic.WaveSctrl

open RjIsa.Operand RjIsa.Exec RjIsa.Logic.WavePilot RjIsa.Glue.Sctrl RjIsa.Exec.Hand.Cdna4.Sctrl

variable {c : WaveConfig}

/-- Writing the PC words sets the PC. -/
theorem applyWrites_setPcW (t : WaveState c) (v : BitVec 64) :
    applyWrites t (setPcW v) = { t with pc := v } := by
  simp only [setPcW, applyWrites_cons, applyWrites_nil, applyWrite_word]
  show ({ t with pc := setHi (setLo t.pc (lo32 v)) (hi32 v) } : WaveState c) = _
  rw [setHi_setLo]

/-- `wf.pc` read through the operand layer. -/
theorem pcP_run (s : WaveState c) : pcP.run (readLoc s) = s.pc := by
  simp only [pcP, Rd.run_bind, getCell_run, Rd.run_pure']
  exact (pc_eq_cells s).symm

theorem raiseAluCauses_zero (t : WaveState c) : Step.raiseAluCauses t 0 = t := by
  have h : t.trap.pendingAluCauses ||| 0 = t.trap.pendingAluCauses := BitVec.or_zero
  simp only [Step.raiseAluCauses, h] <;> rfl

theorem applyWrite_clearError_issuePre (s : WaveState c) :
    applyWrite (issuePre s) .clearError = issuePre s := rfl

/-- The post-state of a body that returns only writes. -/
theorem bodyPost_writes (s : WaveState c) (ws : List Write) (n : Nat) :
    bodyPost s { writes := ws } n =
      { applyWrites (issuePre s) ws with
        pc := (applyWrites (issuePre s) ws).pc + BitVec.ofNat 64 (4 * n) } := by
  simp only [bodyPost, Step.afterBody, applyEvents_nil, raiseAluCauses_zero]

/-- The body of a relative branch: when taken, the target minus the size to the PC words. -/
theorem condBranch_run (taken : Rd Bool) (simm16 size : Nat) (g : Loc → BitVec 64) :
    (ExceptT.run (condBranch taken simm16 size)).run g =
      .ok { writes := if taken.run g then jumpW (branchTarget (pcP.run g) simm16) size else [] } := by
  simp only [condBranch, run_bindX, run_liftRd, runX_ite, run_pureX]
  split <;> simp

/-- The locked writes of a relative branch: the error clear, then the target minus the size to
the PC words when taken. -/
def branchWrites (taken : Bool) (pc : BitVec 64) (simm16 size : Nat) : List Write :=
  .clearError :: if taken then jumpW (branchTarget pc simm16) size else []

theorem discard_salu (c : WaveConfig) (dsts : List Opnd) (g : Loc → BitVec 64) :
    (discardsValuResultP c false dsts).run g = false := by
  simp [discardsValuResultP]

/-- The state after a relative branch at issue: the pre-issue state at the target when taken, at
the next instruction otherwise. -/
def branchPost (s : WaveState c) (taken : Bool) (simm16 n : Nat) : WaveState c :=
  { issuePre s with
    pc := if taken then branchTarget s.pc simm16 else s.pc + BitVec.ofNat 64 (4 * n) }

@[simp] theorem branchPost_pc (s : WaveState c) (taken : Bool) (simm16 n : Nat) :
    (branchPost s taken simm16 n).pc =
      if taken then branchTarget s.pc simm16 else s.pc + BitVec.ofNat 64 (4 * n) := rfl

/-- A branch changes no cell but the PC. -/
theorem readCell_branchPost (s : WaveState c) (taken : Bool) (simm16 n : Nat) {x : Cell}
    (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) : (branchPost s taken simm16 n).readCell x = s.readCell x := by
  cases x <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

@[simp] theorem readScc_branchPost (s : WaveState c) (taken : Bool) (simm16 n : Nat) :
    (branchPost s taken simm16 n).readScc = s.readScc := rfl

@[simp] theorem issuable_branchPost (s : WaveState c) (taken : Bool) (simm16 n : Nat) :
    Step.issuable (branchPost s taken simm16 n) = Step.issuable s := rfl

/-- A relative branch at issue: a form whose callback is `condBranch taken` on the decoded
`SIMM16` continues at the target when `taken` holds on the wave, at the next instruction
otherwise. -/
theorem issue_condBranch {table : Nat → Option Cdna4.Form} {w : Array (BitVec 32)}
    {s : WaveState c} {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form} (taken : Rd Bool)
    (hd : Decode.decodeWindow w = .ok (i, n)) (hf : table i.cls = some f)
    (htrap : f.softwareTrap = false) (hind : f.indirectPc = false)
    (hskip : (s.mode.getLsbD Step.vskipBit && f.vskip) = false) (hval : f.isValu = false)
    (hcb : f.callback c i = condBranch taken (Cdna4.fieldOf i "simm16") i.size)
    (hp : (preserveSccP f.isSalu (dstOperandsMeta i)).run (readLoc s) = false)
    (hiss : Step.issuable s = true) :
    issueStep c table w s =
      .next (branchPost s (taken.run (readLoc s)) (Cdna4.fieldOf i "simm16") n) := by
  have hn : i.words.size = n := (Decode.decode_consumed (Decode.decode_eq_some.mpr hd)).2.2.2.1
  have hr : (ExceptT.run (Step.lockedBody c f i)).run (readLoc s) = .ok
      { writes := branchWrites (taken.run (readLoc s)) s.pc (Cdna4.fieldOf i "simm16") i.size } := by
    rw [Step.lockedBody, hval, hcb, lockedX_run _ _ _ _ _ _ (discard_salu c _ _) hp
      (condBranch_run taken _ _ _), pcP_run]
    rfl
  have hpost : bodyPost s
      { writes := branchWrites (taken.run (readLoc s)) s.pc (Cdna4.fieldOf i "simm16") i.size } n =
      branchPost s (taken.run (readLoc s)) (Cdna4.fieldOf i "simm16") n := by
    rw [bodyPost_writes]
    unfold branchPost branchWrites
    cases taken.run (readLoc s)
    · simp only [Bool.false_eq_true, ↓reduceIte, applyWrites_cons, applyWrites_nil,
        applyWrite_clearError_issuePre]
      rfl
    · simp only [↓reduceIte, applyWrites_cons, applyWrite_clearError_issuePre, jumpW,
        applyWrites_setPcW, Decode.DecodedInst.size, hn, BitVec.sub_add_cancel]
  rw [← hpost]
  refine issue_body hd hf htrap hind hskip hr rfl ?_ (by rw [hpost]; exact hiss)
  cases taken.run (readLoc s) <;> rfl

/-- `s_branch` (class 76) at issue: always taken. -/
theorem issue_branch {w : Array (BitVec 32)} {s : WaveState c} {i : Decode.DecodedInst}
    {n : Nat} (hd : Decode.decodeWindow w = .ok (i, n)) (hc : i.cls = 76)
    (hp : (preserveSccP true (dstOperandsMeta i)).run (readLoc s) = false)
    (hiss : Step.issuable s = true) :
    issueStep c Table.forms w s = .next (branchPost s true (Cdna4.fieldOf i "simm16") n) := by
  have hf : Table.forms i.cls = some (Families.Sctrl.sopp "s_branch" sBranchSopp) := by
    rw [hc]; exact Sctrl.forms_of_sctrl rfl
  exact issue_condBranch (pure true) hd hf rfl rfl (Bool.and_false _) rfl rfl hp hiss

/-- `s_cbranch_scc0` (class 78) at issue: taken iff SCC is 0. -/
theorem issue_scc0 {w : Array (BitVec 32)} {s : WaveState c} {i : Decode.DecodedInst}
    {n : Nat} (hd : Decode.decodeWindow w = .ok (i, n)) (hc : i.cls = 78)
    (hp : (preserveSccP true (dstOperandsMeta i)).run (readLoc s) = false)
    (hiss : Step.issuable s = true) :
    issueStep c Table.forms w s = .next (branchPost s (!s.readScc) (Cdna4.fieldOf i "simm16") n) := by
  have hf : Table.forms i.cls = some (Families.Sctrl.sopp "s_cbranch_scc0" sCbranchScc0Sopp) := by
    rw [hc]; exact Sctrl.forms_of_sctrl rfl
  have h := issue_condBranch ((! ·) <$> sccP) hd hf rfl rfl (Bool.and_false _) rfl rfl hp hiss
  rwa [Rd.run_map, sccP_run] at h

/-- `s_cbranch_scc1` (class 79) at issue: taken iff SCC is 1. -/
theorem issue_scc1 {w : Array (BitVec 32)} {s : WaveState c} {i : Decode.DecodedInst}
    {n : Nat} (hd : Decode.decodeWindow w = .ok (i, n)) (hc : i.cls = 79)
    (hp : (preserveSccP true (dstOperandsMeta i)).run (readLoc s) = false)
    (hiss : Step.issuable s = true) :
    issueStep c Table.forms w s = .next (branchPost s s.readScc (Cdna4.fieldOf i "simm16") n) := by
  have hf : Table.forms i.cls = some (Families.Sctrl.sopp "s_cbranch_scc1" sCbranchScc1Sopp) := by
    rw [hc]; exact Sctrl.forms_of_sctrl rfl
  have h := issue_condBranch sccP hd hf rfl rfl (Bool.and_false _) rfl rfl hp hiss
  rwa [sccP_run] at h

end RjIsa.Logic.WaveSctrl
