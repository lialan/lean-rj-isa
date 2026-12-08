-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Wave
import RjIsa.Verify.ExecPilot

/-!
# The program logic on the pilot issue step

`issueStep` is the issue step of plan §2.4 (`RjIsa.Step.issue`) as a machine step:

* an issue that cancels the dispatch (an instruction execution error) is a modeled `error`;
* a model gap of the issue step (a decode failure, an uncovered class, a gap of the body, ALU
  exception delivery) is a `gap` at the state that could not be issued;
* every other issue continues (`next`).

`machine c` is the wave machine of a region over it (`RjIsa.Logic.Wave.machine`). The pilot
issue step has no branches and no `s_endpgm`, so its regions are straight-line; real loops wait
for the scalar control-flow family (U-SCTRL).

The bridge from issue to the callback-boundary lemmas of the pilot (`RjIsa.Verify.ExecPilot`):
`issue_alu` says that when the window decodes to a covered class that VSKIP does not skip, and the
locked body yields writes without an error and without ALU causes, issue applies the writes to
the pre-issue state (`issuePre`: error cleared, pending causes cleared) and advances the PC by the
instruction size. `issue_vskip` is the VSKIP path.
-/

namespace RjIsa.Logic.WavePilot

open RjIsa.Operand RjIsa.Exec

variable {c : WaveConfig}

/-- The pilot issue step as a machine step. -/
def issueStep (c : WaveConfig) (w : Array (BitVec 32)) (s : WaveState c) :
    Logic.Step (WaveState c) :=
  match RjIsa.Step.issue c w s with
  | .done t fx _ => if fx.cancelled then .error t else .next t
  | .gap _ => .gap s

/-- The wave machine of a region on the pilot issue step. -/
abbrev machine (c : WaveConfig) : Machine (Array (BitVec 32)) (WaveState c) (BitVec 64) :=
  Wave.machine c (issueStep c)

/-- The state the locked body runs on at issue: the error and the pending ALU causes cleared. -/
def issuePre (s : WaveState c) : WaveState c :=
  { s.clearExecError with trap := { s.clearExecError.trap with pendingAluCauses := 0 } }

theorem readCell_issuePre (s : WaveState c) (x : Cell) : (issuePre s).readCell x = s.readCell x := by
  cases x <;> rfl

theorem readLoc_issuePre (s : WaveState c) : readLoc (issuePre s) = readLoc s := by
  funext l
  cases l with
  | cell x => exact congrArg (fun v => v.setWidth 64) (readCell_issuePre s x)
  | _ => rfl

theorem execError_writeCell (s : WaveState c) (x : Cell) (v : BitVec 32) :
    (s.writeCell x v).execError = s.execError := by
  cases x <;> rfl

theorem trap_writeCell (s : WaveState c) (x : Cell) (v : BitVec 32) :
    (s.writeCell x v).trap = s.trap := by
  cases x <;> rfl

/-- Writes without an error report leave no error on a state without one. -/
theorem execError_applyWrites {s : WaveState c} {ws : List Write} (hf : failed ws = false)
    (hs : s.execError = none) : (applyWrites s ws).execError = none := by
  induction ws generalizing s with
  | nil => exact hs
  | cons w ws ih =>
    simp only [failed, List.any_cons, Bool.or_eq_false_iff] at hf
    rw [applyWrites_cons]
    refine ih (by simpa [failed] using hf.2) ?_
    cases w with
    | bits x mask v => simp only [applyWrite]; rw [execError_writeCell]; exact hs
    | error e => simp [Write.isError] at hf
    | clearError => rfl

/-- Writes do not touch the trap state. -/
theorem trap_applyWrites (s : WaveState c) (ws : List Write) :
    (applyWrites s ws).trap = s.trap := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [applyWrites_cons, ih]
    cases w with
    | bits x mask v => simp only [applyWrite]; rw [trap_writeCell]
    | error e => rfl
    | clearError => rfl

/-- The post-state of a successful ALU issue. -/
def issuePost (s : WaveState c) (ws : List Write) (n : Nat) : WaveState c :=
  { Step.raiseAluCauses (applyWrites (issuePre s) ws) 0 with pc := s.pc + BitVec.ofNat 64 (4 * n) }

/-- The ALU issue path: a covered class that VSKIP does not skip, whose locked body yields writes
without an error report and without ALU causes, continues in `issuePost`. -/
theorem issue_alu {w : Array (BitVec 32)} {s : WaveState c} {i : Decode.DecodedInst} {n : Nat}
    {f : Cdna4.Form} {r : Result} (hd : Decode.decodeWindow w = .ok (i, n))
    (hf : Cdna4.forms i.cls = some f) (hskip : (s.mode.getLsbD Step.vskipBit && f.vskip) = false)
    (hr : (ExceptT.run (Step.lockedBody c f i)).run (readLoc s) = .ok r)
    (hc : r.causes = 0) (hnoerr : failed r.writes = false) :
    issueStep c w s = .next (issuePost s r.writes n) := by
  have hrun : runBody (Step.lockedBody c f i) (issuePre s) = .ok (applyWrites (issuePre s) r.writes, r) := by
    simp only [runBody, readLoc_issuePre, hr]
  have herr : (Step.raiseAluCauses (applyWrites (issuePre s) r.writes) 0).execError = none :=
    execError_applyWrites hnoerr rfl
  have hpend : (Step.raiseAluCauses (applyWrites (issuePre s) r.writes) 0).trap.pendingAluCauses
      = 0 := by
    simp [Step.raiseAluCauses, trap_applyWrites, issuePre, WaveState.clearExecError]
  have hskip' : ((s.clearExecError).mode.getLsbD Step.vskipBit && f.vskip) = false := hskip
  unfold issueStep Step.issue
  simp only [hd, hf, hskip', Bool.false_eq_true, ↓reduceIte]
  rw [show ({ s.clearExecError with trap := { s.clearExecError.trap with pendingAluCauses := 0 } } :
    WaveState c) = issuePre s from rfl, hrun]
  have hz : ∀ x : BitVec 32, (0 &&& x != 0) = false := by intro x; simp
  simp only [hc, herr, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hpend, hz, issuePost]
  rfl

/-- The VSKIP path: a VSKIP-affected class under MODE.VSKIP only advances the PC. -/
theorem issue_vskip {w : Array (BitVec 32)} {s : WaveState c} {i : Decode.DecodedInst} {n : Nat}
    {f : Cdna4.Form} (hd : Decode.decodeWindow w = .ok (i, n)) (hf : Cdna4.forms i.cls = some f)
    (hskip : (s.mode.getLsbD Step.vskipBit && f.vskip) = true) :
    issueStep c w s = .next { s.clearExecError with pc := s.pc + BitVec.ofNat 64 (4 * n) } := by
  have hskip' : ((s.clearExecError).mode.getLsbD Step.vskipBit && f.vskip) = true := hskip
  unfold issueStep Step.issue
  simp only [hd, hf, hskip', ↓reduceIte, Bool.false_eq_true]
  rfl

end RjIsa.Logic.WavePilot
