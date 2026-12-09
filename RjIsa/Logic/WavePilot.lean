-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Wave
import RjIsa.Exec.Table
import RjIsa.Verify.ExecPilot

/-!
# The program logic on the pilot issue step

`issueStep c table` is the issue step of plan §2.4 (`RjIsa.Step.issue` over a class table) as a
machine step:

* an issue that cancels the dispatch (an instruction execution error) is a modeled `error`;
* a model gap of the issue step (a decode failure, an uncovered class, a gap of the body, ALU
  exception delivery) is a `gap` at the state that could not be issued;
* every other issue continues (`next`).

`machine c table` is the wave machine of a region over it (`RjIsa.Logic.Wave.machine`); the table
defaults to the production table `RjIsa.Exec.Table.forms` (the one the O1 executor and the FFI
backend run). The issue step has no branches and no `s_endpgm` yet, so its regions are
straight-line; real loops wait for the scalar control-flow unit (p2-sctrl).

The bridge from issue to the callback-boundary lemmas of the pilot (`RjIsa.Verify.ExecPilot`):

* `issue_alu`: when the window decodes to a covered class that VSKIP does not skip, and the locked
  body yields writes without an error and without ALU causes, issue applies the writes to the
  pre-issue state (`issuePre`: error cleared, pending causes cleared) and advances the PC by the
  instruction size (`issuePost`). `issue_vskip` is the VSKIP path.
* `issue_next_agree`: every `next` issue of a class whose callback writes only within `P` changes
  no location outside `P`, STATUS and the PC. This turns a per-form frame lemma of the pilot
  (`sAddU32Sop2_frame`, `vMovB32Vop1_frame`, ...) into the `Modifies` premise of the frame rule.
-/

namespace RjIsa.Logic.WavePilot

open RjIsa.Operand RjIsa.Exec

variable {c : WaveConfig}

/-- The issue step over `table` as a machine step. -/
def issueStep (c : WaveConfig) (table : Nat → Option Cdna4.Form) (w : Array (BitVec 32))
    (s : WaveState c) : Logic.Step (WaveState c) :=
  match RjIsa.Step.issue c w s table with
  | .done t fx _ => if fx.cancelled then .error t else .next t
  | .gap _ => .gap s

/-- The wave machine of a region on the issue step over `table` (the production table by
default). -/
abbrev machine (c : WaveConfig) (table : Nat → Option Cdna4.Form := Table.forms) :
    Machine (Array (BitVec 32)) (WaveState c) (BitVec 64) :=
  Wave.machine c (issueStep c table)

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

theorem readLoc_clearExecError (s : WaveState c) : readLoc s.clearExecError = readLoc s := by
  funext l
  cases l with
  | cell x => simp
  | _ => rfl

theorem readLoc_raiseAluCauses (t : WaveState c) (causes : BitVec 32) :
    readLoc (Step.raiseAluCauses t causes) = readLoc t := by
  funext l
  cases l with
  | cell x => exact congrArg (fun v => v.setWidth 64) (readCell_raiseAluCauses t causes x)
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

/-- `execute_instruction_locked` with no discard and no SCC restore: the body's writes after the
error clear. -/
theorem lockedX_run (isValu isSalu : Bool) (dsts : List Opnd) (body : Body)
    (g : Loc → BitVec 64) (r : Result)
    (hd : (discardsValuResultP c isValu dsts).run g = false)
    (hp : (preserveSccP isSalu dsts).run g = false)
    (hb : (ExceptT.run body).run g = .ok r) :
    (ExceptT.run (Step.lockedX c isValu isSalu dsts body)).run g =
      .ok { r with writes := .clearError :: r.writes } := by
  simp only [Step.lockedX, run_bindX, run_liftRd, hd, hp, hb, Bool.false_eq_true, ↓reduceIte,
    run_pureX]
  simp

/-- The post-state of a successful ALU issue. -/
def issuePost (s : WaveState c) (ws : List Write) (n : Nat) : WaveState c :=
  { Step.raiseAluCauses (applyWrites (issuePre s) ws) 0 with pc := s.pc + BitVec.ofNat 64 (4 * n) }

theorem issuePost_pc (s : WaveState c) (ws : List Write) (n : Nat) :
    (issuePost s ws n).pc = s.pc + BitVec.ofNat 64 (4 * n) := rfl

/-- A cell other than the PC after a successful ALU issue: the writes applied to the pre-issue
state. -/
theorem readCell_issuePost (s : WaveState c) (ws : List Write) (n : Nat) {x : Cell}
    (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (issuePost s ws n).readCell x = (applyWrites (issuePre s) ws).readCell x := by
  cases x <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

/-- A cell outside the writes and the PC keeps its value across a successful ALU issue. -/
theorem readCell_issuePost_of (s : WaveState c) (ws : List Write) (n : Nat) {x : Cell}
    (hx : Loc.cell x ∉ writeSet ws) (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (issuePost s ws n).readCell x = s.readCell x := by
  rw [readCell_issuePost s ws n h1 h2, readCell_applyWrites hx, readCell_issuePre]

/-- The ALU issue path: a covered class that VSKIP does not skip, whose locked body yields writes
without an error report and without ALU causes, continues in `issuePost`. -/
theorem issue_alu {table : Nat → Option Cdna4.Form} {w : Array (BitVec 32)} {s : WaveState c}
    {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form} {r : Result}
    (hd : Decode.decodeWindow w = .ok (i, n)) (hf : table i.cls = some f)
    (hskip : (s.mode.getLsbD Step.vskipBit && f.vskip) = false)
    (hr : (ExceptT.run (Step.lockedBody c f i)).run (readLoc s) = .ok r)
    (hc : r.causes = 0) (hnoerr : failed r.writes = false) :
    issueStep c table w s = .next (issuePost s r.writes n) := by
  have hrun : runBody (Step.lockedBody c f i) (issuePre s) =
      .ok (applyWrites (issuePre s) r.writes, r) := by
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
theorem issue_vskip {table : Nat → Option Cdna4.Form} {w : Array (BitVec 32)} {s : WaveState c}
    {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form}
    (hd : Decode.decodeWindow w = .ok (i, n)) (hf : table i.cls = some f)
    (hskip : (s.mode.getLsbD Step.vskipBit && f.vskip) = true) :
    issueStep c table w s = .next { s.clearExecError with pc := s.pc + BitVec.ofNat 64 (4 * n) } := by
  have hskip' : ((s.clearExecError).mode.getLsbD Step.vskipBit && f.vskip) = true := hskip
  unfold issueStep Step.issue
  simp only [hd, hf, hskip', ↓reduceIte, Bool.false_eq_true]
  rfl

/-- The PC cells. -/
def PcLoc (l : Loc) : Prop := l = .cell .pcLo ∨ l = .cell .pcHi

/-- A `next` issue changes no location outside the callback's write footprint `P`, STATUS (the
SCC the locked body may restore) and the PC. -/
theorem issue_next_agree {table : Nat → Option Cdna4.Form} {w : Array (BitVec 32)}
    {s t : WaveState c} {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form} (P : Loc → Prop)
    (hd : Decode.decodeWindow w = .ok (i, n)) (hf : table i.cls = some f)
    (hP : ∀ r, (ExceptT.run (f.callback c i)).run (readLoc s) = .ok r →
      ∀ x ∈ writeSet r.writes, P x)
    (h : issueStep c table w s = .next t) :
    Agree (readLoc (c := c)) (fun x => (P x ∨ x = .cell .status) ∨ PcLoc x) s t := by
  unfold issueStep Step.issue at h
  simp only [hd, hf] at h
  by_cases hsk : ((s.clearExecError).mode.getLsbD Step.vskipBit && f.vskip) = true
  · simp only [hsk, ↓reduceIte, Logic.Step.next.injEq, Bool.false_eq_true] at h
    subst h
    intro l hl
    refine Eq.trans ?_ (Wave.agree_setPc s.clearExecError
      (s.clearExecError.pc + BitVec.ofNat 64 (4 * n)) l (fun h => hl (.inr h)))
    rw [readLoc_clearExecError]
  · simp only [hsk, Bool.false_eq_true, ↓reduceIte] at h
    rw [show ({ s.clearExecError with trap := { s.clearExecError.trap with pendingAluCauses := 0 } } :
      WaveState c) = issuePre s from rfl] at h
    cases hrun : runBody (Step.lockedBody c f i) (issuePre s) with
    | error g => simp [hrun] at h
    | ok p =>
      obtain ⟨t', r⟩ := p
      obtain ⟨hr, rfl⟩ := runBody_ok_iff.1 hrun
      simp only [hrun] at h
      by_cases he :
          (Step.raiseAluCauses (applyWrites (issuePre s) r.writes) r.causes).execError.isSome = true
      · simp [he] at h
      · by_cases hg : ((Step.raiseAluCauses (applyWrites (issuePre s) r.writes)
              r.causes).trap.pendingAluCauses &&&
            (Step.raiseAluCauses (applyWrites (issuePre s) r.writes) r.causes).aluExceptionTrapEnables
              != 0) = true
        · simp only [he, hg, Bool.false_eq_true, ↓reduceIte] at h
          simp at h
        · simp only [he, hg, Bool.false_eq_true, ↓reduceIte, Logic.Step.next.injEq] at h
          subst h
          rw [readLoc_issuePre] at hr
          have hw := lockedX_frame c _ _ _ _ _ P r hP hr
          intro l hl
          refine Eq.trans ?_ (Wave.agree_setPc
            (Step.raiseAluCauses (applyWrites (issuePre s) r.writes) r.causes)
            ((issuePre s).pc + BitVec.ofNat 64 (4 * n)) l (fun h => hl (.inr h)))
          rw [readLoc_raiseAluCauses, readLoc_applyWrites, readLoc_issuePre]
          intro hm
          exact hl (.inl (hw l hm))

end RjIsa.Logic.WavePilot
