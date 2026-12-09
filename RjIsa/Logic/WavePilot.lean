-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Wave
import RjIsa.Exec.Table
import RjIsa.Verify.ExecPilot

/-!
# The program logic on the issue step

`issueStep c table` is the issue step of plan §2.4 (`RjIsa.Step.issue` over a class table) as a
machine step:

* an issue that cancels the dispatch (an instruction execution error) is a modeled `error`;
* an issue that ends the program (`s_endpgm`, a null indirect target) with the wave halted is a
  `halt`;
* a trap-handler entry (`s_trap` with a handler) is a `fault`;
* an issue after which the wave cannot issue right away (`RjIsa.Step.issuable`: WAITCNT, BARRIER,
  ENDING, a STATUS or debugger halt) is a `stall`;
* a model gap of the issue step (a decode failure, an uncovered class, a gap of the body, ALU
  exception delivery) is a `gap` at the state that could not be issued;
* every other issue continues (`next`), including taken and not-taken branches.

`machine c table` is the wave machine of a region over it (`RjIsa.Logic.Wave.machine`); the table
defaults to the production table `RjIsa.Exec.Table.forms` (the one the O1 executor and the FFI
backend run).

The bridge from issue to the callback-boundary lemmas (`RjIsa.Verify.ExecPilot`):

* `issue_body`: when the window decodes to a covered class that is neither a software trap nor an
  indirect PC write and that VSKIP does not skip, and the locked body yields writes without an
  error and without ALU causes, issue continues in `bodyPost`: the writes on the pre-issue state
  (`issuePre`: error cleared, pending causes cleared), then the body's events, then the PC
  advanced by the instruction size from where the writes left it, provided that state can issue.
  A branch writes its target minus the size, so `bodyPost` is at the target.
* `issue_alu`: the special case of a body without events and without PC writes (`issuePost`, the
  PC advanced from the instruction). `issue_vskip` is the VSKIP path.
* `issue_next_agree`: every `next` issue of a class whose callback writes only within `P` and has
  no events changes no location outside `P`, STATUS and the PC. This turns a per-form frame lemma
  of the pilot (`sAddU32Sop2_frame`, `vMovB32Vop1_frame`, ...) into the `Modifies` premise of the
  frame rule.
-/

namespace RjIsa.Logic.WavePilot

open RjIsa.Operand RjIsa.Exec

variable {c : WaveConfig}

/-- The issue step over `table` as a machine step. -/
def issueStep (c : WaveConfig) (table : Nat → Option Cdna4.Form) (w : Array (BitVec 32))
    (s : WaveState c) : Logic.Step (WaveState c) :=
  match RjIsa.Step.issue c w s table with
  | .done t fx _ =>
    if fx.cancelled then .error t
    else if fx.halted then .halt t
    else if fx.trapEntries != 0 then .fault t
    else if RjIsa.Step.issuable t then .next t
    else .stall t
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

theorem run_writeCell (s : WaveState c) (x : Cell) (v : BitVec 32) :
    (s.writeCell x v).run = s.run := by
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

/-- Writes do not touch the run state. -/
theorem run_applyWrites (s : WaveState c) (ws : List Write) :
    (applyWrites s ws).run = s.run := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih =>
    rw [applyWrites_cons, ih]
    cases w with
    | bits x mask v => simp only [applyWrite]; rw [run_writeCell]
    | error e => rfl
    | clearError => rfl

/-- The PC is the pair of its cells. -/
theorem pc_eq_cells (s : WaveState c) : s.pc = pack (s.readCell .pcHi) (s.readCell .pcLo) :=
  (pack_hi_lo s.pc).symm

/-- Writes outside the PC cells keep the PC. -/
theorem pc_applyWrites_of {s : WaveState c} {ws : List Write}
    (h : ∀ x ∈ writeSet ws, ¬ (x = .cell .pcLo ∨ x = .cell .pcHi)) :
    (applyWrites s ws).pc = s.pc := by
  rw [pc_eq_cells (applyWrites s ws), pc_eq_cells s,
    readCell_applyWrites (fun hx => h _ hx (.inr rfl)),
    readCell_applyWrites (fun hx => h _ hx (.inl rfl))]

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

/-- `execute_instruction_locked` adds no events to its body's. -/
theorem lockedX_events (isValu isSalu : Bool) (dsts : List Opnd) (body : Body)
    (g : Loc → BitVec 64) (r : Result)
    (hb : ∀ r', (ExceptT.run body).run g = .ok r' → r'.events = [])
    (h : (ExceptT.run (Step.lockedX c isValu isSalu dsts body)).run g = .ok r) :
    r.events = [] := by
  simp only [Step.lockedX, run_bindX, run_liftRd, runX_ite, run_pureX] at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h; rfl
  · split at h
    · rename_i r' hr'
      simp only [Except.ok.injEq] at h; subst h
      exact hb r' hr'
    · cases h

/-- Whether a wave is paused depends only on the halt flags, the handler flag and STATUS bits 5,
13 and 23. -/
theorem debugPaused_congr {s t : WaveState c}
    (h1 : t.trap.debugHalted = s.trap.debugHalted)
    (h2 : t.trap.debugSuspended = s.trap.debugSuspended)
    (h3 : t.trap.runtimeSuspended = s.trap.runtimeSuspended)
    (h4 : t.trap.inTrapHandler = s.trap.inTrapHandler)
    (h5 : t.status.getLsbD 5 = s.status.getLsbD 5)
    (h13 : t.status.getLsbD 13 = s.status.getLsbD 13)
    (h23 : t.status.getLsbD 23 = s.status.getLsbD 23) :
    t.debugPaused = s.debugPaused := by
  (simp only [WaveState.debugPaused, WaveState.debugStopped, WaveState.statusHaltBit,
    WaveState.statusFatalHaltBit, WaveState.statusPrivBit, h1, h2, h3, h4, h5, h13, h23]) <;> rfl

/-- Issuability depends only on the run state and on what `debugPaused` reads. -/
theorem issuable_congr {s t : WaveState c} (hr : t.run = s.run)
    (h1 : t.trap.debugHalted = s.trap.debugHalted)
    (h2 : t.trap.debugSuspended = s.trap.debugSuspended)
    (h3 : t.trap.runtimeSuspended = s.trap.runtimeSuspended)
    (h4 : t.trap.inTrapHandler = s.trap.inTrapHandler)
    (h5 : t.status.getLsbD 5 = s.status.getLsbD 5)
    (h13 : t.status.getLsbD 13 = s.status.getLsbD 13)
    (h23 : t.status.getLsbD 23 = s.status.getLsbD 23) :
    Step.issuable t = Step.issuable s := by
  simp only [Step.issuable, hr, debugPaused_congr h1 h2 h3 h4 h5 h13 h23]

theorem isHalted_of_issuable {s : WaveState c} (h : Step.issuable s = true) :
    s.isHalted = false := by
  simp only [Step.issuable, Bool.and_eq_true, beq_iff_eq] at h
  simp [WaveState.isHalted, h.1]

/-- The post-state of an issue that runs a body with result `r`: its writes on the pre-issue
state, its causes and events, and the PC advanced by the size from where the writes left it. -/
def bodyPost (s : WaveState c) (r : Result) (n : Nat) : WaveState c :=
  let t := Step.afterBody (applyWrites (issuePre s) r.writes) r
  { t with pc := t.pc + BitVec.ofNat 64 (4 * n) }

theorem bodyPost_pc (s : WaveState c) (r : Result) (n : Nat) :
    (bodyPost s r n).pc = (applyWrites (issuePre s) r.writes).pc + BitVec.ofNat 64 (4 * n) := by
  show (Step.afterBody (applyWrites (issuePre s) r.writes) r).pc + _ = _
  rw [Step.afterBody, pc_applyEvents]
  rfl

/-- A cell other than the PC after a body's issue: the writes applied to the pre-issue state. -/
theorem readCell_bodyPost (s : WaveState c) (r : Result) (n : Nat) {x : Cell}
    (h1 : x ≠ .pcLo) (h2 : x ≠ .pcHi) :
    (bodyPost s r n).readCell x = (applyWrites (issuePre s) r.writes).readCell x := by
  have : (bodyPost s r n).readCell x = (Step.afterBody (applyWrites (issuePre s) r.writes) r).readCell x := by
    cases x <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
  rw [this, Step.afterBody, readCell_applyEvents, readCell_raiseAluCauses]

/-- The plain issue path runs the locked body on the pre-issue state. -/
theorem issue_eq_execute {table : Nat → Option Cdna4.Form} {w : Array (BitVec 32)}
    {s : WaveState c} {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form}
    (hd : Decode.decodeWindow w = .ok (i, n)) (hf : table i.cls = some f)
    (htrap : f.softwareTrap = false) (hind : f.indirectPc = false)
    (hskip : (s.mode.getLsbD Step.vskipBit && f.vskip) = false) :
    Step.issue c w s table = Step.execute c f i (issuePre s) (BitVec.ofNat 64 (4 * n)) := by
  have hskip' : ((s.clearExecError).mode.getLsbD Step.vskipBit && f.vskip) = false := hskip
  unfold Step.issue
  simp only [hd, hf, htrap, hind, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hskip']
  rfl

/-- The tail of an issue without an error, a halt or enabled ALU causes advances the PC. -/
theorem finish_next {s t : WaveState c} {size : BitVec 64} {r : Result}
    (he : (Step.afterBody t r).execError = none) (hh : (Step.afterBody t r).isHalted = false)
    (hp : (Step.afterBody t r).trap.pendingAluCauses &&&
      (Step.afterBody t r).aluExceptionTrapEnables = 0) :
    ∃ fx, Step.finish s size t r =
        .done { Step.afterBody t r with pc := (Step.afterBody t r).pc + size } fx r.allow ∧
      fx.cancelled = false ∧ fx.halted = false ∧ fx.trapEntries = 0 := by
  unfold Step.finish
  simp only [he, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hh, hp, bne_self_eq_false]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- An issue that neither cancels, halts nor enters the trap handler continues when the wave can
issue. -/
theorem issueStep_of_done {table : Nat → Option Cdna4.Form} {w : Array (BitVec 32)}
    {s u : WaveState c} {fx : Effects} {al : List Allow}
    (h : Step.issue c w s table = .done u fx al) (hc : fx.cancelled = false)
    (hh : fx.halted = false) (ht : fx.trapEntries = 0) (hi : Step.issuable u = true) :
    issueStep c table w s = .next u := by
  unfold issueStep
  rw [h]
  simp [hc, hh, ht, hi]

/-- The plain issue path: a covered class that is neither a software trap nor an indirect PC
write, that VSKIP does not skip, and whose locked body yields writes without an error report and
without ALU causes, continues in `bodyPost` when that state can issue. -/
theorem issue_body {table : Nat → Option Cdna4.Form} {w : Array (BitVec 32)} {s : WaveState c}
    {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form} {r : Result}
    (hd : Decode.decodeWindow w = .ok (i, n)) (hf : table i.cls = some f)
    (htrap : f.softwareTrap = false) (hind : f.indirectPc = false)
    (hskip : (s.mode.getLsbD Step.vskipBit && f.vskip) = false)
    (hr : (ExceptT.run (Step.lockedBody c f i)).run (readLoc s) = .ok r)
    (hc : r.causes = 0) (hnoerr : failed r.writes = false)
    (hiss : Step.issuable (bodyPost s r n) = true) :
    issueStep c table w s = .next (bodyPost s r n) := by
  have hrun : runBody (Step.lockedBody c f i) (issuePre s) =
      .ok (applyWrites (issuePre s) r.writes, r) := by
    simp only [runBody, readLoc_issuePre, hr]
  have herr : (Step.afterBody (applyWrites (issuePre s) r.writes) r).execError = none := by
    rw [Step.afterBody, execError_applyEvents]
    exact execError_applyWrites hnoerr rfl
  have hhalt : (Step.afterBody (applyWrites (issuePre s) r.writes) r).isHalted = false :=
    isHalted_of_issuable (s := bodyPost s r n) hiss
  have hpend : (Step.afterBody (applyWrites (issuePre s) r.writes) r).trap.pendingAluCauses &&&
      (Step.afterBody (applyWrites (issuePre s) r.writes) r).aluExceptionTrapEnables = 0 := by
    rw [Step.afterBody, pendingAluCauses_applyEvents]
    simp [Step.raiseAluCauses, trap_applyWrites, issuePre, WaveState.clearExecError, hc]
  obtain ⟨fx, hfin, h1, h2, h3⟩ :=
    finish_next (s := issuePre s) (size := BitVec.ofNat 64 (4 * n)) herr hhalt hpend
  refine issueStep_of_done (fx := { fx with events := Glue.Diag.staticUb i ++ fx.events })
    (al := r.allow) ?_ h1 h2 h3 hiss
  rw [issue_eq_execute hd hf htrap hind hskip, Step.execute, hrun]
  exact congrArg (Step.withStatic i) hfin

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

/-- The PC cells. -/
def PcLoc (l : Loc) : Prop := l = .cell .pcLo ∨ l = .cell .pcHi

/-- Without events and PC writes, `bodyPost` is `issuePost`. -/
theorem bodyPost_eq_issuePost {s : WaveState c} {r : Result} (n : Nat) (hc : r.causes = 0)
    (hev : r.events = []) (hpc : ∀ x ∈ writeSet r.writes, ¬ PcLoc x) :
    bodyPost s r n = issuePost s r.writes n := by
  have hp : (applyWrites (issuePre s) r.writes).pc = s.pc := pc_applyWrites_of hpc
  simp only [bodyPost, issuePost, Step.afterBody, hev, hc, applyEvents_nil]
  rw [show (Step.raiseAluCauses (applyWrites (issuePre s) r.writes) 0).pc =
    (applyWrites (issuePre s) r.writes).pc from rfl, hp]

/-- Issuability after an ALU issue is decided by the run state, the trap flags and STATUS bits 5,
13 and 23 of the written state. -/
theorem issuable_issuePost {s : WaveState c} {ws : List Write} (n : Nat)
    (h5 : (applyWrites (issuePre s) ws).status.getLsbD 5 = s.status.getLsbD 5)
    (h13 : (applyWrites (issuePre s) ws).status.getLsbD 13 = s.status.getLsbD 13)
    (h23 : (applyWrites (issuePre s) ws).status.getLsbD 23 = s.status.getLsbD 23) :
    Step.issuable (issuePost s ws n) = Step.issuable s := by
  have ht := trap_applyWrites (issuePre s) ws
  refine issuable_congr (run_applyWrites (issuePre s) ws) ?_ ?_ ?_ ?_ h5 h13 h23 <;>
    simp only [issuePost, Step.raiseAluCauses, ht] <;> rfl

/-- The ALU issue path: a covered class that is neither a software trap nor an indirect PC write,
that VSKIP does not skip, whose locked body yields writes without an error report, ALU causes,
events or PC writes, continues in `issuePost` when that state can issue. -/
theorem issue_alu {table : Nat → Option Cdna4.Form} {w : Array (BitVec 32)} {s : WaveState c}
    {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form} {r : Result}
    (hd : Decode.decodeWindow w = .ok (i, n)) (hf : table i.cls = some f)
    (htrap : f.softwareTrap = false) (hind : f.indirectPc = false)
    (hskip : (s.mode.getLsbD Step.vskipBit && f.vskip) = false)
    (hr : (ExceptT.run (Step.lockedBody c f i)).run (readLoc s) = .ok r)
    (hc : r.causes = 0) (hnoerr : failed r.writes = false) (hev : r.events = [])
    (hpc : ∀ x ∈ writeSet r.writes, ¬ PcLoc x)
    (hiss : Step.issuable (issuePost s r.writes n) = true) :
    issueStep c table w s = .next (issuePost s r.writes n) := by
  rw [← bodyPost_eq_issuePost n hc hev hpc] at hiss ⊢
  exact issue_body hd hf htrap hind hskip hr hc hnoerr hiss

/-- The VSKIP path: a VSKIP-affected class under MODE.VSKIP only advances the PC. -/
theorem issue_vskip {table : Nat → Option Cdna4.Form} {w : Array (BitVec 32)} {s : WaveState c}
    {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form}
    (hd : Decode.decodeWindow w = .ok (i, n)) (hf : table i.cls = some f)
    (htrap : f.softwareTrap = false)
    (hskip : (s.mode.getLsbD Step.vskipBit && f.vskip) = true)
    (hiss : Step.issuable s = true) :
    issueStep c table w s = .next { s.clearExecError with pc := s.pc + BitVec.ofNat 64 (4 * n) } := by
  have hskip' : ((s.clearExecError).mode.getLsbD Step.vskipBit && f.vskip) = true := hskip
  have hiss' : Step.issuable
      { s.clearExecError with pc := s.clearExecError.pc + BitVec.ofNat 64 (4 * n) } = true := hiss
  unfold issueStep Step.issue
  simp only [hd, hf, htrap, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hskip', hiss',
    bne_self_eq_false]
  rfl

/-- A `next` issue is a `done` issue that neither cancelled nor halted. -/
theorem issueStep_next {table : Nat → Option Cdna4.Form} {w : Array (BitVec 32)}
    {s t : WaveState c} (h : issueStep c table w s = .next t) :
    ∃ fx al, Step.issue c w s table = .done t fx al ∧ fx.cancelled = false ∧
      fx.halted = false := by
  unfold issueStep at h
  split at h
  · rename_i t' fx al he
    by_cases h1 : fx.cancelled = true
    · simp [h1] at h
    · by_cases h2 : fx.halted = true
      · simp [h1, h2] at h
      · by_cases h3 : (fx.trapEntries != 0) = true
        · simp [h1, h2, h3] at h
        · by_cases h4 : Step.issuable t' = true
          · simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte, Logic.Step.next.injEq] at h
            subst h
            exact ⟨fx, al, he, by simpa using h1, by simpa using h2⟩
          · simp [h1, h2, h3, h4] at h
  · cases h

/-- The tail of an issue that neither cancelled nor halted advanced the PC of the body's
post-state. -/
theorem finish_eq_done {s t u : WaveState c} {size : BitVec 64} {r : Result} {fx : Effects}
    {al : List Allow} (h : Step.finish s size t r = .done u fx al) (hc : fx.cancelled = false)
    (hh : fx.halted = false) :
    u = { Step.afterBody t r with pc := (Step.afterBody t r).pc + size } := by
  unfold Step.finish at h
  by_cases he : (Step.afterBody t r).execError.isSome = true
  · simp only [he, ↓reduceIte, Outcome.done.injEq] at h
    obtain ⟨-, rfl, -⟩ := h
    simp at hc
  · by_cases hh' : (Step.afterBody t r).isHalted = true
    · simp only [he, hh', Bool.false_eq_true, ↓reduceIte, Outcome.done.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      simp at hh
    · by_cases hg : ((Step.afterBody t r).trap.pendingAluCauses &&&
          (Step.afterBody t r).aluExceptionTrapEnables != 0) = true
      · simp only [he, hh', Bool.false_eq_true, ↓reduceIte] at h
        simp only [hg, ↓reduceIte] at h
        cases h
      · simp only [he, hh', Bool.false_eq_true, ↓reduceIte] at h
        simp only [hg, Bool.false_eq_true, ↓reduceIte, Outcome.done.injEq] at h
        exact h.1.symm

/-- The static diagnostics (`Step.withStatic`) change only an outcome's events. -/
theorem withStatic_done {i : Decode.DecodedInst} {o : Exec.Outcome c} {t : WaveState c}
    {fx : Effects} {al : List Allow} (h : Step.withStatic i o = .done t fx al) :
    ∃ fx', o = Exec.Outcome.done t fx' al ∧ fx'.cancelled = fx.cancelled ∧
      fx'.halted = fx.halted := by
  cases o with
  | gap g => simp [Step.withStatic] at h
  | done t' fx' al' =>
    simp only [Step.withStatic, Exec.Outcome.done.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fx', rfl, rfl, rfl⟩

/-- `withStatic` only puts the static diagnostics in front of a finished outcome's events. -/
theorem withStatic_done_events {i : Decode.DecodedInst} {o : Exec.Outcome c} {t : WaveState c}
    {fx : Effects} {al : List Allow} (h : Step.withStatic i o = .done t fx al) :
    ∃ fx', o = Exec.Outcome.done t fx' al ∧ fx.events = Glue.Diag.staticUb i ++ fx'.events := by
  cases o with
  | gap g => simp [Step.withStatic] at h
  | done t' fx' al' =>
    simp only [Step.withStatic, Exec.Outcome.done.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fx', rfl, rfl⟩

/-- The static diagnostics are no clock reads. -/
theorem clockReads_staticUb (i : Decode.DecodedInst) (es : List Event) :
    Step.clockReads (Glue.Diag.staticUb i ++ es) = Step.clockReads es := by
  have h : Glue.Diag.staticUb i = [] ∨
      Glue.Diag.staticUb i = Glue.Diag.ub Glue.Diag.mfmaBroadcast := by
    unfold Glue.Diag.staticUb
    split
    · exact .inl rfl
    · dsimp only
      split
      · exact .inr rfl
      · exact .inl rfl
  rcases h with h | h <;> rw [h] <;> simp [Step.clockReads, Glue.Diag.ub]

/-- A `next` issue changes no location outside the callback's write footprint `P`, STATUS (the
SCC the locked body may restore) and the PC, for a class that is neither a software trap nor an
indirect PC write and whose locked body has no events. -/
theorem issue_next_agree {table : Nat → Option Cdna4.Form} {w : Array (BitVec 32)}
    {s t : WaveState c} {i : Decode.DecodedInst} {n : Nat} {f : Cdna4.Form} (P : Loc → Prop)
    (hd : Decode.decodeWindow w = .ok (i, n)) (hf : table i.cls = some f)
    (htrap : f.softwareTrap = false) (hind : f.indirectPc = false)
    (hP : ∀ r, (ExceptT.run (f.callback c i)).run (readLoc s) = .ok r →
      ∀ x ∈ writeSet r.writes, P x)
    (hE : ∀ r, (ExceptT.run (Step.lockedBody c f i)).run (readLoc s) = .ok r → r.events = [])
    (h : issueStep c table w s = .next t) :
    Agree (readLoc (c := c)) (fun x => (P x ∨ x = .cell .status) ∨ PcLoc x) s t := by
  obtain ⟨fx, al, hi, hc, hh⟩ := issueStep_next h
  unfold Step.issue at hi
  simp only [hd, hf, htrap, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hi
  by_cases hsk : ((s.clearExecError).mode.getLsbD Step.vskipBit && f.vskip) = true
  · simp only [hsk, ↓reduceIte, Outcome.done.injEq] at hi
    obtain ⟨rfl, -, -⟩ := hi
    intro l hl
    refine Eq.trans ?_ (Wave.agree_setPc s.clearExecError
      (s.clearExecError.pc + BitVec.ofNat 64 (4 * n)) l (fun h => hl (.inr h)))
    rw [readLoc_clearExecError]
  · simp only [hsk, Bool.false_eq_true, ↓reduceIte, hind] at hi
    rw [show ({ s.clearExecError with trap := { s.clearExecError.trap with pendingAluCauses := 0 } } :
      WaveState c) = issuePre s from rfl] at hi
    unfold Step.execute at hi
    cases hrun : runBody (Step.lockedBody c f i) (issuePre s) with
    | error g => simp [hrun] at hi
    | ok p =>
      obtain ⟨t', r⟩ := p
      obtain ⟨hr, rfl⟩ := runBody_ok_iff.1 hrun
      simp only [hrun] at hi
      obtain ⟨fx', hi, hc', hh'⟩ := withStatic_done hi
      have hu := finish_eq_done hi (hc'.trans hc) (hh'.trans hh)
      subst hu
      rw [readLoc_issuePre] at hr
      have hev := hE r hr
      have hw := lockedX_frame c _ _ _ _ _ P r hP hr
      intro l hl
      refine Eq.trans ?_ (Wave.agree_setPc
        (Step.afterBody (applyWrites (issuePre s) r.writes) r) _ l (fun h => hl (.inr h)))
      rw [Step.afterBody, hev, applyEvents_nil, readLoc_raiseAluCauses, readLoc_applyWrites,
        readLoc_issuePre]
      intro hm
      exact hl (.inl (hw l hm))

end RjIsa.Logic.WavePilot
