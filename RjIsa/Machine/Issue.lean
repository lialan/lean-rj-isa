-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Fetch

/-!
# Issuing one instruction in the machine

The issue of the instruction at PC, after the fetch (`RjIsa.Machine.Fetch`) and the decode, by
class:

* ALU and control classes (every class that is not a memory class, `Exec.Table.memClasses`) issue
  through `RjIsa.Step.issue` (`aluIssue`). Where `Step.issue` stops at a model gap because pending
  ALU causes meet the trap enables, the machine continues as rocjitsu does when the ALU exception
  handler declines or none is installed (`compute_unit.cpp:4136-4150`): the PC advances and the
  offer is recorded (`finishD`, `Effects.aluExceptions`). Every other outcome is `Step.issue`'s
  (`aluIssue_of_done`).
* Memory classes issue through the memory issue path of `RjIsa.Mem.Issue`, one `step()` at a
  time: `memIssue` is `Mem.Issue.issue` after its fetch, up to the point where an `unavailable`
  access is retained (`MemStep.retained`); `retryStep` is one re-initiation of a retained request
  (`tick_pipelines`). `RjIsa.Verify.Machine` proves that `Mem.Issue.issue` and `Mem.Issue.retry`
  are these steps composed.

`reachesExecute` says whether the instruction reaches execution (the before-execute plugin hook):
it decodes to a covered class, a trap entry does not wait for its counters, and VSKIP does not
skip it.
-/

namespace RjIsa.Machine

open RjIsa.Exec RjIsa.Exec.Cdna4 RjIsa.Glue.Mem RjIsa.Mem

variable {c : WaveConfig}

/-- `Step.finish` where pending ALU causes under the trap enables are offered to an exception
handler that declines (the PC advances as without them) and reported in
`Effects.aluExceptions`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4136-4164 @ e74d2436 -/
def finishD (s : WaveState c) (size : BitVec 64) (t : WaveState c) (r : Result) : Outcome c :=
  let t := Step.afterBody t r
  let fx : Effects := { sendmsg := Event.sendmsgs r.events, events := r.events }
  if t.execError.isSome then
    .done { t with pc := s.pc, run := .halted } { fx with cancelled := true } []
  else if t.isHalted then
    .done t { fx with halted := true } r.allow
  else
    let u := { t with pc := t.pc + size }
    let offered := if t.trap.pendingAluCauses &&& t.aluExceptionTrapEnables != 0 then
      [t.trap.pendingAluCauses.toNat] else []
    let ret := s.trap.inTrapHandler && !u.trap.inTrapHandler && u.trap.debugHalted &&
      u.trap.interruptSent
    .done u { fx with step := Step.runnable u, aluExceptions := offered,
                      events := r.events ++ (if ret then [.notifyTrapComplete] else []) } r.allow

/-- The plain execution path of `Step.issue` (neither a software trap nor an indirect PC write,
not skipped) finished by `finishD`; `none` on any other path or a gap. -/
def aluFallback (c : WaveConfig) (w : Array (BitVec 32)) (s : WaveState c)
    (table : Nat → Option Form) : Option (Outcome c) :=
  match Decode.decodeWindow w with
  | .error _ => none
  | .ok (i, n) =>
    match table i.cls with
    | none => none
    | some f =>
      if f.softwareTrap || f.indirectPc || (s.mode.getLsbD Step.vskipBit && f.vskip) then none
      else
        let s1 := s.clearExecError
        let s2 := { s1 with trap := { s1.trap with pendingAluCauses := 0 } }
        match runBody (Step.lockedBody c f i) s2 with
        | .error _ => none
        | .ok (t, r) => some (finishD s2 (BitVec.ofNat 64 (4 * n)) t r)

/-- The issue of an ALU or control class: `Step.issue`, continued past the ALU exception gap. -/
def aluIssue (c : WaveConfig) (w : Array (BitVec 32)) (s : WaveState c)
    (table : Nat → Option Form) : Outcome c :=
  match Step.issue c w s table with
  | .done t fx al => .done t fx al
  | .gap g => (aluFallback c w s table).getD (.gap g)

/-- Whatever `Step.issue` issues, the machine issues alike. -/
theorem aluIssue_of_done {w : Array (BitVec 32)} {s t : WaveState c} {table : Nat → Option Form}
    {fx : Effects} {al : List Allow} (h : Step.issue c w s table = .done t fx al) :
    aluIssue c w s table = .done t fx al := by
  simp [aluIssue, h]

/-! ### Fast path of `aluIssue`

`aluIssue` keeps the state at the instruction for `aluFallback`, and `Step.execute` keeps it for
`Step.finish`, which reads only its PC and trap-handler flag: the body ran on a shared state, so
its first write copied the wave (its register files). On the plain path `aluIssueF` runs the
body once on the state alone and finishes from the two scalars (`finishDPS`): where `finish`
finishes, as `Step.execute` does (after the static diagnostics, `Step.withStatic`), and where
`finish` stops at the ALU exception gap, as `aluFallback` does (it reruns the same body and
finishes with `finishD`). Every other path is `Step.issue`'s, as in `aluIssue`. The compiled code
runs it (`aluIssue_csimp`). -/

/-- The plain-path finish of `aluIssue` from the PC and the trap-handler flag of the state at the
instruction: `Step.withStatic i (Step.finish ..)` where `finish` finishes, `finishD` where it
stops at the ALU exception gap. -/
def finishDPS (i : Decode.DecodedInst) (pc : BitVec 64) (inTrap : Bool) (size : BitVec 64)
    (t : WaveState c) (r : Result) : Outcome c :=
  let t := Step.afterBody t r
  let fx : Effects := { sendmsg := Event.sendmsgs r.events, events := r.events }
  if t.execError.isSome then
    Step.withStatic i (.done { t with pc := pc, run := .halted } { fx with cancelled := true } [])
  else if t.isHalted then
    Step.withStatic i (.done t { fx with halted := true } r.allow)
  else
    let u := { t with pc := t.pc + size }
    let ret := inTrap && !u.trap.inTrapHandler && u.trap.debugHalted && u.trap.interruptSent
    let events := r.events ++ (if ret then [.notifyTrapComplete] else [])
    if t.trap.pendingAluCauses &&& t.aluExceptionTrapEnables != 0 then
      .done u { fx with step := Step.runnable u, aluExceptions := [t.trap.pendingAluCauses.toNat],
                        events } r.allow
    else Step.withStatic i (.done u { fx with step := Step.runnable u, events } r.allow)

/-- The PC and the trap-handler flag of a state, with the state. A call the compiler does not
inline, so that both are read before the body runs on the state (read after it, they keep the
state shared during the body). -/
@[noinline] def finishKeys (s : WaveState c) : BitVec 64 × Bool × WaveState c :=
  (s.pc, s.trap.inTrapHandler, s)

/-- `aluIssue` with the body of the plain path run on the state alone. -/
def aluIssueF (c : WaveConfig) (w : Array (BitVec 32)) (s : WaveState c)
    (table : Nat → Option Form) : Outcome c :=
  match Decode.decodeWindow w with
  | .error _ => Step.issue c w s table
  | .ok (i, n) =>
    match table i.cls with
    | none => Step.issue c w s table
    | some f =>
      if f.softwareTrap || f.indirectPc || (s.mode.getLsbD Step.vskipBit && f.vskip) then
        Step.issue c w s table
      else
        let s1 := s.clearExecError
        let s2 := { s1 with trap := { s1.trap with pendingAluCauses := 0 } }
        let (pc, inTrap, s2) := finishKeys s2
        match runBody (Step.lockedBody c f i) s2 with
        | .error g => .gap g
        | .ok (t, r) => finishDPS i pc inTrap (BitVec.ofNat 64 (4 * n)) t r

theorem keep_outcome (o : Outcome c) :
    (match o with
      | .done t fx al => Outcome.done t fx al
      | .gap g => (none : Option (Outcome c)).getD (.gap g)) = o := by
  cases o <;> rfl

theorem finish_then_finishD (i : Decode.DecodedInst) (s : WaveState c) (size : BitVec 64)
    (t : WaveState c) (r : Result) :
    (match Step.withStatic i (Step.finish s size t r) with
      | .done t fx al => Outcome.done t fx al
      | .gap g => (some (finishD s size t r)).getD (.gap g)) =
      finishDPS i s.pc s.trap.inTrapHandler size t r := by
  unfold Step.finish finishDPS finishD
  generalize Step.afterBody t r = u
  by_cases h1 : u.execError.isSome = true
  · simp only [h1, ite_true, Step.withStatic]
  · by_cases h2 : u.isHalted = true
    · simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true, Step.withStatic]
    · by_cases h3 : (u.trap.pendingAluCauses &&& u.aluExceptionTrapEnables != 0) = true
      · simp only [h1, h2, h3, ite_true, ite_false, Bool.false_eq_true, Option.getD_some,
          Step.withStatic]
      · simp only [h1, h2, h3, ite_false, Bool.false_eq_true, Step.withStatic]

theorem plain_issue (i : Decode.DecodedInst) (x : Except Gap (WaveState c × Result))
    (s2 : WaveState c) (size : BitVec 64) :
    (match (match x with
        | .error g => Outcome.gap g
        | .ok (t, r) => Step.withStatic i (Step.finish s2 size t r)) with
      | .done t fx al => Outcome.done t fx al
      | .gap g => (match x with
          | .error _ => none
          | .ok (t, r) => some (finishD s2 size t r)).getD (.gap g)) =
      match x with
      | .error g => .gap g
      | .ok (t, r) => finishDPS i s2.pc s2.trap.inTrapHandler size t r := by
  cases x with
  | error g => rfl
  | ok p =>
    obtain ⟨t, r⟩ := p
    exact finish_then_finishD i s2 size t r

@[csimp] theorem aluIssue_csimp : @aluIssue = @aluIssueF := by
  funext c w s table
  rcases hd : Decode.decodeWindow w with e | ⟨i, n⟩
  · simp only [aluIssue, aluIssueF, aluFallback, hd]
    exact keep_outcome _
  · rcases hf : table i.cls with _ | f
    · simp only [aluIssue, aluIssueF, aluFallback, hd, hf]
      exact keep_outcome _
    · by_cases hc : (f.softwareTrap || f.indirectPc ||
          (s.mode.getLsbD Step.vskipBit && f.vskip)) = true
      · simp only [aluIssue, aluIssueF, aluFallback, hd, hf, hc, ite_true]
        exact keep_outcome _
      · have hst : f.softwareTrap = false := by
          revert hc; cases f.softwareTrap <;> simp
        have hip : f.indirectPc = false := by
          revert hc; cases f.indirectPc <;> simp
        have hvs : (s.mode.getLsbD Step.vskipBit && f.vskip) = false := by
          revert hc; cases (s.mode.getLsbD Step.vskipBit && f.vskip) <;> simp
        simp only [aluIssue, aluIssueF, aluFallback, Step.issue, Step.execute, finishKeys, hd, hf,
          hst, hip, hvs, Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false,
          WaveState.clearExecError]
        exact plain_issue i _ _ _

/-- The instruction reaches execution (`onAmdgpuBeforeExecuteInstruction`, after the trap-entry
wait and the VSKIP check).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3413-3444 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3651-3662 @ e74d2436 -/
def reachesExecute (w : Array (BitVec 32)) (s : WaveState c) (table : Nat → Option Form) :
    Option Decode.DecodedInst :=
  match Decode.decodeWindow w with
  | .error _ => none
  | .ok (i, _) =>
    match table i.cls with
    | none => none
    | some f =>
      let entersTrap := f.softwareTrap && !s.trap.inTrapHandler && s.cu.tba != 0
      if entersTrap && !Step.waitAllTarget.satisfied s.wait then none
      else if s.mode.getLsbD Step.vskipBit && f.vskip then none
      else some i

/-- A memory class (`Mem.Gen.Cdna4Meta.classMeta`; the same set as `Exec.Table.memClasses`). -/
def isMemClass (cls : Nat) : Bool := (Gen.Cdna4Meta.classMeta cls).isSome

/-- What the first `step()` of a memory instruction leaves: a finished issue (`Mem.Issue.Done`),
or the post-state, the retained request, the memory, the trace and the body's allowances of an
issue whose access is `unavailable`. -/
inductive MemStepOf (P : Type) (c : WaveConfig) where
  | done (d : Issue.Done c)
  | retained (s : WaveState c) (r : RetainedOf P) (m : MemSys) (t : Issue.Trace)
      (allow : List Allow)

/-- The first `step()` of a cdna4 memory instruction. -/
abbrev MemStep (c : WaveConfig) := MemStepOf Pending c

/-- `Mem.Issue.issueRequest` up to the retry: an `unavailable` access is retained.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4084-4125 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:199-252 @ e74d2436 -/
def issueRequest1 (i : Decode.DecodedInst) (pc size : BitVec 64) (s : WaveState c)
    (req : MemRequest) (m : MemSys) : Except Gap (MemStep c) :=
  let vt := Issue.metaOf i
  let info : InstInfo :=
    { mnemonic := i.mnemonic, fam := (Decode.clsOf i.cls).fam, vt := vt, pc := pc.toNat,
      processId := s.ident.processId.toNat, wavefrontId := s.ident.slot }
  let tag := req.tag
  let (p, obs, issuePc) : Pending × Observation × Option (BitVec 64) := match req with
    | .scalar d => (.scalar { req := d }, observeScalar info tag d, none)
    | .global d | .local d =>
      let pipe : Pipeline := if tag == "local" then .local else .global
      let (st, normalized, shared, pre) := routeVector s vt pipe d pc
      (.vector st, observeVector s info tag st normalized shared pre m.lds.size,
        if pipe == .global then some pc else none)
  let t : Issue.Trace := { requestTag := tag, issuePc, routed := #[obs] }
  let tokens := Issue.tokensOf vt p
  let s := Issue.acquire s tokens
  let (o, rj, p, m) := Issue.initiate s p (Issue.stamp s m)
  if o == .unavailable then
    let s := { s with pc := pc + size, run := .vmRetry }
    .ok (.retained s { pending := p, tokens, issuePc := pc } m
      { t with steps := t.steps.push (Issue.stepOf true s) } [])
  else if o == .complete then
    match Issue.complete s p m with
    | none => .error { reason := "memory completion not modeled" }
    | some (s, m) =>
      let s := { Issue.release s tokens with pc := pc + size }
      .ok (.done { post := s, fx := { step := true }, allow := [], mem := Issue.stamp s m,
                   trace := { t with steps := t.steps.push (Issue.stepOf true s) } })
  else
    let s := Issue.release s tokens
    match rj with
    | some (.execError e detail) =>
      .ok (.done (Issue.failInstruction { s with execError := some e } pc (Issue.stamp s m)
        { t with detail }))
    | _ =>
      .ok (.done (Issue.terminalFault { s with pc := pc + size } o rj pc (Issue.stamp s m) t {}))

/-- Prepend the body's allowances to a memory step. -/
def MemStep.withAllow (al : List Allow) : MemStep c → MemStep c
  | .done d => .done { d with allow := al ++ d.allow }
  | .retained s r m t al' => .retained s r m t (al ++ al')

/-- `Mem.Issue.issue` after its fetch, up to the retry: the issue of a memory instruction on the
fetched window `w`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3368-3406 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4084-4134 @ e74d2436 -/
def memIssue (c : WaveConfig) (table : Nat → Option Form) (w : Array (BitVec 32))
    (s : WaveState c) (m : MemSys) : Except Gap (MemStep c) :=
  match Decode.decodeWindow w with
  | .error e => .error { reason := s!"decode failure at issue is not modeled: {e}" }
  | .ok (i, n) =>
    match table i.cls with
    | none => .error { reason := s!"class {i.cls} is not covered" }
    | some f =>
      let size : BitVec 64 := BitVec.ofNat 64 (4 * n)
      let s := s.clearExecError
      if s.mode.getLsbD Step.vskipBit && f.vskip then
        let s := { s with pc := s.pc + size }
        .ok (.done { post := s, fx := { step := true }, allow := [], mem := m,
                     trace := { steps := #[Issue.stepOf true s] } })
      else
        let s := { s with trap := { s.trap with pendingAluCauses := 0 } }
        match runBody (Step.lockedBody c f i) s with
        | .error g => .error g
        | .ok (t, r) =>
          let t := Step.raiseAluCauses t r.causes
          if t.execError.isSome then .ok (.done (Issue.failInstruction t s.pc m { detail := none }))
          else if t.trap.pendingAluCauses &&& t.aluExceptionTrapEnables != 0 then
            .error { reason := "ALU exception delivery is not modeled" }
          else
            match r.mem.map (qualifyMemRequest c) with
            | none =>
              let t := { t with pc := s.pc + size }
              .ok (.done { post := t, fx := { step := true }, allow := r.allow, mem := m,
                           trace := { steps := #[Issue.stepOf true t] } })
            | some req => (issueRequest1 i s.pc size t req m).map (MemStep.withAllow r.allow)

/-- What one re-initiation of a retained request leaves. -/
inductive RetryStepOf (P : Type) (c : WaveConfig) where
  /-- Still `unavailable`: the request with its progress, and the memory. -/
  | waiting (p : P) (m : MemSys)
  /-- Completed: the wave (counters released, RUNNING) and the memory. -/
  | completed (s : WaveState c) (m : MemSys)
  /-- Failed: the terminal fault. -/
  | failed (d : Issue.Done c)

/-- One re-initiation of a retained cdna4 request. -/
abbrev RetryStep (c : WaveConfig) := RetryStepOf Pending c

/-- One step of `Mem.Issue.retry` (`retry_entries` for the wave's entry): re-initiate the kept
request; on completion release the counters and resume the wave; on a failure release them,
resume and handle the terminal fault.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:419-479 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:148-197 @ e74d2436 -/
def retryStep (tokens : List WaitCounterType) (issuePc : BitVec 64) (s : WaveState c)
    (p : Pending) (m : MemSys) (t : Issue.Trace) (fx0 : Effects) : Except Gap (RetryStep c) :=
  let (o, rj, p, m) := Issue.initiate s p (Issue.stamp s m)
  if o == .unavailable then .ok (.waiting p m)
  else if o == .complete then
    match Issue.complete s p m with
    | none => .error { reason := "memory completion not modeled" }
    | some (s, m) => .ok (.completed { Issue.release s tokens with run := .running } m)
  else
    let s := { Issue.release s tokens with run := .running }
    match rj with
    | some (.execError _ _) => .error { reason := "an execution error on retry is not modeled" }
    | _ => .ok (.failed (Issue.terminalFault s o rj issuePc (Issue.stamp s m) t fx0))

end RjIsa.Machine
