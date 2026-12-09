-- SPDX-License-Identifier: MIT
import RjIsa.Step
import RjIsa.Mem.Route
import RjIsa.Mem.Gen.Cdna4Meta

/-!
# Issuing a memory instruction

The issue boundary of a memory instruction (`ComputeUnitCore::issue_instruction_impl` and
`MemoryPipeline::issue_impl`, `docs/memory.md`, "Completion"), step by step as the O1 recorder
drives it (`issue`):

1. fetch the window at PC through the instruction cache and decode it;
2. run the class body locked, as `RjIsa.Step.issue` does; an execution error fails the
   instruction: PC stays at it and the dispatch is cancelled;
3. qualify the request (cdna4 destination ownership), route it (`routeVector`, `observeVector`,
   `observeScalar`) and issue it to its pipeline: acquire the wait counters, initiate the access
   (`initiateScalar`, `initiateGlobal`, `initiateLocal`) and
   * `complete`: complete the access (register or LDS writeback), release the counters, PC
     advances by the instruction size;
   * `unavailable`: keep the request and its progress, the wave waits in `vmRetry`, PC advances;
     every later `step()` re-initiates the access first; once it completes the counters are
     released, the wave runs again and issues its next instruction (`RjIsa.Step.issue`) in the
     same step;
   * an execution error (an atomic the pipeline rejects): the counters are released and the
     instruction fails as in 2;
   * any other failure: the counters are released, PC advances, and the failure is handled
     (`handle_memory_access_failure`): a reported fault is offered to the memory-violation
     handler, which declines (the recorder installs a declining one), and the dispatch is
     cancelled.

`issue`'s effects leave out the class body's events (its undefined-behavior reports), as the
wave machine's memory step does; `issueWithEvents` adds them (`bodyEvents`).

`Trace` keeps what the recorder observes besides the states: the request tag and issue PC at
the routing hook, the routed-access observations, the memory-violation offers, the per-step run
state, PC and counters, and the execution failures.
-/

namespace RjIsa.Mem.Issue

open RjIsa.Exec RjIsa.Exec.Cdna4 RjIsa.Glue.Mem

variable {c : WaveConfig}

/-- The run state the recorder reports for one `step()`; `cancelled` when the dispatch was
cancelled during the step. -/
inductive StepRun where
  | state (r : RunState)
  | cancelled
  deriving DecidableEq, Repr

/-- One `step()`: its return value, run state, PC and wait counters (0 when cancelled). -/
structure StepRec where
  ret : Bool
  run : StepRun
  pc : BitVec 64 := 0
  wait : WaitCounters := {}
  deriving DecidableEq, Repr

/-- What an issue leaves besides the states (module docstring). -/
structure Trace where
  /-- The request tag at the routing hook (`none` when the instruction was not routed). -/
  requestTag : String := "none"
  /-- `issue_pc` the CU set on a global request before routing (the request delta). -/
  issuePc : Option (BitVec 64) := none
  routed : Array Observation := #[]
  /-- Memory-violation offers: address, write, issue PC. -/
  memviol : Array (Nat × Bool × Nat) := #[]
  steps : Array StepRec := #[]
  executionFailures : Nat := 0
  /-- The execution-error detail the wave reports (`""` without an error); `none` for a class
  body's error, whose detail the model does not carry. -/
  detail : Option String := some ""
  deriving Repr, Inhabited

/-- The result of an issue: the post-state, the boundary's effects and allowances, the memory and
the trace. -/
structure Done (c : WaveConfig) where
  post : WaveState c
  fx : Effects
  allow : List Allow
  mem : MemSys
  trace : Trace

/-- The step record of a state. -/
def stepOf (ret : Bool) (s : WaveState c) : StepRec :=
  { ret, run := .state s.run, pc := s.pc, wait := s.wait }

/-- The cancelled step: the recorder stops at the cancel and reports neither PC nor counters. -/
def cancelledStep : StepRec := { ret := false, run := .cancelled }

/-- Stamp the wave's counters on the address space (the accesses record them). -/
def stamp (s : WaveState c) (m : MemSys) : MemSys :=
  { m with vm := { m.vm with counters := (s.wait.vmcnt.toNat, s.wait.lgkmcnt.toNat) } }

/-- `acquire_wait_counters`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:136-140 @ e74d2436 -/
def acquire (s : WaveState c) (tokens : List WaitCounterType) : WaveState c :=
  { s with wait := tokens.foldl WaitCounters.increment s.wait }

/-- `release_wait_counters`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:142-146 @ e74d2436 -/
def release (s : WaveState c) (tokens : List WaitCounterType) : WaveState c :=
  { s with wait := tokens.foldl WaitCounters.decrement s.wait }

/-- `initiate_access` of the request's pipeline. -/
def initiate (s : WaveState c) (p : Pending) (m : MemSys) : Attempt Pending :=
  match p with
  | .scalar st =>
    let (o, rj, st, m) := initiateScalar st m
    (o, rj, .scalar st, m)
  | .vector st =>
    let (o, rj, st, m) := if st.pipe == .local then initiateLocal s st m else initiateGlobal s st m
    (o, rj, .vector st, m)

/-- `complete_access` of the request's pipeline (`none`: a completion not modeled). -/
def complete (s : WaveState c) (p : Pending) (m : MemSys) : Option (WaveState c × MemSys) :=
  match p with
  | .scalar st => (completeScalar s st).map fun s => (s, m)
  | .vector st => (completeVector s st m.lds).map fun (s, lds) => (s, { m with lds })

/-- `complete` with the LDS taken out of `m` for a vector completion (`completeVector` writes it
for an LDS-destination load; the reference passes `m.lds` while `m` stays live). -/
def completeF (s : WaveState c) (p : Pending) (m : MemSys) : Option (WaveState c × MemSys) :=
  match p with
  | .scalar st => (completeScalar s st).map fun s => (s, m)
  | .vector st =>
    let lds := m.lds
    let m := { m with lds := #[] }
    (completeVector s st lds).map fun (s, lds) => (s, { m with lds })

@[csimp] theorem complete_csimp : @complete = @completeF := by
  funext c s p m
  cases p <;> rfl

/-- The instruction fails at issue (`fail_current_instruction`): PC back at the instruction,
the dispatch cancelled; the snapshot keeps the execution error.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3377-3406 @ e74d2436 -/
def failInstruction (s : WaveState c) (pc : BitVec 64) (m : MemSys) (t : Trace) : Done c :=
  { post := { s with pc, run := .halted }, fx := { cancelled := true }, allow := [], mem := m,
    trace := { t with steps := t.steps.push cancelledStep,
                      executionFailures := t.executionFailures + 1 } }

/-- `handle_memory_access_failure` without an execution error, on cdna4 (no MEMVIOL rejection,
no PM4 submission): a fault the VM reported is offered to the memory-violation handler, which
declines; then `handle_terminal_vm_fault` cancels the dispatch.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:969-1004 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1006-1050 @ e74d2436 -/
def terminalFault (s : WaveState c) (o : VmOutcome) (rj : Option Reject) (issuePc : BitVec 64)
    (m : MemSys) (t : Trace) (fx : Effects) : Done c :=
  let unreported := match rj with | some (.unreported _) => true | _ => false
  let t := if o == .faulted && !unreported then
      { t with memviol := t.memviol.push (0, false, issuePc.toNat) } else t
  { post := { s with run := .halted }, fx := { fx with cancelled := true }, allow := [], mem := m,
    trace := { t with steps := t.steps.push cancelledStep } }

/-- Fetch the window at PC (`Vm.fetch`, counted) and issue the instruction there with
`RjIsa.Step.issue`. -/
def issueNext (table : Nat → Option Form) (s : WaveState c) (m : MemSys) :
    Except Gap (WaveState c × Effects × List Allow × MemSys) :=
  let (window, vm) := m.vm.fetch s.pc.toNat
  match Step.issue c window s table with
  | .done u fx allow => .ok (u, fx, allow, { m with vm })
  | .gap g => .error g

/-- The steps after an `unavailable` issue, `fuel` of them at most: each re-initiates the kept
request (`retry_entries`); `unavailable` keeps waiting; `complete` completes, releases the
counters, resumes the wave and issues the next instruction; a failure releases the counters,
resumes the wave and is handled as a terminal fault.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:419-472 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:148-197 @ e74d2436 -/
def retry (table : Nat → Option Form) (tokens : List WaitCounterType) (issuePc : BitVec 64)
    (fuel : Nat) (s : WaveState c) (p : Pending) (m : MemSys) (t : Trace) (fx0 : Effects) :
    Except Gap (Done c) :=
  match fuel with
  | 0 => .ok { post := s, fx := fx0, allow := [], mem := m, trace := t }
  | fuel + 1 =>
    let (o, rj, p, m) := initiate s p (stamp s m)
    if o == .unavailable then
      retry table tokens issuePc fuel s p m { t with steps := t.steps.push (stepOf true s) } fx0
    else if o == .complete then
      match complete s p m with
      | none => .error { reason := "memory completion not modeled" }
      | some (s, m) =>
        let s := { release s tokens with run := .running }
        match issueNext table s (stamp s m) with
        | .error g => .error { reason := s!"after the retried access: {g.reason}" }
        | .ok (u, fx, allow, m) =>
          .ok { post := u, fx := fx0, allow, mem := m,
                trace := { t with steps := t.steps.push (stepOf fx.step u) } }
    else
      let s := { release s tokens with run := .running }
      match rj with
      | some (.execError _ _) => .error { reason := "an execution error on retry is not modeled" }
      | _ => .ok (terminalFault s o rj issuePc (stamp s m) t fx0)

/-- The metadata variant of a decoded memory instruction (FLAT by `seg`, DS by `gds`). -/
def metaOf (i : Decode.DecodedInst) : Option Variant :=
  (Gen.Cdna4Meta.classMeta i.cls).map fun cm =>
    cm.variant (match cm.sel with
      | .seg => fieldOf i "seg"
      | .gds => fieldOf i "gds"
      | .none => 0)

/-- `MemoryPipeline::issue_counters`: the routed issue info, else the instruction's, else the
request's counter.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:99-134 @ e74d2436 -/
def tokensOf (vt : Option Variant) (p : Pending) : List WaitCounterType :=
  let inst : Option IssueInfo := vt.map Variant.info
  let info : Option IssueInfo := match p with
    | .vector st => st.info.orElse fun _ => inst
    | .scalar _ => inst
  match info, p with
  | some i, _ => i.tokens
  | none, .scalar st => [st.req.waitCounterType]
  | none, .vector st => [st.req.waitCounterType]

/-- Issue a prepared request (step 3 of the module docstring) from the body's post-state `s`;
`pc` is the instruction's PC and `size` its size in bytes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4084-4125 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:199-252 @ e74d2436 -/
def issueRequest (table : Nat → Option Form) (maxSteps : Nat) (i : Decode.DecodedInst)
    (pc size : BitVec 64) (s : WaveState c) (req : MemRequest) (m : MemSys) :
    Except Gap (Done c) :=
  let vt := metaOf i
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
  let t : Trace := { requestTag := tag, issuePc, routed := #[obs] }
  let tokens := tokensOf vt p
  let s := acquire s tokens
  let (o, rj, p, m) := initiate s p (stamp s m)
  if o == .unavailable then
    let s := { s with pc := pc + size, run := .vmRetry }
    let fx : Effects := { step := true }
    retry table tokens pc (max 1 maxSteps - 1) s p m
      { t with steps := t.steps.push (stepOf true s) } fx
  else if o == .complete then
    match complete s p m with
    | none => .error { reason := "memory completion not modeled" }
    | some (s, m) =>
      let s := { release s tokens with pc := pc + size }
      .ok { post := s, fx := { step := true }, allow := [], mem := stamp s m,
            trace := { t with steps := t.steps.push (stepOf true s) } }
  else
    let s := release s tokens
    match rj with
    | some (.execError e detail) =>
      .ok (failInstruction { s with execError := some e } pc (stamp s m) { t with detail })
    | _ => .ok (terminalFault { s with pc := pc + size } o rj pc (stamp s m) t {})

/-- The issue boundary of one instruction at PC (module docstring), `maxSteps` `step()` calls
at most. An instruction without a memory request issues as `RjIsa.Step.issue` does.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3368-3406 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4084-4134 @ e74d2436 -/
def issue (c : WaveConfig) (table : Nat → Option Form) (maxSteps : Nat) (s : WaveState c)
    (m : MemSys) : Except Gap (Done c) :=
  let (window, vm) := m.vm.fetch s.pc.toNat
  let m := { m with vm }
  match Decode.decodeWindow window with
  | .error e => .error { reason := s!"decode failure at issue is not modeled: {e}" }
  | .ok (i, n) =>
    match table i.cls with
    | none => .error { reason := s!"class {i.cls} is not covered" }
    | some f =>
      let size : BitVec 64 := BitVec.ofNat 64 (4 * n)
      let s := s.clearExecError
      if s.mode.getLsbD Step.vskipBit && f.vskip then
        let s := { s with pc := s.pc + size }
        .ok { post := s, fx := { step := true }, allow := [], mem := m,
              trace := { steps := #[stepOf true s] } }
      else
        let s := { s with trap := { s.trap with pendingAluCauses := 0 } }
        match runBody (Step.lockedBody c f i) s with
        | .error g => .error g
        | .ok (t, r) =>
          let t := Step.raiseAluCauses t r.causes
          if t.execError.isSome then .ok (failInstruction t s.pc m { detail := none })
          else if t.trap.pendingAluCauses &&& t.aluExceptionTrapEnables != 0 then
            .error { reason := "ALU exception delivery is not modeled" }
          else
            match r.mem.map (qualifyMemRequest c) with
            | none =>
              let t := { t with pc := s.pc + size }
              .ok { post := t, fx := { step := true }, allow := r.allow, mem := m,
                    trace := { steps := #[stepOf true t] } }
            | some req =>
              (issueRequest table maxSteps i s.pc size t req m).map fun d =>
                { d with allow := r.allow ++ d.allow }

/-- The events of the class body `issue` runs (once, in its first step, on the state it runs it
on): its undefined-behavior reports. None when the body does not run (VSKIP) or `issue` stops
before it. -/
def bodyEvents (c : WaveConfig) (table : Nat → Option Form) (s : WaveState c) (m : MemSys) :
    List Event :=
  match Decode.decodeWindow (m.vm.fetch s.pc.toNat).1 with
  | .error _ => []
  | .ok (i, _) =>
    match table i.cls with
    | none => []
    | some f =>
      let s := s.clearExecError
      if s.mode.getLsbD Step.vskipBit && f.vskip then []
      else
        match runBody (Step.lockedBody c f i) { s with trap := { s.trap with pendingAluCauses := 0 } }
        with
        | .error _ => []
        | .ok (_, r) => r.events

/-- `issue` with the class body's events (`bodyEvents`) on its effects; `issue` itself, which the
wave machine's memory step matches (`RjIsa.Verify.Machine.issue_eq`), leaves them out. -/
def issueWithEvents (c : WaveConfig) (table : Nat → Option Form) (maxSteps : Nat)
    (s : WaveState c) (m : MemSys) : Except Gap (Done c) :=
  (issue c table maxSteps s m).map fun d =>
    { d with fx := { d.fx with events := bodyEvents c table s m ++ d.fx.events } }

end RjIsa.Mem.Issue
