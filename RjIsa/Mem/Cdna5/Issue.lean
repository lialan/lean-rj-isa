-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Issue
import RjIsa.Exec.Families.Cdna5Step
import RjIsa.Mem.Cdna5.Pipeline
import RjIsa.Mem.Cdna5.Form
import RjIsa.Mem.Cdna5.Gen.Meta

/-!
# Issuing a cdna5 memory instruction

The issue boundary of a gfx1250 memory instruction (`ComputeUnitCore::issue_instruction_impl`
and `MemoryPipeline::issue_impl`), step by step as the O1 recorder drives it (`issue`), for every
cdna5 memory form (`Exec.Cdna5.Form.memAt` or `mem`): the cdna4 boundary (`RjIsa.Mem.Issue`) on the cdna5
decoder, table and locked step, with the gfx1250 routing and pipelines (`RjIsa.Mem.Cdna5.Pipe`):

1. fetch the window at PC through the instruction cache and decode it for gfx1250;
2. run the form locked (`Step.Cdna5.executeLocked`: no VSKIP, no cdna4 destination
   qualification); an execution error fails the instruction: PC stays at it and the dispatch is
   cancelled; the request is the one the form hands over (`RjIsa.Mem.Cdna5.formRequest`);
3. route the request (`Pipe.routeVector`, `Pipe.observeVector`, `observeScalar`) and issue it to
   its pipeline: acquire the wait counters (the routed issue info, else the class's
   `RjIsa.Mem.Cdna5.Gen.Meta` variant at its TH, else the request's counter), initiate the
   access and
   * `complete`: complete it, release the counters, PC advances;
   * `unavailable`: the wave waits in `vmRetry` and every later `step()` re-initiates the access
     (`retry`); once it completes the counters are released and the wave issues its next
     instruction (`Step.Cdna5.issueWords`) in the same step;
   * an execution error: the counters are released and the instruction fails as in 2;
   * a memory violation (`ds_memviol`): the counters are released, PC advances, TRAPSTS.MEM_VIOL
     latches and an unmaskable memory trap is pending (`pendingMemoryTrap`; it is delivered before
     the next instruction, outside the boundary);
   * any other failure: the counters are released, PC advances, and the failure is handled as on
     cdna4 (`RjIsa.Mem.Issue.terminalFault`).

A request the model does not cover (`Pipe.unmodeled`, the tensor DMA) is a gap, and so is a memory
class (one with `Gen.Meta` metadata) whose form has no memory body. The routed observations are
cdna4's; what gfx1250 adds to them (DDS lanes, forced L1 bypass) comes with the result (`Ext`).
`issueWithEvents` adds the class body's events to the effects, as on cdna4, after the shared
static ISA diagnostics (`Step.Cdna5.staticUb`, P153: `MISALIGNED_SCALAR_DATA` for the SMEM loads).
-/

namespace RjIsa.Mem.Cdna5.Issue

open RjIsa.Exec RjIsa.Mem RjIsa.Mem.Issue RjIsa.Glue.Mem

variable {c : WaveConfig}

/-- TH of a VMEM instruction: bits 52-54 of every gfx1250 VMEM encoding (word 1, bits 20-22).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/machine_insts.h:107-202 @ e74d2436 -/
def th (i : Exec.Cdna5.Inst) : Nat := ((i.words.getD 1 0).toNat >>> 20) % 8

/-- The issue metadata of a cdna5 memory instruction (its class's variant at its TH). -/
def metaOf (i : Exec.Cdna5.Inst) : Option Variant :=
  (Gen.Meta.classMeta i.cls).map (·.variant (th i))

/-- The cdna4 decode family `decodedSpace` reads (SMEM or not). -/
def famOf (d : Decode.Cdna5.DecodedInst) : Decode.Fam :=
  match (Decode.Cdna5.clsOf d.cls).fam with
  | .smem => .smem
  | .vds => .ds
  | .vbuffer => .mubuf
  | _ => .flat

/-- Fetch the window at PC (`Vm.fetch`, counted) and issue the instruction there with
`Step.Cdna5.issueWords`. -/
def issueNext (table : Nat → Option Exec.Cdna5.Form) (s : WaveState c) (m : MemSys) :
    Except Gap (WaveState c × Effects × List Allow × MemSys) :=
  let (window, vm) := m.vm.fetch s.pc.toNat
  match Step.Cdna5.issueWords c window s table with
  | .done u fx allow => .ok (u, fx, allow, { m with vm })
  | .gap g => .error g

/-- A memory violation (`handle_memory_access_failure` on a MEMVIOL rejection): PC past the
instruction, TRAPSTS.MEM_VIOL latched, an unmaskable memory trap pending; no fault event, no
cancellation.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:979-984 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:1105-1106 @ e74d2436 -/
def memoryViolation (s : WaveState c) (m : MemSys) (t : Trace) (fx : Effects) : Done c :=
  let s := s.latchMemoryViolation
  let s := { s with trap := { s.trap with pendingMemoryTrap := .unmaskable } }
  { post := s, fx := { fx with step := true }, allow := [], mem := m,
    trace := { t with steps := t.steps.push (stepOf true s) } }

/-- The steps after an `unavailable` issue, `fuel` of them at most (`RjIsa.Mem.Issue.retry` on the
gfx1250 pipelines).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:419-472 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:148-197 @ e74d2436 -/
def retry (table : Nat → Option Exec.Cdna5.Form) (tokens : List WaitCounterType)
    (issuePc : BitVec 64) (fuel : Nat) (s : WaveState c) (f : Pipe.Inflight) (m : MemSys)
    (t : Trace) (fx0 : Effects) : Except Gap (Done c) :=
  match fuel with
  | 0 => .ok { post := s, fx := fx0, allow := [], mem := m, trace := t }
  | fuel + 1 =>
    let (o, rj, f, m) := Pipe.initiate s f (stamp s m)
    if o == .unavailable then
      retry table tokens issuePc fuel s f m { t with steps := t.steps.push (stepOf true s) } fx0
    else if o == .complete then
      match Pipe.complete s f m with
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
      | some (.memviol _) => .error { reason := "a memory violation on retry is not modeled" }
      | _ => .ok (terminalFault s o rj issuePc (stamp s m) t fx0)

/-- Issue a routed request (step 3 of the module docstring) from the body's post-state `s`; `pc` is
the instruction's PC and `size` its size in bytes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4084-4125 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:199-252 @ e74d2436 -/
def issueRouted (table : Nat → Option Exec.Cdna5.Form) (maxSteps : Nat) (vt : Option Variant)
    (pc size : BitVec 64) (s : WaveState c) (f : Pipe.Inflight) (t : Trace) (m : MemSys) :
    Except Gap (Done c) :=
  let tokens := Issue.tokensOf vt f.p
  let s := acquire s tokens
  let (o, rj, f, m) := Pipe.initiate s f (stamp s m)
  if o == .unavailable then
    let s := { s with pc := pc + size, run := .vmRetry }
    retry table tokens pc (max 1 maxSteps - 1) s f m
      { t with steps := t.steps.push (stepOf true s) } { step := true }
  else if o == .complete then
    match Pipe.complete s f m with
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
    | some (.memviol _) => .ok (memoryViolation { s with pc := pc + size } (stamp s m) t {})
    | _ => .ok (terminalFault { s with pc := pc + size } o rj pc (stamp s m) t {})

/-- What a gfx1250 routed observation reports beyond cdna4's (`RjIsa.Mem.Observation`, which has
no DDS lanes and no forced L1 bypass): per observation of the trace, `flat_dds_lane_mask` and
`force_l1_bypass`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2751 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2811 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2856 @ e74d2436 -/
structure Ext where
  routed : Array (Nat × Bool) := #[]

/-- Route a request and issue it: the observation, the request tag and the issue PC of a global
request (the request delta), then `issueRouted`. An async store from the LDS first gets its
payload from the LDS (`Pipe.ldsSourceData`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1857-2036 @ e74d2436 -/
def issueRequest (table : Nat → Option Exec.Cdna5.Form) (maxSteps : Nat)
    (d : Decode.Cdna5.DecodedInst) (i : Exec.Cdna5.Inst) (pc size : BitVec 64) (s : WaveState c)
    (req : MemRequest) (m : MemSys) : Except Gap (Done c × Ext) :=
  let vt := metaOf i
  let info : InstInfo :=
    { mnemonic := d.mnemonic, fam := famOf d, vt := vt, pc := pc.toNat, processId := m.vmid,
      wavefrontId := s.ident.slot }
  let tag := req.tag
  match req with
  | .tensor _ => .error { reason := "the tensor DMA issue is not modeled here" }
  | .scalar q =>
    (issueRouted table maxSteps vt pc size s { p := .scalar { req := q } }
      { requestTag := tag, routed := #[observeScalar info tag q] } m).map
      fun dn => (dn, { routed := #[(0, false)] })
  | .global q | .local q =>
    let q := Pipe.ldsSourceData c.waveSize.lanes s.exec m.lds q
    match Pipe.unmodeled s.ident.clusterSize.toNat q with
    | some w => .error { reason := s!"cdna5 {w} is not modeled at issue" }
    | none =>
      let pipe : Pipeline := if tag == "local" then .local else .global
      let (st, normalized, shared, dds, pre, memviol) := Pipe.routeVector s vt pipe q.toVectorReq pc
      let obs := Pipe.observeVector s info tag st normalized shared pre m.lds.size memviol
      let x : Ext :=
        { routed := #[((Pipe.observedDds st.req dds memviol).toNat, q.requestForceL1Bypass)] }
      let block := if q.isBlockTransfer then some q.blockDwordMask else none
      (issueRouted table maxSteps vt pc size s { p := .vector st, dds, memviol, block }
        { requestTag := tag, issuePc := if pipe == .global then some pc else none,
          routed := #[obs] } m).map fun dn => (dn, x)

/-- The issue boundary of one gfx1250 instruction at PC (module docstring), `maxSteps` `step()`
calls at most. An instruction without a memory request issues as `Step.Cdna5.issue` does. With the
gfx1250 fields of its routed observations (`Ext`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3368-3406 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4084-4134 @ e74d2436 -/
def issue (c : WaveConfig) (table : Nat → Option Exec.Cdna5.Form) (maxSteps : Nat)
    (s : WaveState c) (m : MemSys) : Except Gap (Done c × Ext) :=
  let (window, vm) := m.vm.fetch s.pc.toNat
  let m := { m with vm }
  match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features window with
  | .error e => .error { reason := s!"decode failure at issue is not modeled: {e}" }
  | .ok (d, _) =>
    let i := Step.Cdna5.instOfDecoded d
    match Step.Cdna5.wrongFamily c, table i.cls with
    | some g, _ => .error g
    | none, none => .error { reason := s!"cdna5 class {i.cls} is not covered" }
    | none, some f =>
      let size : BitVec 64 := BitVec.ofNat 64 (4 * i.words.size)
      let s := s.clearExecError
      let s := { s with trap := { s.trap with pendingAluCauses := 0 } }
      match Step.Cdna5.executeLocked c f i s with
      | .error g => .error g
      | .ok (t, r) =>
        let t := Step.raiseAluCauses t r.causes
        if t.execError.isSome then .ok (failInstruction t s.pc m { detail := none }, {})
        else if t.trap.pendingAluCauses &&& t.aluExceptionTrapEnables != 0 then
          .error { reason := "ALU exception delivery is not modeled" }
        else if f.mem.isNone && f.memAt.isNone && (Gen.Meta.classMeta i.cls).isSome then
          .error { reason := s!"cdna5 memory class {i.cls} has a form without a memory body" }
        else
          match formRequest f i s with
          | none =>
            let t := { t with pc := s.pc + size }
            .ok ({ post := t, fx := { step := true }, allow := r.allow, mem := m,
                   trace := { steps := #[stepOf true t] } }, {})
          | some req =>
            (issueRequest table maxSteps d i s.pc size t req m).map fun (dn, x) =>
              ({ dn with allow := r.allow ++ dn.allow }, x)

/-- The events of the class body `issue` runs (once, in its first step): its undefined-behavior
reports, after the shared static ISA diagnostics (`Step.Cdna5.staticUb`), as `Step.Cdna5.issue`
reports them. None when `issue` stops before it. -/
def bodyEvents (c : WaveConfig) (table : Nat → Option Exec.Cdna5.Form) (s : WaveState c)
    (m : MemSys) : List Event :=
  match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (m.vm.fetch s.pc.toNat).1 with
  | .error _ => []
  | .ok (d, _) =>
    let i := Step.Cdna5.instOfDecoded d
    match table i.cls with
    | none => []
    | some f =>
      let s := s.clearExecError
      match Step.Cdna5.executeLocked c f i { s with trap := { s.trap with pendingAluCauses := 0 } }
      with
      | .error _ => []
      | .ok (_, r) => Step.Cdna5.staticUb i ++ r.events

/-- Whether the instruction at the PC hands a tensor DMA request over (`MemRequest.tensor`): the
tensor DMA has its own boundary, not `issue`. -/
def handsOverTensor (c : WaveConfig) (table : Nat → Option Exec.Cdna5.Form) (s : WaveState c)
    (m : MemSys) : Bool :=
  match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features (m.vm.fetch s.pc.toNat).1 with
  | .error _ => false
  | .ok (d, _) =>
    let i := Step.Cdna5.instOfDecoded d
    match (table i.cls).bind (formRequest · i s) with
    | some (.tensor _) => true
    | _ => false

/-- `issue` with the class body's events (`bodyEvents`) on its effects. -/
def issueWithEvents (c : WaveConfig) (table : Nat → Option Exec.Cdna5.Form) (maxSteps : Nat)
    (s : WaveState c) (m : MemSys) : Except Gap (Done c × Ext) :=
  (issue c table maxSteps s m).map fun (d, x) =>
    ({ d with fx := { d.fx with events := bodyEvents c table s m ++ d.fx.events } }, x)

end RjIsa.Mem.Cdna5.Issue
