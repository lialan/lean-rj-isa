-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Issue
import RjIsa.Mem.Cdna5.Issue
import RjIsa.Mem.Cdna5.TensorIssue

/-!
# The gfx1250 memory issue on the machine

`RjIsa.Mem.Cdna5.Issue.issue` runs the issue boundary of a gfx1250 memory instruction the way the
O1 recorder drives it: the first `step()` and, for an `unavailable` access, every later `step()`
until the access completes. The machine takes it apart as it takes gfx950's apart
(`RjIsa.Machine.memIssue`, `retryStep`): `memIssue` is the first step on the fetched window, which
keeps an `unavailable` request (`Mem.Cdna5.Pipe.Inflight`, with its wait-counter tokens and the
issue PC), and `retryStep` is one re-initiation of the kept request (`tick_pipelines`).
`RjIsa.Verify.MachineCdna5Mem.issue_eq` shows that `Mem.Cdna5.Issue.issue` is `memIssue` followed
by the retries.

The tensor DMA instructions (`TENSOR_LOAD_TO_LDS`, `TENSOR_STORE_FROM_LDS`) have their own issue
boundary, `RjIsa.Mem.Cdna5.TensorIssue.issue`: `tensorIssue` is its first step, which keeps an
`unavailable` transfer (`Mem.Cdna5.Tensor.Dma`) in the tensor DMA pipeline with TENSORcnt held,
and `retryStep` resumes it (`tensor_issue_eq`). `memIssueAll`, the machine's memory issue, takes
`tensorIssue` for an instruction that hands a tensor DMA request over and `memIssue` for the
others, as the O1 issue boundary does.

A memory violation (`ds_memviol`, a private atomic's MEMVIOL completion) leaves a pending memory
trap, which the machine delivers before the wave's next fetch (`Machine.Cdna5.preIssue`). A
request the model does not cover (a multicast load in a cluster of several workgroups, a tensor
transfer `Mem.Cdna5.Tensor.Desc.modeled` rejects) is a gap, as in `Mem.Cdna5.Issue` and
`Mem.Cdna5.TensorIssue`.
-/

namespace RjIsa.Machine.Cdna5

open RjIsa.Exec RjIsa.Mem RjIsa.Glue.Mem

variable {c : WaveConfig}

/-- A request in flight on a gfx1250 pipeline (what a slot keeps): a memory request of the scalar
or global pipeline, or a tensor DMA transfer of the tensor DMA pipeline. -/
inductive Pend where
  | pipe (f : Mem.Cdna5.Pipe.Inflight)
  | tensor (d : Mem.Cdna5.Tensor.Dma)

/-- `Mem.Cdna5.Issue.issueRouted` up to the retry: an `unavailable` access is kept.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4084-4125 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:199-252 @ e74d2436 -/
def issueRouted1 (vt : Option Variant) (pc size : BitVec 64) (s : WaveState c)
    (f : Mem.Cdna5.Pipe.Inflight) (t : Mem.Issue.Trace) (m : MemSys) :
    Except Gap (MemStepOf Pend c) :=
  let tokens := Mem.Issue.tokensOf vt f.p
  let s := Mem.Issue.acquire s tokens
  let (o, rj, f, m) := Mem.Cdna5.Pipe.initiate s f (Mem.Issue.stamp s m)
  if o == .unavailable then
    let s := { s with pc := pc + size, run := .vmRetry }
    .ok (.retained s { pending := .pipe f, tokens, issuePc := pc } m
      { t with steps := t.steps.push (Mem.Issue.stepOf true s) } [])
  else if o == .complete then
    match Mem.Cdna5.Pipe.complete s f m with
    | none => .error { reason := "memory completion not modeled" }
    | some (s, m) =>
      let s := { Mem.Issue.release s tokens with pc := pc + size }
      .ok (.done { post := s, fx := { step := true }, allow := [], mem := Mem.Issue.stamp s m,
                   trace := { t with steps := t.steps.push (Mem.Issue.stepOf true s) } })
  else
    let s := Mem.Issue.release s tokens
    match rj with
    | some (.execError e detail) =>
      .ok (.done (Mem.Issue.failInstruction { s with execError := some e } pc
        (Mem.Issue.stamp s m) { t with detail }))
    | some (.memviol _) =>
      .ok (.done (Mem.Cdna5.Issue.memoryViolation { s with pc := pc + size }
        (Mem.Issue.stamp s m) t {}))
    | _ =>
      .ok (.done (Mem.Issue.terminalFault { s with pc := pc + size } o rj pc
        (Mem.Issue.stamp s m) t {}))

/-- `Mem.Cdna5.Issue.issueRequest` up to the retry: route the request and issue it
(`issueRouted1`); the tensor DMA and an unmodeled multicast load are gaps.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1857-2036 @ e74d2436 -/
def issueRequest1 (d : Decode.Cdna5.DecodedInst) (i : Exec.Cdna5.Inst) (pc size : BitVec 64)
    (s : WaveState c) (req : Mem.Cdna5.MemRequest) (m : MemSys) : Except Gap (MemStepOf Pend c) :=
  let vt := Mem.Cdna5.Issue.metaOf i
  let info : InstInfo :=
    { mnemonic := d.mnemonic, fam := Mem.Cdna5.Issue.famOf d, vt := vt, pc := pc.toNat,
      processId := m.vmid, wavefrontId := s.ident.slot }
  let tag := req.tag
  match req with
  | .tensor _ => .error { reason := "the tensor DMA issue is not modeled here" }
  | .scalar q =>
    issueRouted1 vt pc size s { p := .scalar { req := q } }
      { requestTag := tag, routed := #[observeScalar info tag q] } m
  | .global q | .local q =>
    let q := Mem.Cdna5.Pipe.ldsSourceData c.waveSize.lanes s.exec m.lds q
    match Mem.Cdna5.Pipe.unmodeled s.ident.clusterSize.toNat q with
    | some w => .error { reason := s!"cdna5 {w} is not modeled at issue" }
    | none =>
      let pipe : Pipeline := if tag == "local" then .local else .global
      let (st, normalized, shared, dds, pre, memviol) :=
        Mem.Cdna5.Pipe.routeVector s vt pipe q.toVectorReq pc
      let obs := Mem.Cdna5.Pipe.observeVector s info tag st normalized shared pre m.lds.size memviol
      let block := if q.isBlockTransfer then some q.blockDwordMask else none
      issueRouted1 vt pc size s { p := .vector st, dds, memviol, block }
        { requestTag := tag, issuePc := if pipe == .global then some pc else none,
          routed := #[obs] } m

/-- Prepend the body's allowances to a memory step. -/
def withAllow (al : List Allow) : MemStepOf Pend c → MemStepOf Pend c
  | .done d => .done { d with allow := al ++ d.allow }
  | .retained s r m t al' => .retained s r m t (al ++ al')

/-- `Mem.Cdna5.Issue.issue` after its fetch, up to the retry: the issue of a gfx1250 memory
instruction on the fetched window `w`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3368-3406 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4084-4134 @ e74d2436 -/
def memIssue (c : WaveConfig) (table : Nat → Option Exec.Cdna5.Form) (w : Array (BitVec 32))
    (s : WaveState c) (m : MemSys) : Except Gap (MemStepOf Pend c) :=
  match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w with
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
        if t.execError.isSome then
          .ok (.done (Mem.Issue.failInstruction t s.pc m { detail := none }))
        else if t.trap.pendingAluCauses &&& t.aluExceptionTrapEnables != 0 then
          .error { reason := "ALU exception delivery is not modeled" }
        else if f.mem.isNone && f.memAt.isNone && (Mem.Cdna5.Gen.Meta.classMeta i.cls).isSome then
          .error { reason := s!"cdna5 memory class {i.cls} has a form without a memory body" }
        else
          match Mem.Cdna5.formRequest f i s with
          | none =>
            let t := { t with pc := s.pc + size }
            .ok (.done { post := t, fx := { step := true }, allow := r.allow, mem := m,
                         trace := { steps := #[Mem.Issue.stepOf true t] } })
          | some req => (issueRequest1 d i s.pc size t req m).map (withAllow r.allow)

/-- `Mem.Cdna5.TensorIssue.issue` after its fetch, up to the retry: the issue of a tensor DMA
instruction on the fetched window `w`. The transfer runs in the same execution; an `unavailable`
one is kept with TENSORcnt held (the wave in `vmRetry`, PC past it).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3841-3864 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:1087-1120 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:268-281 @ e74d2436 -/
def tensorIssue (c : WaveConfig) (table : Nat → Option Exec.Cdna5.Form) (w : Array (BitVec 32))
    (s : WaveState c) (m : MemSys) : Except Gap (MemStepOf Pend c) :=
  match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w with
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
        if t.execError.isSome then
          .ok (.done (Mem.Issue.failInstruction t s.pc m { detail := none }))
        else
          match Mem.Cdna5.formRequest f i s with
          | some (.tensor q) =>
            let desc := Mem.Cdna5.Tensor.Desc.parse q
            if desc.count != 0 && !desc.modeled then
              .error { reason := "tensor DMA transfer: gather, iterate, LDS padding, atomic \
                barrier or rank > 2" }
            else
              let (dma, m) := Mem.Cdna5.Tensor.resume
                (Mem.Cdna5.Tensor.start q s.lds.base.toNat s.lds.size.toNat m.lds)
                (Mem.Issue.stamp s m)
              if dma.outcome == .complete then
                let t := { t with pc := s.pc + size }
                .ok (.done { post := t, fx := { step := true }, allow := r.allow, mem := m,
                             trace := { steps := #[Mem.Issue.stepOf true t] } })
              else if dma.outcome == .unavailable then
                let t :=
                  { Mem.Issue.acquire t [.tensorcnt] with pc := s.pc + size, run := .vmRetry }
                .ok (.retained t
                  { pending := .tensor dma, tokens := [.tensorcnt], issuePc := s.pc } m
                  { steps := #[Mem.Issue.stepOf true t] } r.allow)
              else
                .ok (.done (Mem.Issue.terminalFault { t with pc := s.pc + size } dma.outcome none
                  s.pc m {} {}))
          | _ => .error { reason := "the instruction hands no tensor DMA request over" }

/-- The instruction on the window hands a tensor DMA request over (`Mem.Cdna5.Issue.handsOverTensor`
on the fetched window: the form's request on the wave's state). -/
def handsOverTensor (c : WaveConfig) (table : Nat → Option Exec.Cdna5.Form)
    (w : Array (BitVec 32)) (s : WaveState c) : Bool :=
  match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w with
  | .error _ => false
  | .ok (d, _) =>
    let i := Step.Cdna5.instOfDecoded d
    match (table i.cls).bind (Mem.Cdna5.formRequest · i s) with
    | some (.tensor _) => true
    | _ => false

/-- The machine's memory issue on the fetched window: `tensorIssue` for a tensor DMA instruction
that hands its request over (`handsOverTensor`), else `memIssue`. -/
def memIssueAll (c : WaveConfig) (table : Nat → Option Exec.Cdna5.Form) (w : Array (BitVec 32))
    (s : WaveState c) (m : MemSys) : Except Gap (MemStepOf Pend c) :=
  if handsOverTensor c table w s then tensorIssue c table w s m else memIssue c table w s m

/-- One step of `Mem.Cdna5.Issue.retry` (`retry_entries` for the wave's entry): re-initiate the
kept request; on completion release the counters and resume the wave; on a failure release them,
resume and handle the terminal fault. A kept tensor DMA transfer resumes
(`Mem.Cdna5.TensorIssue.retry`, `resume_tensor_dma`) the same way.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:419-479 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:148-197 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:1132-1140 @ e74d2436 -/
def retryStep (tokens : List WaitCounterType) (issuePc : BitVec 64) (s : WaveState c)
    (p : Pend) (m : MemSys) (t : Mem.Issue.Trace) (fx0 : Effects) :
    Except Gap (RetryStepOf Pend c) :=
  match p with
  | .pipe f =>
    let (o, rj, f, m) := Mem.Cdna5.Pipe.initiate s f (Mem.Issue.stamp s m)
    if o == .unavailable then .ok (.waiting (.pipe f) m)
    else if o == .complete then
      match Mem.Cdna5.Pipe.complete s f m with
      | none => .error { reason := "memory completion not modeled" }
      | some (s, m) => .ok (.completed { Mem.Issue.release s tokens with run := .running } m)
    else
      let s := { Mem.Issue.release s tokens with run := .running }
      match rj with
      | some (.execError _ _) => .error { reason := "an execution error on retry is not modeled" }
      | some (.memviol _) => .error { reason := "a memory violation on retry is not modeled" }
      | _ => .ok (.failed (Mem.Issue.terminalFault s o rj issuePc (Mem.Issue.stamp s m) t fx0))
  | .tensor d =>
    let (d, m) := Mem.Cdna5.Tensor.resume d (Mem.Issue.stamp s m)
    if d.outcome == .unavailable then .ok (.waiting (.tensor d) m)
    else
      let s := { Mem.Issue.release s tokens with run := .running }
      if d.outcome == .complete then .ok (.completed s m)
      else .ok (.failed (Mem.Issue.terminalFault s d.outcome none issuePc m t fx0))

/-- The kept request waits in the scalar pipeline. -/
def pendScalar : Pend → Bool
  | .pipe f =>
    match f.p with
    | .scalar _ => true
    | .vector _ => false
  | .tensor _ => false

/-- The kept request is a tensor DMA transfer (the tensor DMA pipeline). -/
def pendTensor : Pend → Bool
  | .pipe _ => false
  | .tensor _ => true

end RjIsa.Machine.Cdna5
