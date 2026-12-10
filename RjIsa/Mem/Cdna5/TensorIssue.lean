-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Cdna5.Issue
import RjIsa.Mem.Cdna5.TensorRun

/-!
# Issuing a cdna5 tensor DMA instruction

The issue boundary of `TENSOR_LOAD_TO_LDS` / `TENSOR_STORE_FROM_LDS`
(`ComputeUnitCore::issue_instruction_impl` on a tensor DMA instruction), step by step as the O1
recorder drives it; `RjIsa.Mem.Cdna5.Issue.issue` is the boundary of the other memory classes.

1. Fetch the window at PC, decode it and run the form locked, as `Issue.issue` does. A body that
   fails (a descriptor group that cannot be read, a `prepare_tensor` check) fails the instruction:
   PC stays at it and the dispatch is cancelled.
2. The body's tensor request transfers in the same execution (`execute_tensor_dma`: the TENSORcnt
   it takes is released when the body returns; `Tensor.start`, one `Tensor.resume`). The
   instruction is not routed (request tag `none`).
   * `complete`: PC advances.
   * `unavailable`: the tensor pipeline keeps the instruction (`defer_unavailable`: TENSORcnt
     held, the wave in `vmRetry`, PC past it). Every later `step()` resumes the transfer from the
     element it stopped at (`retry_entries`, `resume_tensor_dma`); once it completes, TENSORcnt
     is released and the wave issues its next instruction in the same step.
   * Any other outcome: PC advances and the failure is handled as on cdna4
     (`handle_memory_access_failure`, `RjIsa.Mem.Issue.terminalFault`).

An active descriptor whose transfer is not modeled (`Tensor.Desc.modeled`) is a gap.
-/

namespace RjIsa.Mem.Cdna5.TensorIssue

open RjIsa.Exec RjIsa.Mem RjIsa.Mem.Issue

variable {c : WaveConfig}

/-- The steps after an `unavailable` execution, `fuel` of them at most: each resumes the transfer
(module docstring). `issuePc` is the instruction's PC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:419-472 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:3050-3052 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:1132-1140 @ e74d2436 -/
def retry (table : Nat → Option Exec.Cdna5.Form) (issuePc : BitVec 64) (fuel : Nat)
    (s : WaveState c) (t : Tensor.Dma) (m : MemSys) (tr : Trace) : Except Gap (Done c) :=
  match fuel with
  | 0 => .ok { post := s, fx := { step := true }, allow := [], mem := m, trace := tr }
  | fuel + 1 =>
    let (t, m) := Tensor.resume t (stamp s m)
    if t.outcome == .unavailable then
      retry table issuePc fuel s t m { tr with steps := tr.steps.push (stepOf true s) }
    else
      let s := { release s [.tensorcnt] with run := .running }
      if t.outcome == .complete then
        match RjIsa.Mem.Cdna5.Issue.issueNext table s m with
        | .error g => .error { reason := s!"after the retried tensor DMA: {g.reason}" }
        | .ok (u, fx, allow, m) =>
          .ok { post := u, fx := { step := true }, allow, mem := m,
                trace := { tr with steps := tr.steps.push (stepOf fx.step u) } }
      else .ok (terminalFault s t.outcome none issuePc m tr { step := true })

/-- The issue boundary of a tensor DMA instruction at PC (module docstring), `maxSteps` `step()`
calls at most.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3841-3864 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/tensor_dma.h:1087-1120 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:268-281 @ e74d2436 -/
def issue (c : WaveConfig) (table : Nat → Option Exec.Cdna5.Form) (maxSteps : Nat)
    (s : WaveState c) (m : MemSys) : Except Gap (Done c × RjIsa.Mem.Cdna5.Issue.Ext) :=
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
        else
          match formRequest f i s with
          | some (.tensor q) =>
            let desc := Tensor.Desc.parse q
            if desc.count != 0 && !desc.modeled then
              .error { reason := "tensor DMA transfer: gather, iterate, LDS padding, atomic \
                barrier or rank > 2" }
            else
              let (dma, m) := Tensor.resume (Tensor.start q s.lds.base.toNat s.lds.size.toNat m.lds)
                (stamp s m)
              let done : Except Gap (Done c) :=
                if dma.outcome == .complete then
                  let t := { t with pc := s.pc + size }
                  .ok { post := t, fx := { step := true }, allow := r.allow, mem := m,
                        trace := { steps := #[stepOf true t] } }
                else if dma.outcome == .unavailable then
                  let t := { acquire t [.tensorcnt] with pc := s.pc + size, run := .vmRetry }
                  (retry table s.pc (max 1 maxSteps - 1) t dma m { steps := #[stepOf true t] }).map
                    fun dn => { dn with allow := r.allow ++ dn.allow }
                else .ok (terminalFault { t with pc := s.pc + size } dma.outcome none s.pc m {} {})
              done.map fun dn => (dn, {})
          | _ => .error { reason := "the instruction hands no tensor DMA request over" }

/-- `issue` with the class body's events (`RjIsa.Mem.Cdna5.Issue.bodyEvents`) on its effects. -/
def issueWithEvents (c : WaveConfig) (table : Nat → Option Exec.Cdna5.Form) (maxSteps : Nat)
    (s : WaveState c) (m : MemSys) : Except Gap (Done c × RjIsa.Mem.Cdna5.Issue.Ext) :=
  (issue c table maxSteps s m).map fun (d, x) =>
    ({ d with fx := { d.fx with events := RjIsa.Mem.Cdna5.Issue.bodyEvents c table s m ++
      d.fx.events } }, x)

end RjIsa.Mem.Cdna5.TensorIssue
