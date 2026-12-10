-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.Cdna5Compare
import RjIsaTest.O1.MemRecord
import RjIsaTest.O1.MemIssue
import RjIsa.Mem.Cdna5.TensorRun
import RjIsa.Mem.Cdna5.Form

/-!
# cdna5 O1 memory replay: the tensor DMA

The tensor classes (`TENSOR_LOAD_TO_LDS`, `TENSOR_STORE_FROM_LDS`; `tensorClasses` in
`RjIsaTest/O1/Cdna5MemCompare.lean`) do every global access and LDS write inside the body: their
callback request is the empty `other` request, and the record's boundary memory parts hold the
DMA's backing accesses (`m.callback.accesses`, `m.issue.accesses`) and LDS writes
(`m.callback.lds`, `m.issue.lds`, against the initial LDS image
`ldsInitial r.seed m.setup.layout.ldsBytes m.setup.ldsInit`). `isatest_o1_mem_cdna5` tallies
`tensorVerdict` under boundary `tensor` for these classes.

`tensorVerdict` runs the class body (`RjIsa.Mem.Cdna5.Tensor.body`) on the locked pre-state; an
active descriptor whose transfer is not modeled (`RjIsa.Mem.Cdna5.Tensor.Desc.modeled`) is a gap.
The request it hands over runs on the case's memory (`memSysOf`, the wave's `vmcnt`/`lgkmcnt` stamped on each access)
and the wave's LDS window:

* at the callback boundary, one execution (`RjIsa.Mem.Cdna5.Tensor.resume`): the recorder calls
  the body once, so an `unavailable` access ends it with no LDS write;
* at the issue boundary, the executions of the `vmRetry` steps (`RjIsa.Mem.Cdna5.Tensor.retry`,
  at most `max_steps`): an `unavailable` access is retried from the same element on the next
  step, after which the transfer completes.

A body that fails hands over nothing and transfers nothing. Each boundary compares what the DMA
leaves behind: the backing accesses with their data and counters, the fault-reporter calls, the
translation-fault count, the touched data pages and their final bytes, and the LDS runs. The
register state, the effects, the steps and the fetches are the callback and issue verdicts'.
-/

namespace RjIsaTest.O1.Cdna5.Mem

open Lean RjIsa RjIsaTest.O1 RjIsaTest.O1.Mem

variable {c : WaveConfig}

/-- What a tensor DMA left in `ms`, compared with a boundary's memory part (`want`; `ldsPre` the
initial LDS image). -/
def compareDmaMem (seed : UInt64) (setup : MemSetup) (want : BoundaryMem) (ldsPre : ByteArray)
    (ms : RjIsa.Mem.MemSys) : Option String := Id.run do
  if let some d := compareRows "accesses" want.accesses (ms.vm.log.map accessVals)
      (compareFields accessFields .exact) then return some d
  if let some d := compareRows "faults" want.faults
      (ms.vm.faults.map fun (a, k) => #[("addr", .num a), ("kind", .str k.name)])
      (compareObj faultMembers) then return some d
  if want.translationFaults != ms.vm.translationFaults then
    return some s!"translation_faults: want {want.translationFaults} got {ms.vm.translationFaults}"
  let touched := ms.vm.pages.qsort (· < ·)
  if want.pagesTouched != touched then
    return some s!"pages_touched: want {want.pagesTouched.size} pages got {touched.size}"
  unless runsEq (pageRuns seed setup ms.vm touched) want.pages do
    return some s!"pages: the final bytes of the touched pages differ"
  let ldsRuns := diffRuns 0 ldsPre ⟨ms.lds.map (·.toNat.toUInt8)⟩
  unless runsEq ldsRuns want.lds do
    return some s!"lds: want {want.lds.size} runs got {ldsRuns.size} (first {(ldsRuns[0]?.map (·.at_))} vs {(want.lds[0]?.map (·.at_))})"
  return none

/-- The tensor DMA verdict of a tensor-class record (module docstring). -/
def tensorVerdict (_cmp : Comparator) (_hook : NanHook) (_table : Table) (r _cb : Rec)
    (m : MemRec) (pre _postCallback _postIssue : WaveState c) : Verdict :=
  match decodeFirst r.words with
  | .error e => .gap s!"cdna5 decode: {e}"
  | .ok (dd, _) =>
    let i := Step.Cdna5.instOfDecoded dd
    let st := RjIsa.Mem.Cdna5.lockedPre pre
    match (ExceptT.run (RjIsa.Mem.Cdna5.Tensor.body (i.cls == 1448) c i)).run
        (Operand.readLoc st) with
    | .error g => .gap g.reason
    | .ok res =>
      let sys0 := memSysOf r.seed r.words m.setup
      let sys := { sys0 with vm := { sys0.vm with
        counters := (pre.wait.vmcnt.toNat, pre.wait.lgkmcnt.toNat) } }
      let ldsPre := ldsInitial r.seed m.setup.layout.ldsBytes m.setup.ldsInit
      let run : Option (RjIsa.Mem.MemSys × RjIsa.Mem.MemSys) := match res.req with
        | some (.tensor q) =>
          let d := RjIsa.Mem.Cdna5.Tensor.Desc.parse q
          if d.count != 0 && !d.modeled then none
          else
            let t := RjIsa.Mem.Cdna5.Tensor.start q pre.lds.base.toNat pre.lds.size.toNat sys.lds
            some ((RjIsa.Mem.Cdna5.Tensor.resume t sys).2,
              (RjIsa.Mem.Cdna5.Tensor.retry m.setup.maxSteps t sys).2)
        | _ => some (sys, sys)
      match run with
      | none => .gap "tensor DMA transfer: gather, iterate, LDS padding, atomic barrier or rank > 2"
      | some (atCallback, atIssue) =>
        match compareDmaMem r.seed m.setup m.callback ldsPre atCallback with
        | some e => .fail s!"tensor callback: {e}"
        | none =>
          match compareDmaMem r.seed m.setup m.issue ldsPre atIssue with
          | some e => .fail s!"tensor issue: {e}"
          | none => .pass

end RjIsaTest.O1.Cdna5.Mem
