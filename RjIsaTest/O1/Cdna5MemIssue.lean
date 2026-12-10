-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.Cdna5Compare
import RjIsaTest.O1.MemRecord
import RjIsaTest.O1.MemIssue
import RjIsa.Mem.Cdna5.Issue

/-!
# cdna5 O1 memory replay: the issue and deferred boundaries (hooks)

`isatest_o1_mem_cdna5` replays the callback boundary itself
(`RjIsaTest.O1.Cdna5.Mem.verdictCallback`). The issue boundary (`ComputeUnitCore::step()` with
the memory pipeline: routing, translation, backing accesses, faults, `issue.request_delta`) and
the deferred cluster-multicast transaction of the `gate_deferred` records (`deferred.*`: the held
request, the state at `S_WAIT_ASYNCCNT`, delivery) need the cdna5 memory pipeline, which the
memory units add (`RjIsa/Mem/Cdna5/**`; the issue boundary is `RjIsa.Mem.Cdna5.Issue`): until
then a verdict is `not-started` and counted as such, never as a failure.

* `issueVerdict` (p8-mem1, then p8-mem2 for its classes): the cdna4 analogue is
  `RjIsaTest.O1.Mem.verdictMemIssue` (state, effects, `compareIssueMem` on the boundary's memory
  part). `pre` is the record's pre-state with the case's memory setup (`withMem`, and the
  deferred gate's cluster placement), `post` the recorded issue post-state on it; `m.issue` and
  `m.issueEffects` hold the recorded memory part and effects.
* `deferredVerdict` (p8-mem2): `d` is the record's `deferred` object (cluster, tail, submits,
  wait steps, `at_wait`, `after`, LDS runs), `pre` as above.
-/

namespace RjIsaTest.O1.Cdna5.Mem

open Lean RjIsa RjIsaTest.O1 RjIsaTest.O1.Mem

variable {c : WaveConfig}

/-- The issue-boundary verdict of a cdna5 memory record: `not-started` without a form or for the
tensor DMA (its own `tensor` boundary); a gap of the model; else the cdna4 comparisons
(`RjIsaTest.O1.Mem.verdictMemIssue`) on `RjIsa.Mem.Cdna5.Issue.issueWithEvents` from `pre` on the
case's memory (`memSysOf`). -/
def issueVerdict (cmp : Comparator) (hook : NanHook) (table : Table) (r : Rec) (m : MemRec)
    (pre post : WaveState c) : Verdict :=
  if (table r.cls).isNone || m.issue.requestTag == "other" then .notStarted else
  match RjIsa.Mem.Cdna5.Issue.issueWithEvents c table m.setup.maxSteps pre
      (memSysOf r.seed r.words m.setup) with
  | .error g => .gap g.reason
  | .ok d =>
    let ldsPre := ldsInitial r.seed m.setup.layout.ldsBytes m.setup.ldsInit
    match ((Cdna5.compareStates cmp hook r d.allow post d.post).map (s!"state: {·}")).orElse
        fun _ => ((compareEffects r d.fx d.post).orElse fun _ =>
          compareExtraEffects m.issueEffects d.trace).orElse fun _ =>
            compareIssueMem r.seed m.setup m.issue ldsPre d.trace d.mem with
    | some e => .fail e
    | none => .pass

/-- The verdict of a `gate_deferred` record's deferred transaction (`not-started` until the
cluster-multicast `Deferred` request exists). -/
def deferredVerdict (_cmp : Comparator) (_hook : NanHook) (_table : Table) (_r : Rec)
    (_m : MemRec) (_d : Json) (_pre : WaveState c) : Verdict :=
  .notStarted

end RjIsaTest.O1.Cdna5.Mem
