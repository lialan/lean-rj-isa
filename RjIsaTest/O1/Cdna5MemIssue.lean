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
request, the state at `S_WAIT_ASYNCCNT`, delivery) run on the cdna5 memory pipeline
(`RjIsa/Mem/Cdna5/**`; the issue boundary is `RjIsa.Mem.Cdna5.Issue`). A record a hook does not
cover (no form, a tensor DMA hand-over) is `not-started` and counted as such, never as a failure.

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

/-- A record field the model computes but cdna4's comparison fixes: compared with the model's
value `got`, then set to cdna4's `fixed`. -/
def cdna5Field (row : Fields) (where_ key : String) (got fixed : FieldVal) : Except String Fields :=
  match row.get? key with
  | none => .ok row
  | some v =>
    if v == got then .ok (row.map fun (k, w) => if k == key then (k, fixed) else (k, w))
    else .error s!"{where_}.{key}: want {repr v} got {repr got}"

/-- The record's issue memory part with what gfx1250 adds to the routed observations
(`flat_dds_lane_mask`, `force_l1_bypass`, which cdna4's comparison fixes at 0 and false) checked
against the model's (`RjIsa.Mem.Cdna5.Issue.Ext`) and set to cdna4's values, for
`compareIssueMem` to compare the rest. -/
def withCdna5Routed (want : BoundaryMem) (x : RjIsa.Mem.Cdna5.Issue.Ext) :
    Except String BoundaryMem := do
  let routed ← want.routed.zipIdx.mapM fun (row, k) => do
    let (dds, bypass) := x.routed.getD k (0, false)
    let row ← cdna5Field row s!"routed[{k}]" "flat_dds_lane_mask" (.scalar (.num dds))
      (.scalar (.num 0))
    cdna5Field row s!"routed[{k}]" "force_l1_bypass" (.scalar (.bool bypass))
      (.scalar (.bool false))
  pure { want with routed }

/-- The issue-boundary verdict of a cdna5 memory record: `not-started` without a form or for the
tensor DMA (its own `tensor` boundary: an `other` request in the record, or a form handing a tensor
request over, `RjIsa.Mem.Cdna5.Issue.handsOverTensor`); a gap of the model; else the cdna4
comparisons (`RjIsaTest.O1.Mem.verdictMemIssue`) on `RjIsa.Mem.Cdna5.Issue.issueWithEvents` from
`pre` on the case's memory (`memSysOf`), the routed observations' gfx1250 fields first
(`withCdna5Routed`). -/
def issueVerdict (cmp : Comparator) (hook : NanHook) (table : Table) (r : Rec) (m : MemRec)
    (pre post : WaveState c) : Verdict :=
  let ms := memSysOf r.seed r.words m.setup
  if (table r.cls).isNone || m.issue.requestTag == "other" ||
      RjIsa.Mem.Cdna5.Issue.handsOverTensor c table pre ms then .notStarted else
  match RjIsa.Mem.Cdna5.Issue.issueWithEvents c table m.setup.maxSteps pre ms with
  | .error g => .gap g.reason
  | .ok (d, x) =>
    let ldsPre := ldsInitial r.seed m.setup.layout.ldsBytes m.setup.ldsInit
    match ((Cdna5.compareStates cmp hook r d.allow post d.post).map (s!"state: {·}")).orElse
        fun _ => ((compareEffects r d.fx d.post).orElse fun _ =>
          compareExtraEffects m.issueEffects d.trace).orElse fun _ =>
            match withCdna5Routed m.issue x with
            | .error e => some e
            | .ok want => compareIssueMem r.seed m.setup want ldsPre d.trace d.mem with
    | some e => .fail e
    | none => .pass

/-- The verdict of a `gate_deferred` record's deferred transaction (`not-started` until the
cluster-multicast `Deferred` request exists). -/
def deferredVerdict (_cmp : Comparator) (_hook : NanHook) (_table : Table) (_r : Rec)
    (_m : MemRec) (_d : Json) (_pre : WaveState c) : Verdict :=
  .notStarted

end RjIsaTest.O1.Cdna5.Mem
