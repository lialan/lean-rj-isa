-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.Cdna5Compare
import RjIsaTest.O1.MemRecord

/-!
# cdna5 O1 memory replay: the issue and deferred boundaries (hooks)

`isatest_o1_mem_cdna5` replays the callback boundary itself
(`RjIsaTest.O1.Cdna5.Mem.verdictCallback`). The issue boundary (`ComputeUnitCore::step()` with
the memory pipeline: routing, translation, backing accesses, faults, `issue.request_delta`) and
the deferred cluster-multicast transaction of the `gate_deferred` records (`deferred.*`: the held
request, the state at `S_WAIT_ASYNCCNT`, delivery) need the cdna5 memory pipeline, which the
memory units add (`RjIsa/Mem/Cdna5/**`): until then both verdicts are `not-started` and counted
as such, never as failures.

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

/-- The issue-boundary verdict of a cdna5 memory record (`not-started` until the cdna5 memory
pipeline exists). -/
def issueVerdict (_cmp : Comparator) (_hook : NanHook) (_table : Table) (_r : Rec) (_m : MemRec)
    (_pre _post : WaveState c) : Verdict :=
  .notStarted

/-- The verdict of a `gate_deferred` record's deferred transaction (`not-started` until the
cluster-multicast `Deferred` request exists). -/
def deferredVerdict (_cmp : Comparator) (_hook : NanHook) (_table : Table) (_r : Rec)
    (_m : MemRec) (_d : Json) (_pre : WaveState c) : Verdict :=
  .notStarted

end RjIsaTest.O1.Cdna5.Mem
