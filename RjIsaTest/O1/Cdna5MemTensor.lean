-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.Cdna5Compare
import RjIsaTest.O1.MemRecord

/-!
# cdna5 O1 memory replay: the tensor DMA (hook)

The tensor classes (`TENSOR_LOAD_TO_LDS`, `TENSOR_STORE_FROM_LDS`; `tensorClasses` in
`RjIsaTest/O1/Cdna5MemCompare.lean`) do every global read and LDS write inside the body: their
callback request is the empty `other` request, and the record's boundary memory parts hold the
DMA's backing accesses (`m.callback.accesses`, `m.issue.accesses`) and LDS writes
(`m.callback.lds`, `m.issue.lds`, against the initial LDS image
`ldsInitial r.seed m.setup.layout.ldsBytes m.setup.ldsInit`). `isatest_o1_mem_cdna5` tallies
`tensorVerdict` under boundary `tensor` for these classes; it is `not-started`, never a failure,
until the cdna5 tensor DMA exists (`RjIsa/Mem/Cdna5/**`).

* `tensorVerdict` (p8-mem2): `r` is the record (its JSON in `r.json`), `cb` its callback view,
  `m` its memory part (setup, both boundaries' memory parts and effects); `pre` the pre-state
  with the case's memory setup (`withSetup`), `postCallback` / `postIssue` the recorded
  callback / issue post-states on it.
-/

namespace RjIsaTest.O1.Cdna5.Mem

open Lean RjIsa RjIsaTest.O1 RjIsaTest.O1.Mem

variable {c : WaveConfig}

/-- The tensor DMA verdict of a tensor-class record (`not-started` until the cdna5 tensor DMA
exists). -/
def tensorVerdict (_cmp : Comparator) (_hook : NanHook) (_table : Table) (_r _cb : Rec)
    (_m : MemRec) (_pre _postCallback _postIssue : WaveState c) : Verdict :=
  .notStarted

end RjIsaTest.O1.Cdna5.Mem
