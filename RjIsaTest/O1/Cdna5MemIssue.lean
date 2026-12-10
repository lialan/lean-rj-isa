-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.MemIssue
import RjIsa.Mem.Cdna5.TensorIssue
import RjIsaTest.O1.Cdna5Compare
import RjIsaTest.O1.MemRecord
import RjIsa.Mem.Cdna5.Issue

/-!
# cdna5 O1 memory replay: the issue and deferred boundaries (hooks)

`isatest_o1_mem_cdna5` replays the callback boundary itself
(`RjIsaTest.O1.Cdna5.Mem.verdictCallback`). The issue boundary (`ComputeUnitCore::step()` with
the memory pipeline: routing, translation, backing accesses, faults, `issue.request_delta`) and
the deferred cluster-multicast transaction of the `gate_deferred` records (`deferred.*`: the held
request, the state at `S_WAIT_ASYNCCNT`, delivery) run on the cdna5 memory pipeline
(`RjIsa/Mem/Cdna5/**`; the issue boundary is `RjIsa.Mem.Cdna5.Issue`, and
`RjIsa.Mem.Cdna5.TensorIssue` for a tensor DMA hand-over). A record a hook does not cover (no
form) is `not-started` and counted as such, never as a failure.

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

/-- The issue-boundary verdict of a cdna5 memory record: `not-started` without a form or for an
`other` request in the record; a gap of the model; else the cdna4 comparisons
(`RjIsaTest.O1.Mem.verdictMemIssue`) on `RjIsa.Mem.Cdna5.Issue.issueWithEvents` from `pre` on the
case's memory (`memSysOf`), or `RjIsa.Mem.Cdna5.TensorIssue.issueWithEvents` when the form hands
a tensor DMA request over (`RjIsa.Mem.Cdna5.Issue.handsOverTensor`), the routed observations'
gfx1250 fields first (`withCdna5Routed`). -/
def issueVerdict (cmp : Comparator) (hook : NanHook) (table : Table) (r : Rec) (m : MemRec)
    (pre post : WaveState c) : Verdict :=
  let ms := memSysOf r.seed r.words m.setup
  if (table r.cls).isNone || m.issue.requestTag == "other" then .notStarted else
  let issued := if RjIsa.Mem.Cdna5.Issue.handsOverTensor c table pre ms then
      RjIsa.Mem.Cdna5.TensorIssue.issueWithEvents c table m.setup.maxSteps pre ms
    else RjIsa.Mem.Cdna5.Issue.issueWithEvents c table m.setup.maxSteps pre ms
  match issued with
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

/-- The verdict of a `gate_deferred` record's deferred transaction (compared once the
cluster-multicast `Deferred` request exists). -/
def deferredVerdict (_cmp : Comparator) (_hook : NanHook) (_table : Table) (r : Rec)
    (m : MemRec) (d : Json) (pre : WaveState c) : Verdict :=
  -- p8-mem2. The class body (`RjIsa.Mem.Cdna5.Flat`) runs on the locked pre-state; its request's
  -- response bytes are read from the case's memory (`memSysOf`; an access that does not complete
  -- is a gap) and complete through `RjIsa.Mem.Cdna5.Cluster.complete` on the recorder's cluster
  -- (`lds_targets`: every rank the mask selects below the cluster size, the issuing rank on this
  -- compute unit with the case's LDS base, the others on none with workgroup 0x100 + rank) and
  -- its deferring engine (`delivered`: the held transactions, `bytes_written`: their
  -- `Txn.deliver`). The tail is `S_WAIT_ASYNCCNT` (`wait_for`: the ASYNCcnt threshold imm & 63,
  -- the others at their no-wait values; WAITCNT while unsatisfied). Compared: `targets_calls`,
  -- `submits`, `wait_steps`, `at_wait_diff`, `lds_at_wait`, `delivered`, `bytes_written`,
  -- `after_steps`, `after_diff`, `lds_after`; `at_wait` / `after` are the issue post-state with
  -- these diffs, the issue post-state being the issue verdict's.
  -- Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sopp_exec.cpp:216-219 @ e74d2436
  -- Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:787-792 @ e74d2436
  let h32 (n : Nat) : Json := .str ("0x" ++ hexDigits 8 n)
  let pcJ (n : Nat) : Json := .str (hex64 (BitVec.ofNat 64 n))
  let waitJ (w : WaitCounters) : Json := toJson ((counters w).map (·.toNat))
  let bytesOf (a : Array (BitVec 8)) : ByteArray := ⟨a.map (·.toNat.toUInt8)⟩
  let runsJ (rs : Array ByteRun) : Json := .arr (rs.map (renderRun "off" 8))
  let check (key : String) (got : Json) : Option String :=
    match d.getObjVal? key with
    | .ok want =>
      if want.compress == got.compress then none
      else some s!"deferred.{key}: want {want.compress.take 240} got {got.compress.take 240}"
    | .error e => some s!"deferred.{key}: {e}"
  let tailWord : Option Nat := do
    let ws ← (d.getObjValAs? (Array String) "tail").toOption
    hexNat? (← ws[0]?)
  match decodeFirst r.words, tailWord with
  | .error e, _ => .gap s!"cdna5 decode: {e}"
  | _, none => .gap "deferred: no tail word"
  | .ok (dd, _), some tw =>
    let i := Step.Cdna5.instOfDecoded dd
    let tailCls := match decodeFirst #[BitVec.ofNat 32 tw] with
      | .ok (td, _) => (Step.Cdna5.instOfDecoded td).cls
      | .error _ => 0
    match RjIsa.Mem.Cdna5.Flat.vglobal i.cls with
    | none => .gap s!"deferred: class {i.cls} is not a VGLOBAL class"
    | some s =>
      if tailCls != 178 then .gap s!"deferred: tail class {tailCls} is not S_WAIT_ASYNCCNT" else
      let st := (pre.clearExecError.consumeSetregVgprMsbHazard).2
      match (ExceptT.run (s.body { scratchLaneSize := pre.scratch.laneSize } c i)).run
          (Operand.readLoc st) with
      | .error g => .gap g.reason
      | .ok res =>
        match res.req with
        | some (.global q) =>
          let sys := memSysOf r.seed r.words m.setup
          let bpl := q.numElems * q.elemSize
          let (ok, resp, _) := (List.range q.wfSize).foldl
            (fun (acc : Bool × Array (BitVec 8) × RjIsa.Mem.Vm) l =>
              let (ok, buf, vm) := acc
              if !ok || !q.laneMask.getLsbD l then (ok, buf, vm)
              else
                let (o, _, buf, vm) :=
                  vm.transfer .read (q.perLaneAddr.toArray.getD l 0).toNat bpl (l * bpl) 0 buf
                (o == .complete, buf, vm))
            (true, Array.replicate (q.wfSize * bpl) (0 : BitVec 8), sys.vm)
          if !ok then .gap "deferred: an issue access does not complete" else
          let place : RjIsa.Mem.Cdna5.Cluster.Place :=
            { dispatchId := pre.ident.dispatchId.toNat, wgId := pre.ident.wgId.toNat,
              rank := pre.ident.clusterRank.toNat, size := pre.ident.clusterSize.toNat }
          let ldsBase := pre.lds.base.toNat
          let recorder (mask : Nat) : List RjIsa.Mem.Cdna5.Cluster.Target :=
            (List.range (min place.size RjIsa.Mem.Cdna5.Cluster.maskBits)).filterMap fun rk =>
              if mask &&& RjIsa.Mem.Cdna5.Cluster.rankMask rk == 0 then none
              else if rk == place.rank then
                some { cu := .self, wgId := place.wgId, ldsBase, rank := rk }
              else some { cu := .none, wgId := 0x100 + rk, ldsBase := 0, rank := rk }
          let (comp, calls) := RjIsa.Mem.Cdna5.Cluster.complete q place (some recorder) resp sys.lds
          let (ldsWait, txns) := match comp with
            | .direct l => (l, [])
            | .deferred t => (sys.lds, [t])
          let (ldsAfter, written) := txns.foldl (fun (l, n) t =>
            let (l, k, _) := t.deliver l
            (l, n + k)) (ldsWait, 0)
          let held := txns.length
          let w1 := { pre.wait with asynccnt := BitVec.ofNat 8 (min (pre.wait.asynccnt.toNat + held) 63) }
          let w2 := { w1 with asynccnt := BitVec.ofNat 8 (w1.asynccnt.toNat - held) }
          let target : WaitTarget := { asynccnt := BitVec.ofNat 8 (tw % 2 ^ 16 % 64) }
          let sat := target.satisfied w1
          let tailPc := kCodePc + 4 * r.words.size
          let atPc := if sat then tailPc + 8 else tailPc + 4
          let step (run : String) (pc : Nat) (w : WaitCounters) : Json :=
            Json.mkObj [("ret", toJson true), ("run", .str run), ("pc", pcJ pc), ("wait", waitJ w)]
          let diffJ (pc : Nat) (misc : List (String × Json)) : Json :=
            Json.mkObj [("frame", Json.mkObj [("pc", pcJ pc)]), ("misc", Json.mkObj misc),
              ("s", Json.mkObj []), ("t", Json.mkObj []), ("v", Json.mkObj [])]
          let txnJ (t : RjIsa.Mem.Cdna5.Cluster.Txn) : Json := Json.mkObj
            [("dispatch_id", toJson t.dispatchId), ("source_wg_id", toJson t.sourceWgId),
             ("source_cluster_rank", toJson t.sourceRank), ("source_lds_base", h32 t.sourceLdsBase),
             ("mcast_mask", h32 t.mcastMask), ("source_rank_selected", toJson t.sourceRankSelected),
             ("wait_counter_type", toJson (RjIsa.Mem.waitCounterValue t.waitCounter)),
             ("bytes_per_lane", toJson t.bytesPerLane), ("wf_size", toJson t.wfSize),
             ("lane_mask", .str ("0x" ++ hexDigits 16 t.laneMask.toNat)),
             ("per_lane_addr", toJson t.perLaneAddr),
             ("per_lane_global_addr",
               .str (String.join (t.perLaneGlobal.toList.map fun a => hexDigits 16 a.toNat))),
             ("per_lane_lds_addr",
               .str (String.join (t.perLaneLds.toList.map fun a => hexDigits 8 a.toNat))),
             ("payload", .str (String.join (t.payload.toList.map fun b => hexDigits 2 b.toNat))),
             ("targets", .arr (t.targets.toArray.map fun g => Json.mkObj
               [("cu", .str (match g.cu with | .self => "self" | .none => "none" | .other => "other")),
                ("wg_id", toJson g.wgId), ("lds_base", h32 g.ldsBase),
                ("cluster_rank", toJson g.rank)])),
             ("completion", toJson true)]
          let checks : List (Option String) :=
            [check "targets_calls" (.arr (calls.toArray.map fun (mask, n) => Json.mkObj
               [("dispatch_id", toJson place.dispatchId), ("wg_id", toJson place.wgId),
                ("mask", h32 mask), ("returned", toJson n)])),
             check "submits" (.arr (txns.toArray.map txnJ)),
             check "wait_steps" (.arr (if sat then #[step "running" (tailPc + 4) w1,
                 step "running" (tailPc + 8) w1]
               else #[step "waitcnt" (tailPc + 4) w1, step "waitcnt" (tailPc + 4) w1])),
             check "at_wait_diff" (diffJ atPc ((if sat then [] else [("run", .str "waitcnt")]) ++
               (if target == pre.waitTarget then []
                else [("wait_target", toJson ((targets target).map (·.toNat)))]))),
             check "lds_at_wait" (runsJ (diffRuns 0 (bytesOf sys.lds) (bytesOf ldsWait))),
             check "delivered" (toJson held),
             check "bytes_written" (toJson written),
             check "after_steps" (.arr #[step "running" (atPc + 4) w2]),
             check "after_diff" (diffJ (atPc + 4) ((if sat then [] else [("run", .str "running")]) ++
               (if w2 == w1 then [] else [("wait", waitJ w2)]))),
             check "lds_after" (runsJ (diffRuns 0 (bytesOf ldsWait) (bytesOf ldsAfter)))]
          match checks.findSome? id with
          | some e => .fail e
          | none => .pass
        | _ => .gap "deferred: the body hands over no global request"

end RjIsaTest.O1.Cdna5.Mem
