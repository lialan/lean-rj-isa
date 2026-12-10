-- SPDX-License-Identifier: MIT
import RjIsa.Mem.Cdna5.Request
import RjIsa.Mem.Pipeline

/-!
# cdna5 cluster LDS multicast: the deferred request

The completion of a cluster async load to LDS (`CLUSTER_LOAD_ASYNC_TO_LDS_*`, a request with
`cluster_multicast`; `complete_lds_dst_load` in `memory_pipeline.cpp`):

* **Downgrade.** In a cluster of one workgroup (`cluster_size <= 1`), as for an ordinary async
  load, each lane writes its response bytes to its own LDS address at completion
  (`write_lds_dst_load_direct`, cdna5 write mask `lane_mask` without the invalid LDS lanes): the
  request completes at issue and its `ASYNCcnt` is released (`Completion.direct`).
* **Multicast.** Otherwise the request resolves its LDS targets
  (`resolve_lds_write_targets`: the cluster's `lds_targets` for a nonzero mask, else, when the
  mask selects the issuing rank, the issuing workgroup itself), becomes one participant
  transaction (`make_cluster_lds_multicast_transaction`: the request's lanes, addresses and
  response bytes) and is submitted to the compute unit's multicast engine. An engine that defers
  (`ClusterLdsMulticastResult::Deferred`) takes the completion: the request is the `Deferred`
  request (`Completion.deferred`), its `ASYNCcnt` held until the engine delivers it and runs
  the completion.
* **Delivery** (`Txn.deliver`, the writes `ImmediateClusterLdsMulticastEngine` performs at
  submission and a deferring engine at delivery): nothing when the mask does not select the
  issuing rank; else each lane of `lane_mask` with a valid LDS address writes its bytes into the
  issuing workgroup's own LDS window (its target), skipping an address whose bytes pass the end
  of the LDS. Peers receive data only from their own transactions.

The cluster's `lds_targets` is outside the wave (`ComputeUnitCore::ClusterOperations`): the
model takes it as a function of the mask (`none` without cluster operations).
-/

namespace RjIsa.Mem.Cdna5.Cluster

open RjIsa.Mem RjIsa.Glue.Mem

/-- `kClusterMulticastMaskBits`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:49 @ e74d2436 -/
def maskBits : Nat := 16

/-- `cluster_multicast_rank_mask`: the mask bit of a rank (none past `kClusterMulticastMaskBits`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:52-54 @ e74d2436 -/
def rankMask (rank : Nat) : Nat := if rank < maskBits then 2 ^ rank else 0

/-- The compute unit backing a target's LDS, seen from the issuing wave: its own, none, another. -/
inductive Backing where
  | self | none | other
  deriving DecidableEq, Repr, Inhabited

/-- `ClusterLdsTarget`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/cluster_lds_multicast.h:22-29 @ e74d2436 -/
structure Target where
  cu : Backing
  wgId : Nat
  ldsBase : Nat
  rank : Nat
  deriving DecidableEq, Repr, Inhabited

/-- The issuing wave's place: dispatch, workgroup, cluster rank and size. -/
structure Place where
  dispatchId : Nat
  wgId : Nat
  rank : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- `ClusterLdsMulticastTransaction`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/cluster_lds_multicast.h:31-58 @ e74d2436 -/
structure Txn where
  dispatchId : Nat
  sourceWgId : Nat
  sourceRank : Nat
  sourceLdsBase : Nat
  mcastMask : Nat
  waitCounter : RjIsa.WaitCounterType
  bytesPerLane : Nat
  wfSize : Nat
  laneMask : BitVec 64
  perLaneAddr : Bool
  perLaneGlobal : Vector (BitVec 64) 64
  perLaneLds : Vector (BitVec 32) 64
  payload : Array (BitVec 8)
  targets : List Target
  deriving DecidableEq, Repr

/-- `cluster_lds_source_rank_selected`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/cluster_lds_multicast.cpp:98-101 @ e74d2436 -/
def Txn.sourceRankSelected (t : Txn) : Bool :=
  t.mcastMask == 0 || t.mcastMask &&& rankMask t.sourceRank != 0

/-- `cluster_lds_lane_addr`: lane `lane`'s LDS address remapped into the window at `targetBase`
(`none`: `kInvalidLdsAddress`, a per-lane address that is invalid or below the source base).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/cluster_lds_multicast.cpp:54-73 @ e74d2436 -/
def Txn.laneLdsAddr (t : Txn) (lane targetBase : Nat) : Option Nat :=
  let src := if t.perLaneAddr then (t.perLaneLds.toArray.getD lane 0).toNat
    else t.sourceLdsBase + lane * t.bytesPerLane
  if t.perLaneAddr && (src == invalidLdsAddress.toNat || src < t.sourceLdsBase) then none
  else some (targetBase + (src - t.sourceLdsBase))

/-- Why an engine rejects a transaction (`InvalidPayload`, `InvalidTarget`). -/
inductive Reject where
  | payload | target
  deriving DecidableEq, Repr

/-- The delivery of a transaction into the issuing compute unit's LDS (`lds`, module docstring):
the LDS after it, the bytes written, and the rejection that stopped it (earlier lanes' writes
stay).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/cluster_lds_multicast.cpp:21-50 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/cluster_lds_multicast.cpp:103-118 @ e74d2436 -/
def Txn.deliver (t : Txn) (lds : Array (BitVec 8)) : Array (BitVec 8) × Nat × Option Reject :=
  if !t.sourceRankSelected then (lds, 0, none)
  else
    match t.targets.find? fun g => g.wgId == t.sourceWgId && g.rank == t.sourceRank with
    | some g =>
      if g.cu != .self then (lds, 0, none)
      else
        (List.range t.wfSize).foldl (fun (acc : Array (BitVec 8) × Nat × Option Reject) lane =>
          let (lds, n, stop) := acc
          if stop.isSome || !t.laneMask.getLsbD lane then (lds, n, stop)
          else
            let off := lane * t.bytesPerLane
            if off + t.bytesPerLane > t.payload.size then (lds, n, some .payload)
            else match t.laneLdsAddr lane g.ldsBase with
              | none => (lds, n, stop)
              | some a =>
                if a + t.bytesPerLane > lds.size then
                  (lds, n, if t.perLaneAddr then stop else some .target)
                else (writeAt lds a (slice t.payload off t.bytesPerLane), n + t.bytesPerLane, stop))
          (lds, 0, none)
    | none => (lds, 0, none)

/-- `resolve_lds_write_targets`: the targets of a multicast request and the `lds_targets` call
it made (mask, targets returned).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:536-553 @ e74d2436 -/
def resolveTargets (d : RjIsa.Mem.Cdna5.VectorReq) (p : Place) (ldsTargets : Option (Nat → List Target)) :
    List Target × List (Nat × Nat) :=
  let mask := d.clusterMcastMask.toNat
  let looked := if d.clusterMulticast && mask != 0 then ldsTargets.map (· mask) else none
  let ts := looked.getD []
  let writesSelf := !d.clusterMulticast || mask == 0 || mask &&& rankMask p.rank != 0
  let ts := if ts.isEmpty && writesSelf then
      [{ cu := .self, wgId := p.wgId, ldsBase := d.ldsBase.toNat, rank := p.rank }]
    else ts
  (ts, (looked.map fun l => [(mask, l.length)]).getD [])

/-- `make_cluster_lds_multicast_transaction` of a request with its response bytes `resp`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/cluster_lds_multicast.cpp:75-96 @ e74d2436 -/
def makeTxn (d : RjIsa.Mem.Cdna5.VectorReq) (p : Place) (targets : List Target) (resp : Array (BitVec 8)) : Txn :=
  { dispatchId := p.dispatchId, sourceWgId := p.wgId, sourceRank := p.rank,
    sourceLdsBase := d.ldsBase.toNat, mcastMask := d.clusterMcastMask.toNat,
    waitCounter := d.waitCounterType, bytesPerLane := d.numElems * d.elemSize, wfSize := d.wfSize,
    laneMask := d.laneMask, perLaneAddr := d.ldsPerLaneAddr, perLaneGlobal := d.perLaneAddr,
    perLaneLds := d.perLaneLdsAddr, payload := resp, targets }

/-- How an LDS-destination load completes: written at completion (`direct`, the request's
counter released), or held by a deferring engine (`deferred`, the counter held until delivery). -/
inductive Completion where
  | direct (lds : Array (BitVec 8))
  | deferred (t : Txn)
  deriving Repr

/-- `complete_lds_dst_load` of a cdna5 async load (module docstring) on a deferring engine:
`resp` the response bytes (`wf_size * bytes_per_lane`), `lds` the compute unit's LDS. Returns the
completion and the `lds_targets` calls.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:588-650 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/mem_state.h:683-693 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:148-176 @ e74d2436 -/
def complete (d : RjIsa.Mem.Cdna5.VectorReq) (p : Place) (ldsTargets : Option (Nat → List Target))
    (resp lds : Array (BitVec 8)) : Completion × List (Nat × Nat) :=
  if !d.clusterMulticast || p.size ≤ 1 then
    (.direct (writeLdsResult { d.toVectorReq with execMask := d.laneMask } resp lds), [])
  else
    let (targets, calls) := resolveTargets d p ldsTargets
    (.deferred (makeTxn d p targets resp), calls)

end RjIsa.Mem.Cdna5.Cluster
