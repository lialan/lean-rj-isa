-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Cdna5.Isa

/-!
# Cluster barriers of gfx1250: the command processor's state

The cluster barrier (barrier ids -3 and -4, completion bits 3 and 4) is not CU state: the
command processor keeps it per cluster of a clustered dispatch (`CommandProcessor::
cluster_barriers_`) and the CU reaches it through `ComputeUnitCore::ClusterOperations`
(`signal`, `state`, `valid`). `Clusters` is that state:

* `placements`: per workgroup (`wg_key(dispatch, workgroup)`) of a clustered dispatch, its
  cluster's key (the dispatch and the cluster's first workgroup), the workgroup ids of the
  cluster's members in rank order (`peer_wg_ids`), the CU it runs on, the base of its LDS
  allocation there, and whether it completed (`register_cluster_workgroup`,
  `ClusterWorkgroupPlacement`; the multicast loads find their targets in it,
  `RjIsa.Machine.Cdna5.ClusterMem`);
* `barriers`: per cluster, the expected and current member counts (workgroups; a completed
  workgroup leaves), the registered workgroups, and per barrier (-3 at index 0, -4 at index 1)
  the workgroups that signalled in the current round and the round's generation
  (`ClusterBarrierState`).

A cluster barrier counts workgroups, not waves: a workgroup's second signal in a round is
ignored. The round completes when as many workgroups signalled as the cluster has members; then
every member workgroup's waves get the completion bit (`complete_barrier` on the workgroup's CU,
`Completion`). A workgroup that completes leaves the cluster and may complete a round
(`mark_cluster_workgroup_complete`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2427-2664 @ e74d2436
-/

namespace RjIsa.Machine.Cdna5.Barrier

/-- A workgroup on the device: dispatch id and workgroup id (`wg_key`). -/
abbrev WgKey := BitVec 32 × BitVec 32

/-- The value at key `k` of an association list. -/
def alookup {α : Type} (l : List (WgKey × α)) (k : WgKey) : Option α :=
  (l.find? (·.1 == k)).map (·.2)

/-- Set key `k` (replace in place, else append). -/
def aset {α : Type} (l : List (WgKey × α)) (k : WgKey) (v : α) : List (WgKey × α) :=
  if l.any (·.1 == k) then l.map fun p => if p.1 == k then (k, v) else p else l ++ [(k, v)]

/-- Remove key `k`. -/
def aerase {α : Type} (l : List (WgKey × α)) (k : WgKey) : List (WgKey × α) :=
  l.filter (·.1 != k)

/-- A barrier round completed on the waves of one workgroup of CU `cu` (`complete_barrier`):
completion bit `bit`, the round's generation, and for a named round (bit 0) the named barrier.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1303-1334 @ e74d2436 -/
structure Completion where
  cu : Nat
  did : BitVec 32
  wg : BitVec 32
  bit : Nat
  generation : Nat
  named : Nat := 0
  deriving DecidableEq, Repr

/-- A workgroup of a clustered dispatch (`ClusterWorkgroupPlacement`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2455-2484 @ e74d2436 -/
structure Placement where
  clusterKey : WgKey
  /-- The cluster's workgroup ids in rank order (`peer_wg_ids`). -/
  peers : List (BitVec 32)
  cu : Nat
  /-- The base of the workgroup's LDS allocation on its CU (`lds_base`). -/
  ldsBase : Nat := 0
  completed : Bool := false
  deriving DecidableEq, Repr

/-- A cluster's barriers (`ClusterBarrierState`): index 0 is barrier -3, index 1 barrier -4.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2478-2484 @ e74d2436 -/
structure ClusterBarrier where
  expected : Nat := 0
  members : Nat := 0
  registered : List (BitVec 32) := []
  signaled : Array (List (BitVec 32)) := #[[], []]
  generation : Array Nat := #[0, 0]
  deriving DecidableEq, Repr

/-- The command processor's cluster state of the dispatches the machine runs. -/
structure Clusters where
  placements : List (WgKey × Placement) := []
  barriers : List (WgKey × ClusterBarrier) := []
  deriving DecidableEq, Repr, Inhabited

/-- `pack_barrier_state`: valid bit, member count at 10:4, signal count at 22:16, the group's
named-barrier allocation blocks at 26:24.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:327-331 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2543-2546 @ e74d2436 -/
def pack (members signals blocks : Nat) : BitVec 32 :=
  1 ||| (BitVec.ofNat 32 (members % 128) <<< 4) ||| (BitVec.ofNat 32 (signals % 128) <<< 16) |||
    (BitVec.ofNat 32 (blocks % 8) <<< 24)

namespace Clusters

/-- `register_cluster_workgroup`: workgroup `wg` (its cluster starting at workgroup `base`, of
`size` workgroups `peers`) runs on CU `cu` with its LDS allocation at `ldsBase`; the cluster's
barrier expects `size` members.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2455-2484 @ e74d2436 -/
def register (cl : Clusters) (did wg base : BitVec 32) (peers : List (BitVec 32)) (cu : Nat)
    (ldsBase : Nat := 0) : Clusters :=
  let key : WgKey := (did, base)
  let cl := { cl with
    placements := aset cl.placements (did, wg) { clusterKey := key, peers, cu, ldsBase } }
  let b := (alookup cl.barriers key).getD {}
  let b := if b.expected == 0 then { b with expected := peers.length, members := peers.length }
    else b
  let b := { b with registered := if b.registered.contains wg then b.registered
                                  else b.registered ++ [wg] }
  { cl with barriers := aset cl.barriers key b }

/-- `find_valid_cluster_barrier_locked`: a cluster barrier id of a registered workgroup whose
cluster still has members and has every workgroup registered.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2486-2505 @ e74d2436 -/
def find (cl : Clusters) (did wg : BitVec 32) (id : Int) : Option (Placement × ClusterBarrier) :=
  if id != -3 && id != -4 then none
  else
    match alookup cl.placements (did, wg) with
    | none => none
    | some p =>
      match alookup cl.barriers p.clusterKey with
      | none => none
      | some b => if b.members != 0 && b.registered.length == b.expected then some (p, b) else none

/-- `cluster_barrier_valid`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2528-2533 @ e74d2436 -/
def valid (cl : Clusters) (did wg : BitVec 32) (id : Int) : Bool := (find cl did wg id).isSome

/-- The barrier index of a cluster id (-3: 0, -4: 1). -/
def index (id : Int) : Nat := (-id - 3).toNat

/-- `cluster_barrier_state`: the packed state (member workgroups, workgroups signalled in the
round, the caller's allocation blocks), 0 when not valid.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2535-2547 @ e74d2436 -/
def state (cl : Clusters) (did wg : BitVec 32) (id : Int) (blocks : Nat) : BitVec 32 :=
  match find cl did wg id with
  | none => 0
  | some (_, b) => pack b.members (b.signaled.getD (index id) []).length blocks

/-- The completions of a round on the cluster's member workgroups that have a placement
(`peers` in rank order).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2440-2453 @ e74d2436 -/
def roundOn (cl : Clusters) (did : BitVec 32) (peers : List (BitVec 32)) (bit gen : Nat)
    (keep : Placement → Bool := fun _ => true) : List Completion :=
  peers.filterMap fun w =>
    match alookup cl.placements (did, w) with
    | some q => if keep q then some { cu := q.cu, did, wg := w, bit, generation := gen } else none
    | none => none

/-- `cluster_barrier_signal`: workgroup `wg` signals cluster barrier `id` (the caller checked the
privilege of -4). Not valid, or the workgroup already signalled in this round: nothing, false.
Otherwise the workgroup is counted; is-first when it is the round's first; when as many
workgroups signalled as the cluster has members the round completes (the set is cleared, the
generation advances) on every member workgroup. In serial mode (one dispatch thread) the
completion is delivered at once.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2549-2602 @ e74d2436 -/
def signal (cl : Clusters) (did wg : BitVec 32) (id : Int) :
    Clusters × List Completion × Bool :=
  match find cl did wg id with
  | none => (cl, [], false)
  | some (p, b) =>
    let j := index id
    let set := b.signaled.getD j []
    if set.contains wg then (cl, [], false)
    else
      let set := set ++ [wg]
      let first := set.length == 1
      let gen := b.generation.getD j 0
      if set.length ≥ b.members then
        let b := { b with signaled := b.signaled.set! j [], generation := b.generation.set! j (gen + 1) }
        ({ cl with barriers := aset cl.barriers p.clusterKey b },
          roundOn cl did p.peers (3 + j) gen, first)
      else
        ({ cl with barriers := aset cl.barriers p.clusterKey { b with signaled := b.signaled.set! j set } },
          [], first)

/-- `mark_cluster_workgroup_complete`: workgroup `wg` completed. It leaves its cluster (one member
fewer, its signals dropped); a round that now has every member signalled completes on the
members that have not completed (barrier -3 first). When every member completed, the cluster's
placements and barriers are dropped.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2604-2664 @ e74d2436 -/
def wgComplete (cl : Clusters) (did wg : BitVec 32) : Clusters × List Completion :=
  match alookup cl.placements (did, wg) with
  | none => (cl, [])
  | some p =>
    if p.completed then (cl, [])
    else
      let cl := { cl with placements := aset cl.placements (did, wg) { p with completed := true } }
      let key := p.clusterKey
      let (cl, comps) :=
        match alookup cl.barriers key with
        | none => (cl, [])
        | some b =>
          if b.members == 0 then (cl, [])
          else
            let b := { b with members := b.members - 1 }
            let (b, comps) := [0, 1].foldl (fun (acc : ClusterBarrier × List Completion) j =>
              let (b, comps) := acc
              let set := (b.signaled.getD j []).filter (· != wg)
              let b := { b with signaled := b.signaled.set! j set }
              if b.members == 0 || set.length < b.members then (b, comps)
              else
                let gen := b.generation.getD j 0
                let b := { b with signaled := b.signaled.set! j [],
                                  generation := b.generation.set! j (gen + 1) }
                (b, comps ++ roundOn cl did p.peers (3 + j) gen (fun q => !q.completed))) (b, [])
            ({ cl with barriers := aset cl.barriers key b }, comps)
      let allDone := p.peers.all fun w =>
        match alookup cl.placements (did, w) with
        | some q => q.completed
        | none => false
      if allDone then
        ({ placements := p.peers.foldl (fun ps w => aerase ps (did, w)) cl.placements,
           barriers := aerase cl.barriers key }, comps)
      else (cl, comps)

/-- `erase_cluster_workgroups`: drop the placements and barriers of dispatch `did`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2697-2714 @ e74d2436 -/
def eraseDispatch (cl : Clusters) (did : BitVec 32) : Clusters :=
  let keys := (cl.placements.filter (·.1.1 == did)).map (·.2.clusterKey)
  { placements := cl.placements.filter (·.1.1 != did),
    barriers := cl.barriers.filter fun e => !keys.contains e.1 }

end Clusters

end RjIsa.Machine.Cdna5.Barrier
