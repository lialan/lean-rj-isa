-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Cdna5.Cluster
import RjIsa.Mem.Cdna5.Cluster

/-!
# Cluster LDS multicast on the gfx1250 machine

A cluster async load to LDS (`CLUSTER_LOAD_ASYNC_TO_LDS_B8`/`_B32`/`_B64`/`_B128`, classes
1614-1617) in a cluster of several workgroups completes through the CU's cluster LDS multicast
engine (`complete_lds_dst_load`, `RjIsa.Mem.Cdna5.Cluster`), which reads the command processor's
cluster placements; `Machine.Cdna5.memIssue` alone has no cluster state and reports the load as a
gap. The machine has that state (`Clusters`), and `mcastIssue` issues the load on it:

* the request is routed and initiated as `Machine.Cdna5.memIssue` routes and initiates a global
  request (counters acquired, the routed observation);
* once the access completed, the request resolves its targets (`resolve_lds_write_targets` with
  `ldsTargets`, the command processor's `cluster_lds_targets`: for a nonzero mask the cluster's
  workgroups whose rank the mask selects, each with its CU, the issuing CU (`self`) or another,
  and its LDS base) and becomes a transaction for the CU's engine;
* the engine is `ImmediateClusterLdsMulticastEngine`, the default of every CU (nothing in the
  simulator installs another). At submission it writes the issuing workgroup's own target, in the
  issuing CU's LDS, when the mask is 0 or selects the issuing rank, and nothing else: a peer's
  LDS receives data only from the peer's own loads (`Txn.deliver`). The access completes at
  issue, so its counter (ASYNCcnt) is released with the delivery;
* a transaction the engine rejects (a payload too small, a target past the LDS end) fails the
  instruction with `UnsupportedOperandValue`, its counters released and the earlier lanes'
  writes kept (`complete_entry` on `MemoryAccessCompletion::Failed`);
* any other outcome of the access is handled as for an ordinary global request (an execution
  error fails the instruction, a memory violation, a terminal fault); an `unavailable` access is
  a gap: the kept request would be retried and completed as an ordinary LDS-destination load
  (`Machine.Cdna5.retryStep`).

`cdna5B cl k` is the bundle `Isa.cdna5` whose memory issue on CU `k` under the cluster state `cl`
is `mcastIssue` for such a load and the bundle's own `memIssue` for every other instruction.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:588-650 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/cluster_lds_multicast.cpp:105-120 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:2051-2052 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:148-197 @ e74d2436
-/

namespace RjIsa.Machine.Cdna5.Barrier

open RjIsa.Exec RjIsa.Mem RjIsa.Glue.Mem

variable {c : WaveConfig}

/-- The rank of workgroup `wg` in a placement's cluster (`cluster_rank`: its index among the
cluster's workgroups). -/
def rankOf (p : Placement) (wg : BitVec 32) : Nat := (p.peers.findIdx? (· == wg)).getD 0

/-- `cluster_lds_targets(dispatch, wg, mask)` asked from CU `k`: the LDS targets of a multicast
load of workgroup `wg`, each with its CU (`self` when it is `k`), its LDS base and its rank.
Nothing for an unregistered workgroup; the workgroup itself for mask 0 or, in a cluster of one,
for a mask that selects it; else the registered workgroups of the ranks the mask selects, or the
workgroup itself when there are none and the mask selects it.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2716-2752 @ e74d2436 -/
def ldsTargets (cl : Clusters) (k : Nat) (did wg : BitVec 32) (mask : Nat) :
    List RjIsa.Mem.Cdna5.Cluster.Target :=
  match alookup cl.placements (did, wg) with
  | none => []
  | some src =>
    let target (w : BitVec 32) (p : Placement) : RjIsa.Mem.Cdna5.Cluster.Target :=
      { cu := if p.cu == k then .self else .other, wgId := w.toNat, ldsBase := p.ldsBase,
        rank := rankOf p w }
    let size := src.peers.length
    let selfMask := RjIsa.Mem.Cdna5.Cluster.rankMask (rankOf src wg)
    if mask == 0 || (size ≤ 1 && mask &&& selfMask != 0) then [target wg src]
    else if size ≤ 1 then []
    else
      let ts := (List.range (min size RjIsa.Mem.Cdna5.Cluster.maskBits)).filterMap fun r =>
        if mask &&& 2 ^ r == 0 then none
        else
          let w := src.peers.getD r 0
          (alookup cl.placements (did, w)).map (target w)
      if ts.isEmpty && mask &&& selfMask != 0 then [target wg src] else ts

/-- The class addresses through the cluster (`CLUSTER_LOAD_*`, the multicast loads among them). -/
def clusterClass (cls : Nat) : Bool :=
  (Mem.Cdna5.Gen.Meta.classMeta cls).any fun m => m.variants.any (·.addressing == .cluster)

/-- A multicast load's routing, access and completion through the engine (module docstring):
`t` the wave after the class body, `q` its request, `tg` the command processor's targets.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:4084-4125 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:199-252 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_pipeline.cpp:536-553 @ e74d2436 -/
def mcastRouted (tg : Nat → List RjIsa.Mem.Cdna5.Cluster.Target) (d : Decode.Cdna5.DecodedInst)
    (i : Exec.Cdna5.Inst) (pc size : BitVec 64) (t : WaveState c) (q : Mem.Cdna5.VectorReq)
    (m : MemSys) : Except Gap (Mem.Issue.Done c) :=
  let vt := Mem.Cdna5.Issue.metaOf i
  let info : InstInfo :=
    { mnemonic := d.mnemonic, fam := Mem.Cdna5.Issue.famOf d, vt := vt, pc := pc.toNat,
      processId := m.vmid, wavefrontId := t.ident.slot }
  let q := Mem.Cdna5.Pipe.ldsSourceData c.waveSize.lanes t.exec m.lds q
  let (st, normalized, shared, dds, pre, memviol) :=
    Mem.Cdna5.Pipe.routeVector t vt .global q.toVectorReq pc
  let obs := Mem.Cdna5.Pipe.observeVector t info "global" st normalized shared pre m.lds.size
    memviol
  let tr : Mem.Issue.Trace := { requestTag := "global", issuePc := some pc, routed := #[obs] }
  let f : Mem.Cdna5.Pipe.Inflight := { p := .vector st, dds, memviol }
  let tokens := Mem.Issue.tokensOf vt f.p
  let s := Mem.Issue.acquire t tokens
  let (o, rj, f, m) := Mem.Cdna5.Pipe.initiate s f (Mem.Issue.stamp s m)
  if o == .unavailable then
    .error { reason := "an unavailable cluster multicast access is not modeled (its retry \
      completes as an ordinary LDS-destination load)" }
  else if o == .complete then
    match f.p with
    | .scalar _ => .error { reason := "a cluster multicast load on the scalar pipeline" }
    | .vector st =>
      let place : RjIsa.Mem.Cdna5.Cluster.Place :=
        { dispatchId := s.ident.dispatchId.toNat, wgId := s.ident.wgId.toNat,
          rank := s.ident.clusterRank.toNat, size := s.ident.clusterSize.toNat }
      let (comp, _) := RjIsa.Mem.Cdna5.Cluster.complete { q with toVectorReq := st.req } place
        (some tg) st.response m.lds
      let (lds, rej) := match comp with
        | .direct lds => (lds, none)
        | .deferred x => let (lds, _, rej) := x.deliver m.lds; (lds, rej)
      let m := { m with lds }
      let s := Mem.Issue.release s tokens
      match rej with
      | none =>
        let s := { s with pc := pc + size }
        .ok { post := s, fx := { step := true }, allow := [], mem := Mem.Issue.stamp s m,
              trace := { tr with steps := tr.steps.push (Mem.Issue.stepOf true s) } }
      | some r =>
        let detail := if r == .payload then "cluster LDS multicast payload too small"
          else "cluster LDS multicast target out of range"
        .ok (Mem.Issue.failInstruction { s with execError := some .unsupportedOperandValue } pc
          (Mem.Issue.stamp s m) { tr with detail := some detail })
  else
    let s := Mem.Issue.release s tokens
    match rj with
    | some (.execError e detail) =>
      .ok (Mem.Issue.failInstruction { s with execError := some e } pc (Mem.Issue.stamp s m)
        { tr with detail })
    | some (.memviol _) =>
      .ok (Mem.Cdna5.Issue.memoryViolation { s with pc := pc + size } (Mem.Issue.stamp s m) tr {})
    | _ =>
      .ok (Mem.Issue.terminalFault { s with pc := pc + size } o rj pc (Mem.Issue.stamp s m) tr {})

/-- The first step of a multicast load in a cluster of several workgroups on the window `w`
(module docstring); `none` for any other instruction, and for one whose body fails or raises an
ALU exception, which the bundle's `memIssue` issues.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3368-3406 @ e74d2436 -/
def mcastIssue (tg : Nat → List RjIsa.Mem.Cdna5.Cluster.Target) (c : WaveConfig)
    (table : Nat → Option Exec.Cdna5.Form) (w : Array (BitVec 32)) (s : WaveState c)
    (m : MemSys) : Option (Except Gap (MemStepOf Isa.cdna5.Pend c)) :=
  if s.ident.clusterSize.toNat ≤ 1 then none
  else
    match Decode.Cdna5.decodeWindow Decode.Cdna5.gfx1250Features w with
    | .error _ => none
    | .ok (d, _) =>
      let i := Step.Cdna5.instOfDecoded d
      if !clusterClass i.cls then none
      else
        match Step.Cdna5.wrongFamily c, table i.cls with
        | none, some f =>
          let size : BitVec 64 := BitVec.ofNat 64 (4 * i.words.size)
          let s := s.clearExecError
          let s := { s with trap := { s.trap with pendingAluCauses := 0 } }
          match Step.Cdna5.executeLocked c f i s with
          | .error _ => none
          | .ok (t, r) =>
            let t := Step.raiseAluCauses t r.causes
            if t.execError.isSome || t.trap.pendingAluCauses &&& t.aluExceptionTrapEnables != 0
            then none
            else
              match Mem.Cdna5.formRequest f i s with
              | some (.global q) =>
                if !q.clusterMulticast then none
                else some ((mcastRouted tg d i s.pc size t q m).map fun dn =>
                  .done { dn with allow := r.allow ++ dn.allow })
              | _ => none
        | _, _ => none

/-- `Isa.cdna5` on CU `k` under the cluster state `cl` (module docstring). -/
@[reducible] def cdna5B (cl : Clusters) (k : Nat) : Isa :=
  { Isa.cdna5 with
    memIssue := fun c table w s m =>
      match mcastIssue (ldsTargets cl k s.ident.dispatchId s.ident.wgId) c table w s m with
      | some r => r
      | none => Isa.cdna5.memIssue c table w s m }

end RjIsa.Machine.Cdna5.Barrier
