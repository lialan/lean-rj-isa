-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Cdna5.BarrierCu
import RjIsa.Machine.IsaDispatch

/-!
# A gfx1250 dispatch with workgroup, named and cluster barriers

`Isa.cdna5.runDispatch` (`RjIsa.Machine.IsaDispatch`) with every CU stepping through `stepCuB`
(`RjIsa.Machine.Cdna5.BarrierCu`): the dispatch state carries each CU's barrier groups, the
command processor's cluster state, and the cluster rounds that reached a CU while another CU ran
(`inbox`).

The workgroups are dispatched before any wave runs: per workgroup (`WgPlan`)
`begin_workgroup(dispatch, wg, wfs_per_workgroup, num_named_barriers)` on its CU and, for a
clustered dispatch, `register_cluster_workgroup`. The waves' slots come from the seeds, as in
`Isa.runDispatch`.

A cluster round that completes on CU `k` reaches the waves of another CU `k'` before `k'` next
steps: `runAtB` applies the inbox's rounds for `k'` first. Native serial mode applies them inside
the signal (`complete_cluster_barrier_round` calls `complete_barrier` on every peer CU); `k'` does
not step in between, so the two agree.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2932-2936 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2440-2453 @ e74d2436
-/

namespace RjIsa.Machine.Cdna5.Barrier

open RjIsa.Exec RjIsa.Mem

variable {c : WaveConfig}

/-- A workgroup's launch terms: its CU, `wfs_per_workgroup`, `num_named_barriers`, the base of
its LDS allocation, and for a clustered dispatch its cluster's first workgroup and the cluster's
workgroups in rank order. -/
structure WgPlan where
  cu : Nat
  did : BitVec 32
  wg : BitVec 32
  waves : Nat
  named : Nat := 0
  ldsBase : Nat := 0
  cluster : Option (BitVec 32 × List (BitVec 32)) := none
  deriving DecidableEq, Repr

/-- A gfx1250 dispatch state with its barriers. -/
structure BDState (c : WaveConfig) where
  ds : Isa.cdna5.DState c
  bars : Array CuBarriers
  cl : Clusters := {}
  /-- Cluster rounds for CUs that have not stepped since. -/
  inbox : Array Completion := #[]

namespace BDState

/-- `ds` with empty barrier state on each CU. -/
def ofD (ds : Isa.cdna5.DState c) : BDState c :=
  { ds, bars := Array.replicate ds.cus.size {} }

/-- Dispatch workgroup `p` (`begin_workgroup`, then `register_cluster_workgroup`). -/
def begin (p : WgPlan) (b : BDState c) : BDState c :=
  let bars := b.bars.modify p.cu (·.begin p.did p.wg p.waves p.named)
  let cl := match p.cluster with
    | some (base, peers) => b.cl.register p.did p.wg base peers p.cu p.ldsBase
    | none => b.cl
  { b with bars, cl }

/-- `abort_dispatch` of `did` on every CU but `k`, with the dispatch's barrier groups. -/
def abortElsewhere (k : Nat) (did : BitVec 32) (s : Status) (b : BDState c) : BDState c :=
  let ds := b.ds.abortElsewhere k did s
  let bars := (List.range b.bars.size).foldl (fun bars k' =>
    if k' == k then bars else bars.modify k' (·.abort did)) b.bars
  { b with ds, bars }

/-- Every placed wave has retired. -/
def allHalted (b : BDState c) : Bool := b.ds.allHalted

end BDState

/-- Run CU `k` for at most `fuel` steps or until `stop` holds (`Isa.runAt` with the barrier
work): the inbox's rounds for `k` reach its waves first; the rounds it completes on other CUs
join the inbox. -/
def runAtB (table : Nat → Option Exec.Cdna5.Form) (inp : WgInputs) (k : Nat)
    (stop : Isa.cdna5.CuState c → Bool) (fuel : Nat) (b : BDState c) : BDState c × CuEnd :=
  let (cs, vm, ds) := b.ds.takeCu k
  let (mine, rest) := b.inbox.partition (·.cu == k)
  let cs := { cs with slots := mine.foldl (fun sl r => completeSlots r sl) cs.slots,
                      cu := { cs.cu with mem := { cs.cu.mem with vm } } }
  let st : BCu c := { cs, bars := b.bars.getD k {} }
  let (st, cl, out, e, ev) := runCuB table inp k (fun st => stop st.cs) fuel st b.cl #[] #[]
  let cs := st.cs
  let vm := cs.cu.mem.vm
  let cs := { cs with cu := { cs.cu with mem := { cs.cu.mem with vm := vmHole } } }
  let ds := { ds with vm, cus := ds.cus.set! k cs }
  let ev := ev.toList.map fun (_, i, s) => (i, s)
  let ds := ds.retire k ev
  let b : BDState c := { ds, bars := b.bars.set! k st.bars, cl, inbox := rest ++ out }
  let b := (b.ds.cancelledDispatches k ev).foldl
    (fun b (did, s) => { (b.abortElsewhere k did s) with cl := b.cl.eraseDispatch did }) b
  (b, e)

/-- `Isa.finishSeed` with the barrier work. -/
def finishSeedB (table : Nat → Option Exec.Cdna5.Form) (inp : WgInputs) (seeds : Array (Seed c))
    (fuel : Nat) (w : Nat) (b : BDState c) : BDState c × Option DEnd :=
  match seeds[w]? with
  | none => (b, some (.schedule s!"no seed {w}"))
  | some sd =>
    let halted (cs : Isa.cdna5.CuState c) : Bool := (cs.slot? sd.slot).any (·.wave.isHalted)
    if (b.ds.cus[sd.cu]?.map halted).getD false then (b, none)
    else
      match runAtB table inp sd.cu halted fuel b with
      | (b, .gap i g) => (b, some (.gap sd.cu i g))
      | (b, .fuel) => (b, some .fuel)
      | (b, .idle) => (b, some (.idle sd.cu))
      | (b, _) => (b, none)

/-- `Isa.runSched` with the barrier work. -/
def runSchedB (table : Nat → Option Exec.Cdna5.Form) (inp : WgInputs) (seeds : Array (Seed c))
    (fuel : Nat) : List SchedStep → BDState c → BDState c × Option DEnd
  | [], b => (b, none)
  | .place w :: rest, b =>
    match b.ds.place seeds w with
    | .error why => (b, some (.schedule why))
    | .ok ds => runSchedB table inp seeds fuel rest { b with ds }
  | .finish w :: rest, b =>
    match finishSeedB table inp seeds fuel w b with
    | (b, none) => runSchedB table inp seeds fuel rest b
    | r => r

/-- A CU may still run: it has a live wave. -/
def liveAt (b : BDState c) (k : Nat) : Bool := !((b.ds.cus[k]?.map (·.allHalted)).getD true)

/-- `Isa.roundRobin` with the barrier work. A CU whose waves all wait is idle for the round
only: another CU's round may wake them. -/
def roundRobinB (table : Nat → Option Exec.Cdna5.Form) (inp : WgInputs) :
    Nat → BDState c → BDState c × DEnd
  | 0, b => (b, if b.allHalted then .completed else .fuel)
  | rounds + 1, b =>
    if b.allHalted then (b, .completed)
    else
      let r := (List.range b.ds.cus.size).foldl (fun (acc : BDState c × Option DEnd × Bool) k =>
        match acc with
        | (b, some e, p) => (b, some e, p)
        | (b, none, p) =>
          if !liveAt b k then (b, none, p)
          else
            let pending := b.inbox.any (·.cu == k)
            match runAtB table inp k (fun _ => false) functionalQuantum b with
            | (b, .gap i g) => (b, some (.gap k i g), p)
            | (b, .idle) => (b, none, p || pending)
            | (b, _) => (b, none, true)) (b, none, false)
      match r with
      | (b, some e, _) => (b, e)
      | (b, none, progress) =>
        if b.allHalted then (b, .completed)
        else if !progress && !(b.inbox.any fun r => liveAt b r.cu) then
          (b, .idle (((List.range b.ds.cus.size).find? (liveAt b)).getD 0))
        else roundRobinB table inp rounds b

/-- Run a gfx1250 dispatch with its barriers: dispatch the workgroups `plans`, follow `sched`,
then the default order. -/
def runDispatchB (table : Nat → Option Exec.Cdna5.Form) (inp : WgInputs) (plans : List WgPlan)
    (seeds : Array (Seed c)) (sched : List SchedStep) (fuel rounds : Nat)
    (ds : Isa.cdna5.DState c) : BDState c × DEnd :=
  let b := plans.foldl (fun b p => b.begin p) (BDState.ofD ds)
  match runSchedB table inp seeds fuel sched b with
  | (b, some e) => (b, e)
  | (b, none) => roundRobinB table inp rounds b

end RjIsa.Machine.Cdna5.Barrier
