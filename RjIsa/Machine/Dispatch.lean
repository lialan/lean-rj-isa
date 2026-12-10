-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Workgroup
import RjIsa.Launch

/-!
# A dispatch run to completion

The waves of one or more AQL dispatches of the same kernel, placed on CUs (`CuState`, one per CU
that receives a workgroup) over one global memory (`Vm`), run until every wave has retired
(`docs/machine.md`, "Dispatch"):

* `DState`: the CUs, the global address space, which seed occupies each `(CU, slot)` and the
  retired waves, in retirement order, each with its slot state at retirement (the wave
  immediately before its registers are freed: `onAmdgpuWavefrontHalted`, `onAmdgpuWavefrontCancelled`).
  A CU's `Cu.mem` holds its LDS; its address space is the global one while the CU runs
  (`runAt` moves it in and out, so the global memory is never copied).
* `Seed`: a wave to dispatch, its CU and slot and the state `init_wavefront_regs` leaves.
  `initWaveAt` builds it for a recorded placement and a global workgroup id (the command
  processor's workgroup id offset, `set_workgroup_id_offset`).
* A schedule: `place w` dispatches seed `w` into its slot (a slot whose previous occupant has
  retired); `finish w` runs seed `w`'s CU until that wave has retired. rocjitsu interleaves CUs
  by host threads and functional quanta (`kFunctionalQuantum` steps per CU turn); within a CU the
  order is the slot order of `step_impl` (`stepCu`). The order of CUs is the parameter: an O3
  recording's dispatch and end sequence numbers give one (`Sched.ofSequence`), and `roundRobin`
  is the default (every CU in index order, one quantum each, until all are done). Workgroups of
  different CUs share only the global memory, so for kernels whose work items write disjoint
  words and read no other CU's results the final state is the same in every order.
* A cancel (`abort_dispatch`) on one CU aborts the dispatch on every CU of the state (the command
  processor faults the queue and aborts its dispatches on all CUs, `notify_dispatch_failure`).
  rocjitsu does this when the CU's notifications are flushed, after the faulting step; the model
  does it at once. No O3 fixture faults, so this is not checked against native.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:147,367-410 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:3214-3240 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:3935-3965 @ e74d2436
-/

namespace RjIsa.Machine

open RjIsa.Exec RjIsa.Exec.Cdna4 RjIsa.Mem RjIsa.Launch

variable {c : WaveConfig}

/-- A wave to dispatch: its CU (an index of `DState.cus`), its slot and its initial state. -/
structure Seed (c : WaveConfig) where
  cu : Nat
  slot : Nat
  wave : WaveState c

/-- A retired wave: its seed, its slot state at retirement and how it ended (`halted` or
`cancelled`). `P` is the ISA's retained request; `Retired` is the cdna4 one. -/
structure RetiredOf (P : Type) (c : WaveConfig) where
  seed : Nat
  final : SlotOf P c
  status : Status

/-- The cdna4 retired wave. -/
abbrev Retired (c : WaveConfig) := RetiredOf Pending c

/-- A dispatch in flight (module docstring). `P` is the ISA's retained request; `DState` is the
cdna4 one. -/
structure DStateOf (P : Type) (c : WaveConfig) where
  cus : Array (CuStateOf P c)
  vm : Vm
  owner : Std.HashMap (Nat × Nat) Nat := {}
  /-- Waves dispatched so far. -/
  placed : Nat := 0
  retired : Array (RetiredOf P c) := #[]

/-- The cdna4 dispatch state. -/
abbrev DState (c : WaveConfig) := DStateOf Pending c

/-- `kFunctionalQuantum`: `step()` calls per CU turn.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:147 @ e74d2436 -/
def functionalQuantum : Nat := 1024

/-- One schedule step: dispatch seed `w` into its slot, or run its CU until it has retired. -/
inductive SchedStep where
  | place (w : Nat)
  | finish (w : Nat)
  deriving Repr, DecidableEq

/-- How a dispatch run ended: every placed wave retired (`completed`), a model gap (CU, slot), a
CU with live waves of which none can run (`idle`), the fuel ran out, or a schedule step that
cannot be taken. -/
inductive DEnd where
  | completed
  | gap (cu slot : Nat) (g : Gap)
  | idle (cu : Nat)
  | fuel
  | schedule (why : String)
  deriving Repr

def DEnd.describe : DEnd → String
  | .completed => "completed"
  | .gap k i g => s!"gap at CU {k} slot {i}: {g.reason}"
  | .idle k => s!"idle: CU {k} has live waves and none can run"
  | .fuel => "fuel"
  | .schedule why => s!"schedule: {why}"

/-- A placeholder address space for a CU that is not running (the global one is in `DState.vm`). -/
def vmHole : Vm := default

namespace DState

/-- `n` CUs with `slots` empty wave slots each; CU `k`'s LDS is `lds k`. -/
def init (n slots : Nat) (lds : Nat → Array (BitVec 8)) (vm : Vm) : DState c :=
  { cus := (Array.range n).map fun k =>
      { slots := Array.replicate slots none, cu := { mem := { vm := vmHole, lds := lds k } } },
    vm }

/-- Dispatch seed `w` into its slot: the slot must be empty or hold a retired wave. -/
def place (seeds : Array (Seed c)) (w : Nat) (ds : DState c) : Except String (DState c) := do
  let some sd := seeds[w]? | throw s!"no seed {w}"
  let some cs := ds.cus[sd.cu]? | throw s!"seed {w}: no CU {sd.cu}"
  unless sd.slot < cs.slots.size do throw s!"seed {w}: no slot {sd.slot}"
  if let some sl := cs.slot? sd.slot then
    unless sl.wave.isHalted do throw s!"seed {w}: slot {sd.slot} of CU {sd.cu} is busy"
  return { ds with cus := ds.cus.modify sd.cu (·.setSlot sd.slot { wave := sd.wave }),
                   owner := ds.owner.insert (sd.cu, sd.slot) w, placed := ds.placed + 1 }

/-- Record the waves of CU `k` that ended (`ev`: slot and status) as retired. -/
def retire (k : Nat) (ev : List (Nat × Status)) (ds : DState c) : DState c :=
  ev.foldl (fun ds (i, s) =>
    match (ds.cus[k]?.bind (·.slot? i)), ds.owner[(k, i)]? with
    | some sl, some w => { ds with retired := ds.retired.push { seed := w, final := sl, status := s } }
    | _, _ => ds) ds

/-- `abort_dispatch` of dispatch `did` on every CU but `k` (module docstring). -/
def abortElsewhere (k : Nat) (did : BitVec 32) (s : Status) (ds : DState c) : DState c :=
  (List.range ds.cus.size).foldl (fun ds k' =>
    if k' == k then ds
    else
      let (cs, ev) := abortDispatch did s (ds.cus[k']?.getD default) #[]
      retire k' ev.toList { ds with cus := ds.cus.set! k' cs }) ds

/-- The dispatch ids cancelled on CU `k` by events `ev`. -/
def cancelledDispatches (k : Nat) (ev : List (Nat × Status)) (ds : DState c) :
    List (BitVec 32 × Status) :=
  ev.filterMap fun (i, s) => match s with
    | .cancelled _ => ((ds.cus[k]?.bind (·.slot? i)).map fun sl => (sl.wave.ident.dispatchId, s))
    | _ => none

/-- Run CU `k` for at most `fuel` steps or until `stop` holds, with the global address space;
then record its retired waves and abort its cancelled dispatches elsewhere. -/
def runAt (table : Nat → Option Form) (inp : WgInputs) (k : Nat) (stop : CuState c → Bool)
    (fuel : Nat) (ds : DState c) : DState c × CuEnd :=
  let cs := ds.cus[k]?.getD default
  let vm := ds.vm
  let ds := { ds with vm := vmHole, cus := ds.cus.set! k default }
  let cs := { cs with cu := { cs.cu with mem := { cs.cu.mem with vm } } }
  let (cs, e, ev) := runCu table inp stop fuel cs #[]
  let vm := cs.cu.mem.vm
  let cs := { cs with cu := { cs.cu with mem := { cs.cu.mem with vm := vmHole } } }
  let ds := { ds with vm, cus := ds.cus.set! k cs }
  let ev := ev.toList.map fun (_, i, s) => (i, s)
  let ds := retire k ev ds
  let ds := (cancelledDispatches k ev ds).foldl (fun ds (did, s) => abortElsewhere k did s ds) ds
  (ds, e)

/-- CU `k` and the global address space out of `ds` for a run (placeholders in their place). A
call the compiler does not inline, so that the reference's update of `ds` is not compiled after
the run: the run would see the CU state and the address space shared (the address space's first
access of the run copied its whole log). -/
@[noinline] def takeCu (ds : DState c) (k : Nat) : CuState c × Vm × DState c :=
  (ds.cus[k]?.getD default, ds.vm, { ds with vm := vmHole, cus := ds.cus.set! k default })

/-- `runAt` with CU `k` and the address space taken out through `takeCu`. -/
def runAtF (table : Nat → Option Form) (inp : WgInputs) (k : Nat) (stop : CuState c → Bool)
    (fuel : Nat) (ds : DState c) : DState c × CuEnd :=
  let (cs, vm, ds) := ds.takeCu k
  let cs := { cs with cu := { cs.cu with mem := { cs.cu.mem with vm } } }
  let (cs, e, ev) := runCu table inp stop fuel cs #[]
  let vm := cs.cu.mem.vm
  let cs := { cs with cu := { cs.cu with mem := { cs.cu.mem with vm := vmHole } } }
  let ds := { ds with vm, cus := ds.cus.set! k cs }
  let ev := ev.toList.map fun (_, i, s) => (i, s)
  let ds := retire k ev ds
  let ds := (cancelledDispatches k ev ds).foldl (fun ds (did, s) => abortElsewhere k did s ds) ds
  (ds, e)

@[csimp] theorem runAt_csimp : @runAt = @runAtF := by
  funext c table inp k stop fuel ds
  rfl

/-- Every placed wave has retired. -/
def allHalted (ds : DState c) : Bool := ds.cus.all (·.allHalted)

end DState

/-- Run `finish w`: seed `w`'s CU until the wave in its slot has halted. -/
def finishSeed (table : Nat → Option Form) (inp : WgInputs) (seeds : Array (Seed c)) (fuel : Nat)
    (w : Nat) (ds : DState c) : DState c × Option DEnd :=
  match seeds[w]? with
  | none => (ds, some (.schedule s!"no seed {w}"))
  | some sd =>
    let halted (cs : CuState c) : Bool := (cs.slot? sd.slot).any (·.wave.isHalted)
    if (ds.cus[sd.cu]?.map halted).getD false then (ds, none)
    else
      match ds.runAt table inp sd.cu halted fuel with
      | (ds, .gap i g) => (ds, some (.gap sd.cu i g))
      | (ds, .fuel) => (ds, some .fuel)
      | (ds, .idle) => (ds, some (.idle sd.cu))
      | (ds, _) => (ds, none)

/-- Follow a schedule (module docstring); `fuel` bounds every `finish`. -/
def runSched (table : Nat → Option Form) (inp : WgInputs) (seeds : Array (Seed c)) (fuel : Nat) :
    List SchedStep → DState c → DState c × Option DEnd
  | [], ds => (ds, none)
  | .place w :: rest, ds =>
    match ds.place seeds w with
    | .error why => (ds, some (.schedule why))
    | .ok ds => runSched table inp seeds fuel rest ds
  | .finish w :: rest, ds =>
    match finishSeed table inp seeds fuel w ds with
    | (ds, none) => runSched table inp seeds fuel rest ds
    | r => r

/-- The default order: every CU with a live wave in index order runs one quantum (`stepCu` up to
`functionalQuantum` times), round after round, until every wave has retired; at most `rounds`
rounds. -/
def roundRobin (table : Nat → Option Form) (inp : WgInputs) :
    Nat → DState c → DState c × DEnd
  | 0, ds => (ds, if ds.allHalted then .completed else .fuel)
  | rounds + 1, ds =>
    if ds.allHalted then (ds, .completed)
    else
      let r := (List.range ds.cus.size).foldl (fun (acc : DState c × Option DEnd × Bool) k =>
        match acc with
        | (ds, some e, p) => (ds, some e, p)
        | (ds, none, p) =>
          if (ds.cus[k]?.map (·.allHalted)).getD true then (ds, none, p)
          else
            match ds.runAt table inp k (fun _ => false) functionalQuantum with
            | (ds, .gap i g) => (ds, some (.gap k i g), p)
            | (ds, .idle) => (ds, none, p)
            | (ds, _) => (ds, none, true)) (ds, none, false)
      match r with
      | (ds, some e, _) => (ds, e)
      | (ds, none, progress) =>
        if ds.allHalted then (ds, .completed)
        else if !progress then
          (ds, .idle (((List.range ds.cus.size).find? fun k =>
            !((ds.cus[k]?.map (·.allHalted)).getD true)).getD 0))
        else roundRobin table inp rounds ds

/-- Run a dispatch: follow `sched`, then the default order for whatever is left. -/
def runDispatch (table : Nat → Option Form) (inp : WgInputs) (seeds : Array (Seed c))
    (sched : List SchedStep) (fuel rounds : Nat) (ds : DState c) : DState c × DEnd :=
  match runSched table inp seeds fuel sched ds with
  | (ds, some e) => (ds, e)
  | (ds, none) => roundRobin table inp rounds ds

/-! ## Schedules and seeds -/

/-- The schedule of recorded sequence numbers: `(dispatch seq, end seq)` per seed. Every seed is
placed at its dispatch number and finished at its end number, in number order (a dispatch before
an end at the same number). -/
def Sched.ofSequence (seqs : Array (Nat × Nat)) : List SchedStep :=
  let ev : Array (Nat × Nat × SchedStep) := (seqs.zipIdx.toList.flatMap fun ((d, e), w) =>
    [(d, 0, SchedStep.place w), (e, 1, SchedStep.finish w)]).toArray
  (ev.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)).toList.map (·.2.2)

/-- Place every seed, in seed order. -/
def Sched.placeAll (n : Nat) : List SchedStep := (List.range n).map .place

/-- The initial state of wave `w` of the workgroup with global id `gwg` (relative id `rwg`: the
global id less the command processor's workgroup id offset) in slot `slot` (generation `gen + 1`)
of CU `pl.cu` of shader engine `pl.se`: `initWave` of `RjIsa.Launch` with the slot and the ids as
`dispatch_to_placement` uses them: the identity's workgroup id, the system SGPRs and the scratch
slot from the global id, the workgroup coordinates and the initial EXEC from the relative one.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2887-2931 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:764-797 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/dispatch_entry.h:703-746 @ e74d2436 -/
def initWaveAt (dev : DeviceConfig) (e : DispatchEntry) (img : LaunchImage) (pl : WgPlacement)
    (slot gen gwg rwg w : Nat) : Except InitError (WaveState (e.waveConfig dev)) := do
  let c := e.waveConfig dev
  let ident := { waveIdent dev e { pl with firstSlot := slot } rwg 0 with
    generation := BitVec.ofNat 64 gen, wgId := BitVec.ofNat 32 gwg,
    waveInGroup := BitVec.ofNat 32 w }
  let scratch : ScratchState :=
    { scoreboardId := BitVec.ofNat 32 (pl.cu * dev.scratchSlotsPerCu + slot),
      shaderEngineId := BitVec.ofNat 32 pl.se }
  let s := WaveState.dispatchRaw c ident e.entryPc scratch
  let s := { s with
    status := workgroupStatus s.status e.wfsPerWg,
    mode := e.initialMode,
    exec := e.initialExec rwg w,
    lds := { base := BitVec.ofNat 32 pl.ldsBase,
             size := BitVec.ofNat 32 (ldsAllocationBytes .cdna4 e.groupSegmentFixedSize) },
    cu := cuView dev e pl }
  let (s, fsi) ← initUserSgprs e img s
  let s := initSystemSgprs e gwg w s
  let s := initWorkitemIds e w s
  initScratch e gwg w fsi s

/-- The seeds of a launch (`RjIsa.Launch.launch`): every wave in dispatch order, on CU
`se * cusPerShaderEngine + cu` of the launch's XCD. -/
def launchSeeds (l : RjIsa.Launch.Launch) : Array (Seed l.config) :=
  l.waves.map fun (ws, s) =>
    { cu := ws.se * l.device.cusPerShaderEngine + ws.cu, slot := s.ident.slot, wave := s }

/-- The dispatch state of a launch before its first instruction: one CU per CU of the XCD, each
with the device's wave slots and LDS, over the launch's memory system (`Launch.memSys`: the
legacy address space over the image). -/
def launchState (l : RjIsa.Launch.Launch) : DState l.config :=
  DState.init (l.device.shaderEngines * l.device.cusPerShaderEngine) l.device.wfSlots
    (fun _ => (l.memSys).lds) (l.memSys).vm

/-- Run a launch to the end of its dispatch in the default order (`roundRobin`), every wave
placed first (the launch places every workgroup before the first instruction). -/
def runLaunch (table : Nat → Option Form) (l : RjIsa.Launch.Launch) (rounds : Nat) :
    DState l.config × DEnd :=
  let seeds := launchSeeds l
  runDispatch table {} seeds (Sched.placeAll seeds.size) 0 rounds (launchState l)

end RjIsa.Machine
