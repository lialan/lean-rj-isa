-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Table
import RjIsa.Machine.Dispatch
import RjIsaTest.O1.State
import RjIsaTest.O3.Machine

/-!
# The O3 machine: a recorded launch on `RjIsa.Machine`

`machine` (`docs/o3.md`, "Plugging in the machine") runs a fixture's launch block on the
dispatch machine (`RjIsa.Machine.Dispatch`):

1. the launch block as p4-launch's inputs (`docs/launch.md`): the device (`DeviceConfig`, the
   mi350x defaults with the recorded CU arithmetic flags), the memory image (every declared
   region at its address, code regions executable: the recorded `code+…` regions are the loaded
   code object; for `load: segments` they are checked against p4-launch's `loadToMemory` of the
   device ELF at `load_base`, and the descriptor bytes against `code.kernel_descriptor`), and per
   dispatch its AQL packet, admitted with `RjIsa.Launch.admit`;
2. one seed per schedule entry (`initWaveAt`): the recorded placement (XCD, SE, CU, slot,
   generation, LDS base), the dispatch's raw id as the command processor of that XCD assigned
   it, the global workgroup id (the key's) and the relative one (less the dispatch's workgroup id
   offset);
3. the run: every CU the schedule uses, over one coherent global memory (the legacy address space
   of the launch image, `Launch.memSys`), following the recorded sequence numbers
   (`Sched.ofSequence`: place each wave at its dispatch number, run its CU until it retires at its
   end number), then the default order for anything left;
4. the result: the outcome (`completed` when every wave retired, the counts, trap entries and
   waves with an execution error; the completion signal decremented once per completed dispatch
   whose packet names it), each retired wave's final slot state (`WaveRec.ofWaveState`), and the
   input and output regions read back from the global memory.

Launches outside the model are `not runnable` with the reason (`notRunnableWhy`): a KFD queue
(`kfd-*`: the SimulatedKfd queue ABI's user SGPRs and scratch placement from
`COMPUTE_TMPRING_SIZE` are not modelled by `RjIsa.Launch`), and cache-primed launches whose
packet has no acquire fence (their result depends on stale per-XCD L2 lines; the model's global
memory is coherent). A model gap during the run is also `not runnable`.
-/

namespace RjIsaTest.O3

open Lean RjIsa RjIsa.Machine RjIsa.Launch

/-- Little-endian `n` bytes at `o`. -/
def leNat (b : ByteArray) (o n : Nat) : Nat :=
  (List.range n).foldr (fun i acc => acc * 256 + (b.get! (o + i)).toNat) 0

/-- A kernel-dispatch AQL packet (`hsa_kernel_dispatch_packet_t`): the header, the fields
admission reads, the completion signal. -/
structure Packet where
  header : Nat
  aql : AqlPacket
  completionSignal : Nat

/-- Decode a 64-byte kernel-dispatch packet. -/
def Packet.decode (b : ByteArray) : Except String Packet := do
  unless b.size == 64 do throw s!"packet of {b.size} bytes"
  let header := leNat b 0 2
  unless header % 256 == 2 do throw s!"packet type {header % 256}, not a kernel dispatch"
  return { header, completionSignal := leNat b 56 8,
           aql := { setup := leNat b 2 2,
                    workgroupSize := { x := leNat b 4 2, y := leNat b 6 2, z := leNat b 8 2 },
                    gridSize := { x := leNat b 12 4, y := leNat b 16 4, z := leNat b 20 4 },
                    privateSegmentSize := leNat b 24 4, groupSegmentSize := leNat b 28 4,
                    kernelObject := leNat b 32 8, kernargAddress := leNat b 40 8 } }

/-- The header's acquire fence scope (bits 9-10); the command processor invalidates the caches
for agent scope or wider.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:4930-4952 @ e74d2436 -/
def Packet.acquireScope (p : Packet) : Nat := p.header / 512 % 4

/-- Why the model cannot run a launch, before running it (module docstring). -/
def notRunnableWhy (l : Launch) (pkts : Array Packet) : Option String :=
  if l.dispatches.any (·.queue.startsWith "kfd") then
    some "KFD queue (SimulatedKfd queue ABI: user SGPRs and scratch placement from COMPUTE_TMPRING_SIZE are not modelled by RjIsa.Launch)"
  else if l.prime != "" && pkts.any (·.acquireScope == 0) then
    some "needs per-XCD L2 contents (requires l2-stale-lines): the caches were primed and the packet has no acquire fence; the model's global memory is coherent"
  else none

/-- The device of a launch: the mi350x defaults with the recorded CU arithmetic flags. -/
def deviceOf (l : Launch) : Except String DeviceConfig := do
  let some (f, _) := l.config.cuArithmeticFlags[0]? | throw "no CU arithmetic flags"
  unless l.config.cuArithmeticFlags.size == 1 do throw "CUs with different arithmetic flags"
  let flags ← bvOfHex 64 f
  return { semantics := ← RjIsaTest.O1.semanticsOf ((flags.toNat >>> 16) % 8),
           hostFlags := flags.setWidth 16 }

/-- The memory image: every declared region at its address, code regions executable. -/
def imageOf (l : Launch) : LaunchImage :=
  { segments := l.memory.map fun r =>
      { name := r.name, base := r.addr, bytes := r.bytes, size := r.bytes.size,
        perm := { executable := r.role == "code" }, code := r.role == "code" } }

/-- The launch block against p4-launch's loader: the descriptor bytes at `kernel_object`, and
for `load: segments` every code region equal to the device ELF loaded at `load_base`. -/
def reconcile (l : Launch) (img : LaunchImage) : Except String Unit := do
  unless bytesEq (img.read l.code.kernelObject 64) l.code.kernelDescriptor do
    throw "the bytes at kernel_object differ from code.kernel_descriptor"
  if l.code.load == "segments" then
    let cos ← (parseExecutable l.code.deviceElf).mapError fun e => s!"device ELF: {e.describe}"
    let some co := (codeObjectsFor cos .gfx950)[0]? | throw "device ELF: no gfx950 code object"
    let some segs := loadToMemory co l.code.loadBase | throw "device ELF: load_to_memory failed"
    let loaded : LaunchImage := { segments := segs }
    for r in l.memory do
      if r.role == "code" && !bytesEq (loaded.read r.addr r.bytes.size) r.bytes then
        throw s!"region {r.name} differs from the device ELF loaded at load_base"

/-- What a run needs: the device, the wave configuration, the seeds (schedule order), the CU
`(xcd, se, cu)` of each CU index, the decoded packets (dispatch order) and the initial image. -/
structure Prep where
  dev : DeviceConfig
  cfg : WaveConfig
  seeds : Array (Seed cfg)
  cus : Array (Nat × Nat × Nat)
  packets : Array Packet
  image : LaunchImage

/-- Build the seeds of a launch from its schedule (module docstring). -/
def prepare (l : Launch) (sched : Array ScheduleEntry) (pkts : Array Packet) :
    Except String Prep := do
  let dev ← deviceOf l
  let img := imageOf l
  reconcile l img
  let kd := KernelDescriptor.decode l.code.kernelDescriptor
  let some p0 := pkts[0]? | throw "no dispatch"
  let e0 ← (admit dev p0.aql kd).mapError fun e => s!"admission: {repr e}"
  let cfg := e0.waveConfig dev
  if let .error m := cfg.validate then throw s!"wave configuration: {m}"
  let mut cus : Array (Nat × Nat × Nat) := #[]
  let mut seeds : Array (Seed cfg) := #[]
  for en in sched do
    let pl := en.placement
    let some k := l.dispatches.findIdx? (·.ordinal == en.key.dispatch)
      | throw s!"wave {en.key}: no dispatch {en.key.dispatch}"
    let some (d : Dispatch) := l.dispatches[k]? | throw s!"wave {en.key}: no dispatch"
    let some pkt := pkts[k]? | throw s!"wave {en.key}: no packet"
    let dev' := { dev with xccId := pl.xcd, dispatchId := pl.rawDispatchId }
    let e ← (admit dev' pkt.aql kd).mapError fun e => s!"admission: {repr e}"
    unless en.key.wg ≥ d.wgIdOffset && pl.generation ≥ 1 do
      throw s!"wave {en.key}: workgroup below the dispatch's offset or generation 0"
    let wpl : WgPlacement := { se := pl.se, cu := pl.cu, ldsBase := pl.ldsBase, firstSlot := pl.slot }
    let s ← (initWaveAt dev' e img wpl pl.slot (pl.generation - 1) en.key.wg
      (en.key.wg - d.wgIdOffset) en.key.wave).mapError fun err => s!"wave {en.key}: {repr err}"
    unless s.ident.sgprBase == pl.sgprBase && s.ident.vgprBase == pl.vgprBase do
      throw s!"wave {en.key}: register bases {s.ident.sgprBase}/{s.ident.vgprBase}, recorded {pl.sgprBase}/{pl.vgprBase}"
    let key := (pl.xcd, pl.se, pl.cu)
    let ci ← match cus.idxOf? key with
      | some i => pure i
      | none => do cus := cus.push key; pure (cus.size - 1)
    if h : e.waveConfig dev' = cfg then
      seeds := seeds.push { cu := ci, slot := pl.slot, wave := h ▸ s }
    else throw s!"wave {en.key}: wave configuration differs from the first dispatch's"
  return { dev, cfg, seeds, cus, packets := pkts, image := img }

/-- Step bound per `finish` and round bound of the default order. -/
def stepFuel : Nat := 50000000
def roundFuel : Nat := 100000

/-- The result of a run (module docstring). The completion signal is decremented once, by the
XCD that read the packet, after the whole grid retired.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/completion_tracker.cpp:214-264 @ e74d2436 -/
def resultOf (l : Launch) (sched : Array ScheduleEntry) (p : Prep) (ds : DState p.cfg)
    (e : DEnd) : Result := Id.run do
  let completed := match e with | .completed => true | _ => false
  let mut waves : Array WaveRec := #[]
  let mut halted := 0
  let mut cancelled := 0
  let mut traps := 0
  let mut errors := 0
  for r in ds.retired do
    let some en := sched[r.seed]? | continue
    let ending := match r.status with | .cancelled _ => "cancelled" | _ => "halted"
    if ending == "halted" then halted := halted + 1 else cancelled := cancelled + 1
    traps := traps + r.final.obs.trapEntries
    if r.final.wave.execError.isSome then errors := errors + 1
    waves := waves.push (WaveRec.ofWaveState en r.final.wave ending r.final.obs.trapEntries
      r.final.obs.executed.size)
  let placed := ds.owner.size
  -- The completion signal: decremented once per completed dispatch whose packet names it.
  let signalAfter : Int := match l.signal with
    | none => -1
    | some s =>
      let done := if completed then (p.packets.filter (·.completionSignal == s.addr)).size else 0
      s.initial - done
  let xcds := (sched.map (·.placement.xcd)).foldl max 0 + 1
  let wgsPerXcd := (Array.range xcds).map fun x =>
    ((sched.filter (·.placement.xcd == x)).map fun en => (en.key.dispatch, en.key.wg)).toList.eraseDups.length
  let outcome : Outcome :=
    { engine := if completed then "completed" else e.describe, exitCode := 0, exitMessage := "",
      anyCuActiveAfter := !completed, signalAfter, wavesDispatched := placed,
      wavesHalted := halted, wavesCancelled := cancelled,
      wavesResident := placed - (halted + cancelled), traps, execErrors := errors, wgsPerXcd }
  let observed := (l.memory.filter fun r => r.role != "code" && r.role != "kernarg").map (·.name)
  let memory := finalRegions l observed fun a => (ds.vm.mem.get a).toNat.toUInt8
  return { outcome, waves, memory }

/-- Run a fixture (module docstring). -/
def runO3 (i : Input) : Run :=
  match i.launch.dispatches.mapM (Packet.decode ·.packet) with
  | .error why => .notRunnable s!"launch: {why}"
  | .ok pkts =>
    match notRunnableWhy i.launch pkts with
    | some why => .notRunnable why
    | none =>
      match prepare i.launch i.schedule pkts with
      | .error why => .notRunnable s!"launch: {why}"
      | .ok p =>
        let lds : Array (BitVec 8) := Array.replicate (p.dev.ldsSizeKb * 1024) 0
        let ds : DState p.cfg := DState.init p.cus.size p.dev.wfSlots (fun _ => lds) (p.image.vm true)
        let sched := Sched.ofSequence (i.schedule.map fun en => (en.dispatchSeq, en.endSeq))
        let (ds, e) := runDispatch Exec.Table.forms {} p.seeds sched stepFuel roundFuel ds
        match e with
        | .gap k slot g => .notRunnable s!"model gap at CU {p.cus[k]?.getD (0, 0, 0)} slot {slot}: {g.reason}"
        | _ => .ran (resultOf i.launch i.schedule p ds e)

/-- The dispatch machine. -/
def real : Machine where
  name := "rjisa-dispatch"
  run := runO3

/-- The machine under test. -/
def machine : Machine := real

end RjIsaTest.O3
