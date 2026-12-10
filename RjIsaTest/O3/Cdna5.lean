-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Table
import RjIsa.Machine.IsaDispatch
import RjIsa.Machine.Cdna5.Isa
import RjIsa.Machine.Cdna5.ClusterDispatch
import RjIsa.Glue.Cdna5.ScalarBarrier
import RjIsaTest.O3.Compare
import RjIsaTest.O3.Run

/-!
# The gfx1250 O3 machine: a recorded gfx1250 launch on `Isa.cdna5`

The gfx1250 counterpart of `RjIsaTest.O3.Run` (`docs/o3.md`, "gfx1250", "The Lean machine"):

1. the recording (`lean-rj-isa/o3-recording/v1+cdna5`, `Recording5`): the gfx1250 recording is the
   gfx950 one plus the configuration's `max_ticks`, each wave's cluster placement
   (`placement.cluster_rank`, `cluster_size`) and its `ext` registers (`WaveExt`); the reader
   takes those apart and reads the rest with `Recording.parse`, the writer puts them back
   (`(render (parse j)).compress = j.compress`);
2. the launch: the device `DeviceConfig.mi455x` with the recorded CU arithmetic flags, the image
   and its reconciliation with the device ELF's gfx1250 code object, every packet decoded
   (`decodePacket5`: the kernel-dispatch packet, or the AMD extended kernel-dispatch packet of a
   clustered launch) and admitted with `admitGfx1250`;
3. one seed per schedule entry with `initWaveGfx1250At` at the recorded placement (XCD, SE, CU,
   slot, generation, LDS base, raw dispatch id, global and relative workgroup ids); the seed's
   register bases and cluster rank and size must be the recorded ones;
4. the run: `runDispatchB` (`RjIsa.Machine.Cdna5.ClusterDispatch`: `Isa.cdna5` with the CUs'
   barrier groups, the command processor's cluster state and the cluster multicast loads) over
   the CUs the schedule uses (one coherent global memory, `Sched.ofSequence` as on gfx950), every
   workgroup of the schedule dispatched first (`plans5`), and the result (`resultOf`) with each
   retired wave's `ext` registers and cluster placement (`WaveExt.ofWaveState`).

A run that stops at a model gap is `pending` on what the gap needs (`gapKind`): `memory` (a
memory class the machine does not issue yet: the cdna5 memory issue itself before p8-mach5's
wiring, `Machine.Cdna5.memIssueGap`, or a memory class without a form or memory body, the
FLAT/GLOBAL/SCRATCH bodies of p8-mem2), `barrier` (the workgroup barrier group: counters, named
barriers), `cluster` (p8-cluster's: the cluster barrier, a multicast load in a cluster of several
workgroups) or `tensor` (the tensor DMA, which the machine does not issue yet). Any other gap is
`not runnable`; a launch the model refuses is a failure (`Run5.refused`).

An instruction failure (`Obs.executionFailures`: a decode failure, an execution error) makes
rocjitsu's CU request the engine's exit (`handle_instruction_failure`): the run's outcome is then
`exit-request` and the completion signal is not decremented (`withExitRequest`).
-/

namespace RjIsaTest.O3.Cdna5

open Lean RjIsa RjIsa.Machine RjIsa.Launch RjIsaTest.O3

/-! ## Recordings -/

def schema5 : String := "lean-rj-isa/o3-recording/v1+cdna5"

/-- The gfx1250 members of a recorded wave: its cluster placement (rank, workgroups in its
cluster) and the wave-owned registers of later targets (`ArchExtState`: WAVE_SCHED_MODE, the
GFX12 user exception flags and trap control, the setreg/VGPR-MSB hazard latch). -/
structure WaveExt where
  clusterRank : Nat
  clusterSize : Nat
  waveSchedMode : BitVec 32
  excpFlagUserExtra : BitVec 32
  trapCtrl : BitVec 32
  setregVgprMsbHazard : Bool
  deriving BEq, Inhabited

/-- A gfx1250 recording: the gfx950 members (`base`), the configuration's tick bound and one
`WaveExt` per wave of `base.waves`. -/
structure Recording5 where
  base : Recording
  maxTicks : Nat
  ext : Array WaveExt

/-- An object without the members `ks`. -/
def without (j : Json) (ks : List String) : Except String Json := do
  return Json.mkObj ((← members j).toList.filter fun (k, _) => !ks.contains k)

def WaveExt.parse (w : Json) : Except String WaveExt := do
  let p ← field w "placement"
  let x ← field w "ext"
  pure { clusterRank := ← nat p "cluster_rank", clusterSize := ← nat p "cluster_size",
         waveSchedMode := ← hexOf 32 x "wave_sched_mode",
         excpFlagUserExtra := ← hexOf 32 x "excp_flag_user_extra",
         trapCtrl := ← hexOf 32 x "trap_ctrl",
         setregVgprMsbHazard := ← bool x "setreg_vgpr_msb_hazard" }

def Recording5.parse (j : Json) : Except String Recording5 := do
  unless (← nat j "v") == 1 && (← str j "schema") == schema5 do
    throw s!"not an {schema5} recording"
  let l ← field j "launch"
  let cfg ← field l "config"
  let maxTicks ← nat cfg "max_ticks"
  let waves ← arr j "waves"
  let ext ← waves.mapM WaveExt.parse
  let waves ← waves.mapM fun w => do
    let p ← without (← field w "placement") ["cluster_rank", "cluster_size"]
    pure ((← without w ["ext"]).setObjVal! "placement" p)
  let l := l.setObjVal! "config" (← without cfg ["max_ticks"])
  let j := ((j.setObjVal! "schema" (.str schema)).setObjVal! "launch" l).setObjVal! "waves"
    (.arr waves)
  return { base := ← Recording.parse j, maxTicks, ext }

def WaveExt.renderRegs (x : WaveExt) : Json := Json.mkObj [
  ("wave_sched_mode", .str (hex32 x.waveSchedMode)),
  ("excp_flag_user_extra", .str (hex32 x.excpFlagUserExtra)),
  ("trap_ctrl", .str (hex32 x.trapCtrl)), ("setreg_vgpr_msb_hazard", .bool x.setregVgprMsbHazard)]

def renderWave5 (w : WaveRec) (x : WaveExt) : Json :=
  let j := w.render
  let p := ((j.getObjValD "placement").setObjVal! "cluster_rank" (nj x.clusterRank)).setObjVal!
    "cluster_size" (nj x.clusterSize)
  (j.setObjVal! "placement" p).setObjVal! "ext" x.renderRegs

def Recording5.render (r : Recording5) : Json :=
  let j := r.base.render
  let l := j.getObjValD "launch"
  let l := l.setObjVal! "config" ((l.getObjValD "config").setObjVal! "max_ticks" (nj r.maxTicks))
  let j := (j.setObjVal! "schema" (.str schema5)).setObjVal! "launch" l
  j.setObjVal! "waves" (.arr ((r.base.waves.zip r.ext).map fun (w, x) => renderWave5 w x))

/-- The `WaveExt` of a wave state. -/
def WaveExt.ofWaveState {c : WaveConfig} (s : WaveState c) : WaveExt :=
  { clusterRank := s.ident.clusterRank.toNat, clusterSize := s.ident.clusterSize.toNat,
    waveSchedMode := s.ext.waveSchedMode, excpFlagUserExtra := s.ext.gfx12ExcpFlagUserExtra,
    trapCtrl := s.ext.gfx12TrapCtrl, setregVgprMsbHazard := s.ext.setregVgprMsbHazard }

/-- A wave state with `x`'s members (the inverse of `WaveExt.ofWaveState`; tests the reader). -/
def WaveExt.apply {c : WaveConfig} (x : WaveExt) (s : WaveState c) : WaveState c :=
  { s with
    ident := { s.ident with clusterRank := BitVec.ofNat 32 x.clusterRank,
                            clusterSize := BitVec.ofNat 32 x.clusterSize },
    ext := { s.ext with waveSchedMode := x.waveSchedMode,
                        gfx12ExcpFlagUserExtra := x.excpFlagUserExtra,
                        gfx12TrapCtrl := x.trapCtrl, setregVgprMsbHazard := x.setregVgprMsbHazard } }

/-! ## The launch -/

/-- Decode a 64-byte packet of a gfx1250 launch: a kernel-dispatch packet (`Packet.decode`), or
the AMD extended kernel-dispatch packet (vendor-specific type 0, `amd_format` 3: the setup byte,
workgroup sizes, cluster counts and sizes, segment sizes, kernel object, kernarg address,
dependent and completion signals), whose grid is count × cluster size × workgroup size per
dimension (each factor nonzero, the product within 32 bits). The model has no dependent signal.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/aql/amd_vendor_packets.h:33-42 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/aql/aql_packet_processor.cpp:26-37 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/aql/aql_packet_processor.cpp:197-256 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/aql/aql_packet_processor.cpp:278-300 @ e74d2436 -/
def decodePacket5 (b : ByteArray) : Except String Packet := do
  unless b.size == 64 do throw s!"packet of {b.size} bytes"
  let header := leNat b 0 2
  if header % 256 == 2 then return ← Packet.decode b
  unless header % 256 == 0 do throw s!"packet type {header % 256}, not a kernel dispatch"
  let format := leNat b 2 1
  unless format == 3 do throw s!"vendor-specific packet of format {format}, not a kernel dispatch"
  unless leNat b 48 8 == 0 do throw "extended dispatch with a dependent signal"
  let wg : Dim3 := { x := leNat b 4 2, y := leNat b 6 2, z := leNat b 8 2 }
  let cc : Dim3 := { x := leNat b 12 4, y := leNat b 16 2, z := leNat b 18 2 }
  let cs : Dim3 := { x := leNat b 20 1, y := leNat b 21 1, z := leNat b 22 1 }
  let grid (n s w : Nat) : Except String Nat := do
    unless n != 0 && s != 0 && w != 0 && n * s * w < 2 ^ 32 do
      throw "malformed extended dispatch dimensions"
    return n * s * w
  return { header, completionSignal := leNat b 56 8,
           aql := { setup := leNat b 3 1, workgroupSize := wg,
                    gridSize := { x := ← grid cc.x cs.x wg.x, y := ← grid cc.y cs.y wg.y,
                                  z := ← grid cc.z cs.z wg.z },
                    privateSegmentSize := leNat b 24 4, groupSegmentSize := leNat b 28 4,
                    kernelObject := leNat b 32 8, kernargAddress := leNat b 40 8,
                    clusterCount := cc, clusterSize := cs } }

/-- The device of a gfx1250 launch: `DeviceConfig.mi455x` (the recorder's
`configs/gfx1250_mi455x.json`) with the recorded CU arithmetic flags. -/
def deviceOf5 (l : Launch) : Except String DeviceConfig := do
  unless l.target == "gfx1250" do throw s!"target {l.target}, not gfx1250"
  unless l.config.path == "configs/gfx1250_mi455x.json" do
    throw s!"configuration {l.config.path}, not configs/gfx1250_mi455x.json"
  let d ← deviceOf l
  return { DeviceConfig.mi455x with semantics := d.semantics, hostFlags := d.hostFlags }

/-- `reconcile` for gfx1250: the descriptor bytes at `kernel_object`, and every code region equal
to the device ELF's gfx1250 code object loaded at `load_base`. -/
def reconcile5 (l : Launch) (img : LaunchImage) : Except String Unit := do
  unless bytesEq (img.read l.code.kernelObject 64) l.code.kernelDescriptor do
    throw "the bytes at kernel_object differ from code.kernel_descriptor"
  unless l.code.load == "segments" do throw s!"code load {l.code.load}, not segments"
  let cos ← (parseExecutable l.code.deviceElf).mapError fun e => s!"device ELF: {e.describe}"
  let some co := (codeObjectsFor cos .gfx1250)[0]? | throw "device ELF: no gfx1250 code object"
  let some segs := loadToMemory co l.code.loadBase | throw "device ELF: load_to_memory failed"
  let loaded : LaunchImage := { segments := segs }
  for r in l.memory do
    if r.role == "code" && !bytesEq (loaded.read r.addr r.bytes.size) r.bytes then
      throw s!"region {r.name} differs from the device ELF loaded at load_base"

/-- Build the seeds of a gfx1250 launch from its schedule (module docstring); with a private
segment the image gains the scratch pool of the XCDs the schedule uses (`Loaded.admit`). -/
def prepare5 (l : Launch) (sched : Array ScheduleEntry) (ext : Array WaveExt)
    (pkts : Array Packet) : Except String Prep := do
  let dev ← deviceOf5 l
  let img := imageOf l
  reconcile5 l img
  let kd := KernelDescriptor.decode l.code.kernelDescriptor
  let some p0 := pkts[0]? | throw "no dispatch"
  let e0 ← (admitGfx1250 dev p0.aql kd).mapError fun e => s!"admission: {repr e}"
  let cfg := e0.waveConfigGfx1250 dev
  if let .error m := cfg.validate then throw s!"wave configuration: {m}"
  let img := if e0.privateSegmentFixedSize == 0 then img
    else
      let xcds := (sched.map (·.placement.xcd)).foldl max 0 + 1
      { segments := img.segments.push
          { name := "scratch", base := e0.scratchPool, bytes := .empty,
            size := e0.scratchPerWave * (xcds * dev.shaderEngines * scratchWavesPerSe dev) } }
  unless sched.size == ext.size do throw "a wave without its gfx1250 members"
  let mut cus : Array (Nat × Nat × Nat) := #[]
  let mut seeds : Array (Seed cfg) := #[]
  for (en, x) in sched.zip ext do
    let pl := en.placement
    let some k := l.dispatches.findIdx? (·.ordinal == en.key.dispatch)
      | throw s!"wave {en.key}: no dispatch {en.key.dispatch}"
    let some (d : Dispatch) := l.dispatches[k]? | throw s!"wave {en.key}: no dispatch"
    let some pkt := pkts[k]? | throw s!"wave {en.key}: no packet"
    let dev' := { dev with xccId := pl.xcd, dispatchId := pl.rawDispatchId }
    let e ← (admitGfx1250 dev' pkt.aql kd).mapError fun e => s!"admission: {repr e}"
    unless en.key.wg ≥ d.wgIdOffset && pl.generation ≥ 1 do
      throw s!"wave {en.key}: workgroup below the dispatch's offset or generation 0"
    let wpl : WgPlacement := { se := pl.se, cu := pl.cu, ldsBase := pl.ldsBase, firstSlot := pl.slot }
    let s ← (initWaveGfx1250At dev' e img wpl pl.slot (pl.generation - 1) en.key.wg
      (en.key.wg - d.wgIdOffset) en.key.wave).mapError fun err => s!"wave {en.key}: {repr err}"
    unless s.ident.sgprBase == pl.sgprBase && s.ident.vgprBase == pl.vgprBase do
      throw s!"wave {en.key}: register bases {s.ident.sgprBase}/{s.ident.vgprBase}, recorded {pl.sgprBase}/{pl.vgprBase}"
    unless s.ident.clusterRank.toNat == x.clusterRank && s.ident.clusterSize.toNat == x.clusterSize do
      throw s!"wave {en.key}: cluster rank/size {s.ident.clusterRank.toNat}/{s.ident.clusterSize.toNat}, recorded {x.clusterRank}/{x.clusterSize}"
    let key := (pl.xcd, pl.se, pl.cu)
    let ci ← match cus.idxOf? key with
      | some i => pure i
      | none => do cus := cus.push key; pure (cus.size - 1)
    if h : e.waveConfigGfx1250 dev' = cfg then
      seeds := seeds.push { cu := ci, slot := pl.slot, wave := h ▸ s }
    else throw s!"wave {en.key}: wave configuration differs from the first dispatch's"
  return { dev, cfg, seeds, cus, packets := pkts, image := img }

/-! ## The run -/

/-- What a gfx1250 run gives: the result with every retired wave's `WaveExt`, a model gap the
named work will close (`pending`: `memory`, `barrier`, `cluster`), another model gap
(`notRunnable`), or a launch the model refuses (`refused`). -/
inductive Run5 where
  | ran (r : Result) (ext : Array (WaveKey × WaveExt))
  | pending (on why : String)
  | notRunnable (why : String)
  | refused (why : String)

def mentions (s tok : String) : Bool := (s.splitOn tok).length > 1

/-- The encodings whose classes are memory instructions. -/
def memoryFam : Decode.Cdna5.Fam → Bool
  | .smem | .vds | .vbuffer | .vimage | .vflat | .vscratch | .vglobal => true
  | _ => false

/-- The class id of a gap `cdna5 class N is not covered`. -/
def uncoveredClass (reason : String) : Option Nat :=
  match reason.splitOn "cdna5 class " with
  | [_, rest] =>
    if mentions rest " is not covered" then (rest.splitOn " ").head?.bind (·.toNat?) else none
  | _ => none

/-- What a gap needs (module docstring), `none` for a gap no named work closes. A class without
a form is `memory` when its encoding is a memory one, `tensor` for the tensor DMA. `runCu` ends
at a gap with the default CU state, so a barrier gap is told apart by the wave's seed `s` in the
gap's slot (its workgroup and cluster do not change while it runs): without a barrier group only
the cluster barrier can be needed (`cluster`), as for `s_barrier_wait` on -3 or -4; otherwise
the group's (`barrier`; with a cluster too, a signal on -3 or -4 is counted here).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1230-1259 @ e74d2436 -/
def gapKind {c : WaveConfig} (s : Option (WaveState c)) (g : RjIsa.Exec.Gap) : Option String :=
  let r := g.reason
  if mentions r "the cdna5 memory" || mentions r "has a form without a memory body" then
    some "memory"
  else if mentions r "tensor DMA" then some "tensor"
  else if mentions r "cluster multicast" then some "cluster"
  else if mentions r "needs the CU barrier group or cluster barrier" then
    if mentions r "on a cluster barrier" ||
        (s.map fun s => !RjIsa.Glue.Cdna5.ScalarBarrier.hasGroup s).getD false then some "cluster"
    else some "barrier"
  else match uncoveredClass r with
    | some n =>
      let k := Decode.Cdna5.clsOf n
      if k.ir.startsWith "TENSOR_" then some "tensor"
      else if memoryFam k.fam then some "memory"
      else none
    | none => none

/-- The outcome after an instruction failure (module docstring): `exit-request` with exit code
1, the completion signal not decremented. The model runs the other waves on; every recorded
failure is in a one-wave launch.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:1548-1568 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:3344-3366 @ e74d2436 -/
def withExitRequest {P : Type} {c : WaveConfig} (l : Launch) (ds : DStateOf P c) (r : Result) :
    Result :=
  if ds.retired.any (·.final.obs.executionFailures > 0) then
    { r with outcome := { r.outcome with
        engine := "exit-request", exitCode := 1,
        signalAfter := match l.signal with | none => -1 | some s => s.initial } }
  else r

/-- The workgroups of a prepared gfx1250 launch (`WgPlan`), one per workgroup of the schedule
(`begin_workgroup`, `register_cluster_workgroup`): its CU and LDS base and the dispatch and
workgroup ids its waves carry (its first wave's seed), `wfs_per_workgroup`, the descriptor's
named-barrier count and, in a dispatch with workgroup clusters (`has_workgroup_clusters`: more
than one workgroup per cluster), the cluster's first workgroup and its workgroups in rank order
(`cluster_base_local_wg_id`, `cluster_peer_local_wg_id`, offset by the dispatch's first
workgroup id).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2932-2936 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/command_processor.cpp:2455-2484 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/dispatch_entry.h:531 @ e74d2436 -/
def plans5 (l : Launch) (sched : Array ScheduleEntry) (p : Prep) :
    Except String (List RjIsa.Machine.Cdna5.Barrier.WgPlan) := do
  let kd := KernelDescriptor.decode l.code.kernelDescriptor
  let mut out : Array RjIsa.Machine.Cdna5.Barrier.WgPlan := #[]
  for (en, sd) in sched.zip p.seeds do
    let s := sd.wave
    unless s.ident.wgId.toNat == en.key.wg do
      throw s!"wave {en.key}: workgroup id {s.ident.wgId.toNat}, scheduled {en.key.wg}"
    if out.any fun g => g.did == s.ident.dispatchId && g.wg == s.ident.wgId then continue
    let some k := l.dispatches.findIdx? (·.ordinal == en.key.dispatch)
      | throw s!"wave {en.key}: no dispatch {en.key.dispatch}"
    let some (d : Dispatch) := l.dispatches[k]? | throw s!"wave {en.key}: no dispatch"
    let some pkt := p.packets[k]? | throw s!"wave {en.key}: no packet"
    let e ← (admitGfx1250 p.dev pkt.aql kd).mapError fun e => s!"admission: {repr e}"
    let loc := en.key.wg - d.wgIdOffset
    let size := e.clusterSize.prod
    let cluster := if size ≤ 1 then none
      else some (BitVec.ofNat 32 (e.clusterBaseOf loc + d.wgIdOffset),
        (List.range size).map fun r => BitVec.ofNat 32 (e.clusterPeer loc r + d.wgIdOffset))
    out := out.push { cu := sd.cu, did := s.ident.dispatchId, wg := s.ident.wgId,
                      waves := e.wfsPerWg, named := e.namedBarriers, ldsBase := s.lds.base.toNat,
                      cluster }
  return out.toList

/-- Run a gfx1250 fixture (module docstring). -/
def runO3Cdna5 (i : Input) (ext : Array WaveExt) : Run5 :=
  match i.launch.dispatches.mapM (decodePacket5 ·.packet) with
  | .error why => .refused s!"launch: {why}"
  | .ok pkts =>
    match prepare5 i.launch i.schedule ext pkts with
    | .error why => .refused s!"launch: {why}"
    | .ok p =>
    match plans5 i.launch i.schedule p with
    | .error why => .refused s!"launch: {why}"
    | .ok plans =>
      let lds : Array (BitVec 8) := Array.replicate (p.dev.ldsSizeKb * 1024) 0
      let ds : Isa.cdna5.DState p.cfg :=
        DStateOf.init p.cus.size p.dev.wfSlots (fun _ => lds) (p.image.vm true)
      let sched := Sched.ofSequence (i.schedule.map fun en => (en.dispatchSeq, en.endSeq))
      let (b, e) := RjIsa.Machine.Cdna5.Barrier.runDispatchB Isa.cdna5.table {} plans p.seeds
        sched stepFuel roundFuel ds
      let ds := b.ds
      let where_ (k slot : Nat) : String := s!"CU {p.cus[k]?.getD (0, 0, 0)} slot {slot}"
      match e with
      | .gap k slot g =>
        let seed := (p.seeds.find? fun sd => sd.cu == k && sd.slot == slot).map (·.wave)
        let cls := ((uncoveredClass g.reason).map fun n => s!" ({(Decode.Cdna5.clsOf n).ir})").getD ""
        match gapKind seed g with
        | some on => .pending on s!"model gap at {where_ k slot}: {g.reason}{cls}"
        | none => .notRunnable s!"model gap at {where_ k slot}: {g.reason}{cls}"
      | .idle k =>
        let barrier := (ds.cus[k]?.map fun cs => cs.slots.any fun o =>
          o.any fun sl => !sl.wave.isHalted && RjIsa.Machine.atBarrier sl.wave).getD false
        if barrier then .pending "barrier" s!"idle at a workgroup barrier on {where_ k 0}"
        else
          let r := withExitRequest i.launch ds (resultOf i.launch i.schedule p ds e)
          .ran r (ds.retired.filterMap fun r =>
            (i.schedule[r.seed]?).map fun en => (en.key, WaveExt.ofWaveState r.final.wave))
      | _ =>
        let r := withExitRequest i.launch ds (resultOf i.launch i.schedule p ds e)
        .ran r (ds.retired.filterMap fun r =>
          (i.schedule[r.seed]?).map fun en => (en.key, WaveExt.ofWaveState r.final.wave))

/-- The `WaveExt` members of the retired waves against the recording's (a wave missing on either
side is `compareMachine`'s mismatch). -/
def compareExt (want got : Array (WaveKey × WaveExt)) (d : Diffs) : Diffs := Id.run do
  let mut d := d
  for (k, w) in want do
    if let some (_, g) := got.find? (·.1 == k) then
      if w.clusterRank != g.clusterRank || w.clusterSize != g.clusterSize then
        d := d.add s!"wave {k}: placement cluster: expected {w.clusterRank}/{w.clusterSize}, got {g.clusterRank}/{g.clusterSize}"
      if w.waveSchedMode != g.waveSchedMode then
        d := d.add s!"wave {k}: ext wave_sched_mode: expected {hex32 w.waveSchedMode}, got {hex32 g.waveSchedMode}"
      if w.excpFlagUserExtra != g.excpFlagUserExtra then
        d := d.add s!"wave {k}: ext excp_flag_user_extra: expected {hex32 w.excpFlagUserExtra}, got {hex32 g.excpFlagUserExtra}"
      if w.trapCtrl != g.trapCtrl then
        d := d.add s!"wave {k}: ext trap_ctrl: expected {hex32 w.trapCtrl}, got {hex32 g.trapCtrl}"
      if w.setregVgprMsbHazard != g.setregVgprMsbHazard then
        d := d.add s!"wave {k}: ext setreg_vgpr_msb_hazard: expected {w.setregVgprMsbHazard}, got {g.setregVgprMsbHazard}"
  return d

/-- The recording's waves keyed with their `WaveExt`. -/
def Recording5.keyedExt (r : Recording5) : Array (WaveKey × WaveExt) :=
  (r.base.waves.zip r.ext).map fun (w, x) => (w.key, x)

/-- A machine's run against a recording: `compareMachine` plus `compareExt`. -/
def compare5 (c : Comparator) (rec : Recording5) (r : Result) (ext : Array (WaveKey × WaveExt)) :
    Diffs :=
  compareExt rec.keyedExt ext (compareMachine c rec.base r)

end RjIsaTest.O3.Cdna5
