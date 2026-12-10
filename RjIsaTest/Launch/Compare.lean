-- SPDX-License-Identifier: MIT
import Std.Data.HashMap
import Std.Data.HashSet
import RjIsaTest.Launch.Fixture

/-!
# Launch records against the Lean launch

`checkRecord` replays one fixture with `RjIsa.Launch` and compares it with the native record
(`oracle/launch/records`, schema `rjisa-launch-record/1`; `docs/launch.md`, "Checker"):

* the record's inputs are the fixture's (on gfx1250 also the target and the cluster size);
* the load: outcome, the count of code objects for the device's target, image and memory sizes,
  bundle triple, descriptor offset, kernel object address, the descriptor bytes, rocjitsu's
  metadata parse (version and the kernel's entry, or the error), the kernarg address and bytes;
* the memory image: every recorded page (all nonzero pages but the harness queue and signal) is
  the Lean image's bytes, and every nonzero byte the Lean image writes lies in a recorded page;
* admission: no dispatch when Lean rejects the packet; otherwise the dispatch record;
* the waves, matched by workgroup id and wave index: identity, placement and CU view, the wave
  configuration, PC, EXEC, VCC, M0, STATUS, MODE, TRAPSTS, the TTMPs, the VGPR write mask,
  scratch, LDS window, wait counters and targets (on gfx1250 also the GFX12 counters and targets
  and the VGPR-MSB mode), run state, end reason, sleep, execution error, trap, barrier and
  extension state, every SGPR of the block (the larger of the native and the Lean block; words
  past the smaller one must be 0) and every VGPR lane of the block (512 registers on gfx950, 1,024
  on gfx1250). Every compared wave must have been dispatched before any instruction ran;
* on gfx1250 the dispatch record's cluster size and code target;
* a launch Lean stops at a workgroup that does not fit (rocjitsu waits for a CU: multi-round
  residency, not modelled) is compared up to that workgroup: the resident waves are the native
  waves dispatched before the first instruction, and rocjitsu dispatches every wave of the grid
  eventually.
-/

namespace RjIsaTest.Launch

open Lean RjIsa RjIsa.Launch

/-- Mismatches so far; `Except` for malformed records. -/
abbrev CheckM := StateT (Array String) (Except String)

def note (msg : String) : CheckM Unit := modify (·.push msg)

def expectEq {α} [BEq α] [ToString α] (what : String) (native lean : α) : CheckM Unit :=
  unless native == lean do note s!"{what}: native {native}, Lean {lean}"

def field (j : Json) (k : String) : CheckM Json := (j.getObjVal? k : Except String Json)
def str (j : Json) (k : String) : CheckM String := (j.getObjValAs? String k : Except String String)
def nat (j : Json) (k : String) : CheckM Nat := (j.getObjValAs? Nat k : Except String Nat)
def bool (j : Json) (k : String) : CheckM Bool := (j.getObjValAs? Bool k : Except String Bool)
def arr (j : Json) (k : String) : CheckM (Array Json) := do
  ((← field j k).getArr? : Except String (Array Json))
def nats (j : Json) (k : String) : CheckM (List Nat) := do
  (← arr j k).toList.mapM fun x => (x.getNat? : Except String Nat)

def h64 (v : BitVec 64) : String := hexN v.toNat 16
def h32 (v : BitVec 32) : String := hexN v.toNat 8

/-! ## Metadata -/

/-- A metadata string as the exporter's JSON carries it (its bytes, read as UTF-8). -/
def mdText (s : String) : Option String := String.fromUTF8? (latin1Bytes s)

/-- A metadata value equals the exporter's JSON of rocjitsu's parse (maps as key sets). -/
def mdEq : Nat → MdValue → Json → Bool
  | 0, _, _ => false
  | _ + 1, .int x _, .num n => n.exponent == 0 && n.mantissa == Int.ofNat x
  | _ + 1, .str s, .str t => mdText s == some t
  | _ + 1, .bool b, .bool c => b == c
  | _ + 1, .nil, .null => true
  | n + 1, .arr xs, .arr ys => xs.size == ys.size && (xs.zip ys).all fun (x, y) => mdEq n x y
  | n + 1, .map kvs, j =>
    (match j.getObj? with | .ok o => o.size == kvs.size | .error _ => false) &&
      kvs.all fun (k, v) => match mdText k with
        | some k' => match j.getObjVal? k' with
          | .ok jv => mdEq n v jv
          | .error _ => false
        | none => false
  | _ + 1, _, _ => false

def checkMetadata (md : Except MetadataError MdValue) (entry : Option MdValue) (j : Json) :
    CheckM Unit := do
  match md, j.getObjValAs? String "error" with
  | .error e, .ok msg => expectEq "metadata error" msg e.describe
  | .error e, .error _ => note s!"metadata: rocjitsu parses it, Lean: {e.describe}"
  | .ok _, .ok msg => note s!"metadata: rocjitsu: {msg}, Lean parses it"
  | .ok root, .error _ =>
    let ver ← field j "version"
    match root.field? "amdhsa.version" with
    | some v => unless mdEq 64 v ver do note "metadata amdhsa.version differs"
    | none => unless ver == Json.null do note "metadata amdhsa.version: Lean has none"
    let kj ← field j "kernel"
    match entry with
    | some v => unless mdEq 64 v kj do note "metadata kernel entry differs"
    | none => unless kj == Json.null do note "metadata kernel entry: Lean has none"

/-! ## Memory -/

def pageBytes : Nat := 4096

/-- Recorded pages are the image's bytes; the image's nonzero bytes lie in recorded pages. -/
def checkMemory (img : LaunchImage) (pages : Array Json) : CheckM Unit := do
  let mut seen : Std.HashSet Nat := {}
  for p in pages do
    let a ← (parseHex (← str p "address") : Except String Nat)
    let b ← (parseHexBytes (← str p "bytes") : Except String ByteArray)
    seen := seen.insert a
    let lean := img.read a b.size
    unless lean.data == b.data do
      let k := (List.range b.size).find? (fun k => lean[k]? != b[k]?) |>.getD 0
      note s!"memory {hexN (a + k) 16}: native {hexN (b[k]?.getD 0).toNat 2}, Lean {hexN (lean[k]?.getD 0).toNat 2}"
  for seg in img.segments do
    let stray := (List.range seg.bytes.size).find? fun k =>
      seg.bytes[k]? != some 0 && !seen.contains ((seg.base + k) / pageBytes * pageBytes) &&
        img.byte (seg.base + k) != 0
    if let some k := stray then
      note s!"memory {hexN (seg.base + k) 16} ({seg.name}): Lean nonzero, page not resident natively"

/-! ## Dispatch and waves -/

def checkDispatch (dev : DeviceConfig) (e : DispatchEntry) (pkt : AqlPacket) (j : Json) :
    CheckM Unit := do
  if dev.arch == .gfx1250 then
    expectEq "dispatch cluster" (← nats j "cluster")
      [e.clusterSize.x, e.clusterSize.y, e.clusterSize.z]
    expectEq "dispatch code_target" (← nat j "code_target") dev.arch.codeTargetId
  expectEq "dispatch_id" (← nat j "dispatch_id") e.dispatchId
  expectEq "dispatch kernel_object" (← str j "kernel_object") (hexN e.kernelObject 16)
  expectEq "entry_pc" (← str j "entry_pc") (h64 e.entryPc)
  expectEq "lds_size_bytes" (← nat j "lds_size_bytes") e.groupSegmentFixedSize
  expectEq "wave_size" (← nat j "wave_size") e.waveSize
  expectEq "grid" (← nats j "grid") [pkt.gridSize.x, pkt.gridSize.y, pkt.gridSize.z]
  expectEq "workgroup" (← nats j "workgroup")
    [pkt.workgroupSize.x, pkt.workgroupSize.y, pkt.workgroupSize.z]
  expectEq "workgroup_count" (← nat j "workgroup_count") e.totalWgs
  expectEq "wfs_per_workgroup" (← nat j "wfs_per_workgroup") e.wfsPerWg
  expectEq "sgprs_per_wf" (← nat j "sgprs_per_wf") e.sgprsPerWf
  expectEq "vgprs_per_wf" (← nat j "vgprs_per_wf") e.vgprsPerWf

/-- `WfState` order. -/
def runStateIndex : RunState → Nat
  | .halted => 0 | .running => 1 | .waitcnt => 2 | .vmRetry => 3 | .barrier => 4
  | .gwsWait => 5 | .ending => 6 | .exportWait => 7 | .paramWait => 8 | .memoryTrap => 9

def endReasonIndex : EndReason → Nat
  | .none => 0 | .normal => 1 | .saved => 2 | .orderedPsDone => 3

/-- `InstructionExecutionError` order (`None` first). -/
def execErrorIndex : Option ExecError → Nat
  | none => 0
  | some .invalidInstructionEncoding => 1 | some .unsupportedOperandValue => 2
  | some .missingExecutionBackend => 3 | some .invalidRegisterAccess => 4
  | some .unimplementedInstruction => 5 | some .decodeFailure => 6
  | some .illegalInstruction => 7 | some .pluginFailure => 8 | some .gwsFailure => 9

/-- Sparse `[[k..., "0x..."]]` register lists as a map from the leading indices. -/
def sparse (xs : Array Json) (keys : Nat) : Except String (Std.HashMap (List Nat) Nat) := do
  let mut m : Std.HashMap (List Nat) Nat := {}
  for x in xs do
    let p ← x.getArr?
    let ks ← (p.toList.take keys).mapM (·.getNat?)
    m := m.insert ks (← parseHex (← (p[keys]?.getD Json.null).getStr?))
  return m

def checkWave (dev : DeviceConfig) {c : WaveConfig} (slot : WaveSlot) (s : WaveState c) (j : Json) :
    CheckM Unit := do
  let i := s.ident
  expectEq "instructions_before" (← nat j "instructions_before") 0
  expectEq "wf_id" (← nat j "wf_id") i.slot
  expectEq "generation" (← nat j "generation") i.generation.toNat
  expectEq "wg_id" (← nat j "wg_id") i.wgId.toNat
  expectEq "wg_coord" (← nats j "wg_coord") (i.wgCoord.toList.map (·.toNat))
  expectEq "dispatch_id" (← nat j "dispatch_id") i.dispatchId.toNat
  expectEq "queue_packet_id" (← nat j "queue_packet_id") i.queuePacketId.toNat
  expectEq "code_load_bias" (← str j "code_load_bias") (h64 i.codeLoadBias)
  expectEq "wave_in_group" (← nat j "wave_in_group") i.waveInGroup.toNat
  expectEq "process_id" (← nat j "process_id") i.processId.toNat
  expectEq "queue_id" (← nat j "queue_id") i.queueId.toNat
  expectEq "cluster_rank" (← nat j "cluster_rank") i.clusterRank.toNat
  expectEq "cluster_size" (← nat j "cluster_size") i.clusterSize.toNat
  expectEq "sgpr_alloc" (← nats j "sgpr_alloc") [i.sgprBase, c.numSgprs]
  expectEq "vgpr_alloc" (← nats j "vgpr_alloc") [i.vgprBase, c.numVgprs]
  let cu ← field j "cu"
  let v := s.cu
  expectEq "cu.path" (← str cu "path") s!"soc.xcd{dev.xccId}.se{slot.se}.cu{slot.cu}"
  expectEq "cu.shader_engine" (← nat cu "shader_engine") v.shaderEngineId
  expectEq "cu.shader_array" (← nat cu "shader_array")
    (if v.cusPerShaderArray == 0 then 0 else slot.cu / v.cusPerShaderArray)
  expectEq "cu.shader_array_cu" (← nat cu "shader_array_cu") v.shaderArrayCuId
  expectEq "cu.cus_per_shader_array" (← nat cu "cus_per_shader_array") v.cusPerShaderArray
  expectEq "cu.shader_engine_cu_count" (← nat cu "shader_engine_cu_count") v.shaderEngineCuCount
  expectEq "cu.xcc_id" ((← field cu "xcc_id").getNat?.toOption) v.xccId
  expectEq "cu.sgprs_per_wf" (← nat cu "sgprs_per_wf") dev.sgprsPerWf
  expectEq "cu.vgpr_allocation_block_size" (← nat cu "vgpr_allocation_block_size") dev.vgprsPerWf
  expectEq "cu.multiwave" (← bool cu "multiwave") v.multiwaveWorkgroup
  expectEq "cu.arithmetic_flags" (← str cu "arithmetic_flags") (h64 c.arithmeticFlags)
  expectEq "wf_size" (← nat j "wf_size") c.waveSize.lanes
  expectEq "num_sgprs" (← nat j "num_sgprs") c.numSgprs
  expectEq "num_vgprs" (← nat j "num_vgprs") c.numVgprs
  expectEq "accum_vgpr_base" (← nat j "accum_vgpr_base") c.accumOffset
  expectEq "pc" (← str j "pc") (h64 s.pc)
  expectEq "exec" (← str j "exec") (h64 s.exec)
  expectEq "vcc" (← str j "vcc") (h64 s.vcc)
  expectEq "m0" (← str j "m0") (h32 s.m0)
  expectEq "status" (← str j "status") (h32 s.status)
  expectEq "mode" (← str j "mode") (h32 s.mode)
  expectEq "trapsts" (← str j "trapsts") (h32 s.trapsts)
  expectEq "vgpr_write_mask" (← str j "vgpr_write_mask") (h64 s.vgprWriteMask)
  expectEq "ttmps" (← (← arr j "ttmps").toList.mapM fun x => (x.getStr? : Except String String))
    (s.ttmp.toList.map h32)
  let sc ← field j "scratch"
  let t := s.scratch
  expectEq "flat_scratch" (← str sc "flat_scratch") (h64 t.flatScratch)
  expectEq "scratch lane_size" (← nat sc "lane_size") t.laneSize.toNat
  expectEq "scratch scoreboard_id" (← nat sc "scoreboard_id") t.scoreboardId.toNat
  expectEq "scratch shader_engine_id" (← nat sc "shader_engine_id") t.shaderEngineId.toNat
  expectEq "shared_aperture_base" (← str sc "shared_aperture_base") (h64 t.sharedApertureBase)
  expectEq "shared_aperture_limit" (← str sc "shared_aperture_limit") (h64 t.sharedApertureLimit)
  expectEq "private_aperture_base" (← str sc "private_aperture_base") (h64 t.privateApertureBase)
  expectEq "private_aperture_limit" (← str sc "private_aperture_limit")
    (h64 t.privateApertureLimit)
  expectEq "flat_pointer32" (← bool sc "flat_pointer32") t.flatPointer32
  expectEq "use_wave_apertures" (← bool sc "use_wave_apertures") t.apertureOverride
  let lds ← field j "lds"
  expectEq "lds.base" (← nat lds "base") s.lds.base.toNat
  expectEq "lds.size" (← nat lds "size") s.lds.size.toNat
  let w := s.wait
  expectEq "wait" (← nats j "wait") [w.vmcnt.toNat, w.lgkmcnt.toNat, w.expcnt.toNat, w.vscnt.toNat]
  let wt := s.waitTarget
  expectEq "wait_target" (← nats j "wait_target")
    [wt.vmcnt.toNat, wt.lgkmcnt.toNat, wt.expcnt.toNat, wt.vscnt.toNat]
  if dev.arch == .gfx1250 then
    expectEq "wait_gfx12" (← nats j "wait_gfx12")
      [w.dscnt.toNat, w.kmcnt.toNat, w.tensorcnt.toNat, w.asynccnt.toNat, w.samplecnt.toNat,
        w.bvhcnt.toNat]
    expectEq "wait_target_gfx12" (← nats j "wait_target_gfx12")
      [wt.dscnt.toNat, wt.kmcnt.toNat, wt.tensorcnt.toNat, wt.asynccnt.toNat, wt.samplecnt.toNat,
        wt.bvhcnt.toNat]
    expectEq "vgpr_msb_mode" (← nat j "vgpr_msb_mode") s.vgprMsbMode.toNat
  expectEq "state" (← nat j "state") (runStateIndex s.run)
  expectEq "end_reason" (← nat j "end_reason") (endReasonIndex s.endReason)
  expectEq "sleep_cycles" (← nat j "sleep_cycles") s.sleep.cycles.toNat
  expectEq "sleep_wakeup" (← bool j "sleep_wakeup") s.sleep.wakeup
  expectEq "exec_error" (← nat j "exec_error") (execErrorIndex s.execError)
  let tr ← field j "trap"
  let ts := s.trap
  expectEq "in_trap_handler" (← bool tr "in_trap_handler") ts.inTrapHandler
  expectEq "trap saved_status" (← str tr "saved_status") (h32 ts.savedStatus)
  expectEq "trap saved_exec" (← str tr "saved_exec") (h64 ts.savedExec)
  expectEq "pending_alu_causes" (← str tr "pending_alu_causes") (h32 ts.pendingAluCauses)
  expectEq "memory_trap_pending" (← bool tr "memory_trap_pending")
    (ts.pendingMemoryTrap != .none)
  expectEq "trap_id" (← nat tr "trap_id") ts.trapId.toNat
  expectEq "interrupt_sent" (← bool tr "interrupt_sent") ts.interruptSent
  expectEq "queue_exception_status" (← str tr "queue_exception_status")
    (h64 ts.queueExceptionStatus)
  expectEq "runtime_exception_status" (← str tr "runtime_exception_status")
    (h64 ts.runtimeExceptionStatus)
  expectEq "self_halted" (← bool tr "self_halted") ts.selfHalted
  expectEq "debug_halted" (← bool tr "debug_halted") ts.debugHalted
  expectEq "debug_suspended" (← bool tr "debug_suspended") ts.debugSuspended
  expectEq "runtime_suspended" (← bool tr "runtime_suspended") ts.runtimeSuspended
  expectEq "fatal_exception_pending" (← bool tr "fatal_exception_pending")
    ts.fatalExceptionPending
  expectEq "fatal_exception_cwsr_valid" (← bool tr "fatal_exception_cwsr_valid")
    ts.fatalExceptionCwsrValid
  expectEq "single_step" (← bool tr "single_step") ts.singleStep
  let br ← field j "barrier"
  expectEq "barrier workgroup_complete" (← bool br "workgroup_complete")
    (s.barrier.complete[1]?.getD false)
  expectEq "barrier trap_complete" (← bool br "trap_complete") (s.barrier.complete[2]?.getD false)
  expectEq "barrier waiting_bit" (← nat br "waiting_bit") (s.barrier.waitingBit.getD 0).toNat
  let ext ← field j "ext"
  expectEq "wave_sched_mode" (← str ext "wave_sched_mode") (h32 s.ext.waveSchedMode)
  expectEq "gfx12_excp_flag_user_extra" (← str ext "gfx12_excp_flag_user_extra")
    (h32 s.ext.gfx12ExcpFlagUserExtra)
  expectEq "gfx12_trap_ctrl" (← str ext "gfx12_trap_ctrl") (h32 s.ext.gfx12TrapCtrl)
  expectEq "setreg_vgpr_msb_hazard" (← bool ext "setreg_vgpr_msb_hazard") s.ext.setregVgprMsbHazard
  -- registers: native blocks are dev.sgprsPerWf / dev.vgprsPerWf; Lean's are c.sgprBlock and
  -- c.vgprBlock (words past the native block must be 0)
  expectEq "sgpr_block" (← nat j "sgpr_block") dev.sgprsPerWf
  expectEq "vgpr_block" (← nat j "vgpr_block") dev.vgprsPerWf
  let sg ← (sparse (← arr j "sgprs") 1 : Except String _)
  for k in [0:max c.sgprBlock dev.sgprsPerWf] do
    let native := sg.getD [k] 0
    let lean := if k < c.sgprBlock then (s.readCell (.sgpr k)).toNat else 0
    if native != lean then note s!"s{k}: native {hexN native 8}, Lean {hexN lean 8}"
  let vg ← (sparse (← arr j "vgprs") 2 : Except String _)
  for r in [0:max c.vgprBlock dev.vgprsPerWf] do
    for lane in [0:64] do
      let native := vg.getD [r, lane] 0
      let lean := if r < c.vgprBlock && lane < c.vgprLanes then (s.readCell (.vgpr r lane)).toNat
        else 0
      if native != lean then
        note s!"v{r}[{lane}]: native {hexN native 8}, Lean {hexN lean 8}"

/-! ## One record -/

def checkInputs (dev : DeviceConfig) (f : Fixture) (j : Json) : CheckM Unit := do
  if dev.arch == .gfx1250 then
    expectEq "inputs.target" (← str j "target") dev.arch.name
    match f.cluster with
    | some c => expectEq "inputs.cluster" (← nats j "cluster") [c.x, c.y, c.z]
    | none => unless j.getObjVal? "cluster" |>.toOption |>.isNone do
        note "inputs.cluster: native has one, the fixture none"
  expectEq "inputs.kernel" (← str j "kernel") f.kernel
  expectEq "inputs.kernel_object_path" (← str j "kernel_object_path") f.codeObject
  expectEq "inputs.grid" (← nats j "grid") [f.grid.x, f.grid.y, f.grid.z]
  expectEq "inputs.workgroup" (← nats j "workgroup") [f.workgroup.x, f.workgroup.y, f.workgroup.z]
  expectEq "inputs.dims" (← nat j "dims") f.dims
  expectEq "inputs.code_base" (← str j "code_base") (hexN f.codeBase 16)
  expectEq "inputs.kernarg_address" (← str j "kernarg_address") (hexN f.kernargAddress 16)
  expectEq "inputs.group_segment_size" (← nat j "group_segment_size") f.groupSegmentSize
  expectEq "inputs.private_segment_size" (← nat j "private_segment_size") f.privateSegmentSize
  if f.hidden != "" then expectEq "inputs.hidden" (← str j "hidden") f.hidden

/-- The load fields rocjitsu reports before it looks the kernel up, from the executable parse. -/
def checkLoadFields (dev : DeviceConfig) (obj : ByteArray) (kernel : String) (ld : Json) :
    CheckM Unit := do
  let .ok cos := parseExecutable obj | pure ()
  let objs := codeObjectsFor cos dev.arch
  let key := s!"{dev.arch.name}_code_objects"
  if let .ok n := ld.getObjValAs? Nat key then expectEq key n objs.size
  let some co := objs[0]? | pure ()
  if let .ok n := ld.getObjValAs? Nat "image_size" then expectEq "image_size" n co.image.size
  if let .ok n := ld.getObjValAs? Nat "mem_size" then expectEq "mem_size" n co.memSize
  if let .ok t := ld.getObjValAs? String "target_triple" then expectEq "target_triple" t co.triple
  if let .ok o := ld.getObjValAs? String "kd_offset" then
    expectEq "kd_offset" o (hexN (co.kdOffset kernel) 16)

/-- How a fixture's launch ended, and how many waves were compared. -/
structure Verdict where
  kind : String
  waves : Nat := 0
  detail : String := ""

/-- Compare the waves Lean dispatched with the native waves of the same workgroup and index. -/
def checkWaves (dev : DeviceConfig) {c : WaveConfig} (lean : Array (WaveSlot × WaveState c))
    (native : Array Json) : CheckM Unit := do
  let mut byKey : Std.HashMap (Nat × Nat) Json := {}
  for w in native do
    byKey := byKey.insert ((← nat w "wg_id"), (← nat w "wave_in_group")) w
  for (slot, s) in lean do
    match byKey[(slot.wg, slot.wave)]? with
    | none => note s!"workgroup {slot.wg} wave {slot.wave}: no native wave"
    | some wj =>
      let before := (← get).size
      checkWave dev slot s wj
      let after ← get
      if after.size > before then
        set (after.extract 0 before ++
          (after.extract before after.size).map (s!"wg {slot.wg} wave {slot.wave}: " ++ ·))

def checkRecord (dev : DeviceConfig) (f : Fixture) (obj : ByteArray) (rec : Json) :
    CheckM Verdict := do
  expectEq "record fixture" (← str rec "fixture") f.name
  let l ← field rec "launch"
  checkInputs dev f (← field l "inputs")
  let ld ← field l "load"
  let outcome ← str ld "outcome"
  checkLoadFields dev obj f.kernel ld
  let i := f.inputs obj dev
  match loadLaunch i with
  | .error err =>
    expectEq "load outcome" outcome err.loadOutcome
    if err.loadOutcome == "loaded" then note s!"Lean rejects a launch rocjitsu loads: {err.describe}"
    expectEq "exit code" (← nat rec "exit_code") 3
    return { kind := "rejected", detail := outcome }
  | .ok lo =>
    expectEq "load outcome" outcome "loaded"
    expectEq "kernel_object" (← str ld "kernel_object") (hexN lo.kernelObject 16)
    expectEq "kernel_descriptor" (← str ld "kernel_descriptor") (hexBytes lo.kdBytes)
    checkMetadata lo.metadata lo.kernelEntry (← field l "metadata")
    let kj ← field l "kernarg"
    expectEq "kernarg address" (← str kj "address") (hexN i.kernargAddress 16)
    expectEq "kernarg bytes" (← str kj "bytes") (hexBytes lo.kernarg)
    checkMemory lo.image (← arr rec "memory")
    let reason ← str (← field l "stop") "reason"
    let dispatches ← arr l "dispatches"
    let waves ← arr l "waves"
    match lo.admit i.device with
    | .error err =>
      expectEq "dispatches" dispatches.size 0
      expectEq "waves" waves.size 0
      expectEq "stop" reason "engine stopped"
      return { kind := "rejected", detail := err.describe }
    | .ok (e, img) =>
      expectEq "dispatches" dispatches.size 1
      if let some dj := dispatches[0]? then checkDispatch i.device e lo.packet dj
      if let .error m := (e.config i.device).validate then note s!"wave configuration: {m}"
      let (_, lw, err) := dispatchWavesOn i.device e img
      let early ← waves.filterM fun w => return (← nat w "instructions_before") == 0
      match err with
      | none =>
        expectEq "waves" waves.size lw.size
        unless reason == "first instruction" || reason == "engine stopped" do
          note s!"stop: {reason}"
        checkWaves i.device lw waves
        return { kind := "launched", waves := lw.size }
      | some (.placement wg) =>
        expectEq "resident waves" early.size lw.size
        expectEq "waves (all eventually dispatched)" waves.size (e.totalWgs * e.wfsPerWg)
        expectEq "stop" reason "all waves dispatched after execution began"
        checkWaves i.device lw early
        return { kind := "partial", waves := lw.size,
                 detail := s!"workgroup {wg} waits for a CU ({waves.size - lw.size} later waves not modelled)" }
      | some err =>
        expectEq "waves" waves.size lw.size
        expectEq "stop" reason "engine stopped"
        checkWaves i.device lw waves
        return { kind := "rejected", waves := lw.size, detail := err.describe }

end RjIsaTest.Launch
