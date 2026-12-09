-- SPDX-License-Identifier: MIT
import Lean.Data.Json

/-!
# O3 recordings

The O3 recording of one fixture (`docs/o3.md`, "Recording format"; written by
`oracle/kernel/src/record.cpp`): the launch (code, memory, dispatches, signal, scratch,
configuration), the outcome, every wave's live-outs immediately before retirement and the declared
memory after completion. `Recording.parse` reads one; `Recording.render` writes it back as JSON with
the same members, so `(render (parse j)).compress = j.compress` (the round trip).

Hex words are `0x`-prefixed lower case. Byte strings are lower-case hex in address order; a VGPR
is 64 lanes of 4 bytes each, little-endian, lane 0 first (as `oracle/baseline`).
-/

namespace RjIsaTest.O3

open Lean

/-! ## Hex -/

def hexVal (c : UInt8) : Option Nat :=
  if 48 ≤ c && c ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c && c ≤ 102 then some (c.toNat - 87)
  else none

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Value of a `0x`-prefixed lower-case hex word. -/
def natOfHex (s : String) : Except String Nat := do
  let u := s.toUTF8
  unless u.size > 2 && u.get! 0 == 48 && u.get! 1 == 120 do throw s!"bad hex word {s}"
  let mut v := 0
  for i in [2:u.size] do
    match hexVal (u.get! i) with
    | some d => v := 16 * v + d
    | none => throw s!"bad hex word {s}"
  return v

def bvOfHex (n : Nat) (s : String) : Except String (BitVec n) := do
  let v ← natOfHex s
  unless v < 2 ^ n do throw s!"{s} exceeds {n} bits"
  return BitVec.ofNat n v

/-- `0x` and `digits` lower-case hex digits of `v`. -/
def hexWord (digits v : Nat) : String :=
  (List.range digits).foldr (fun i acc => acc.push (hexDigit (v / 16 ^ i % 16))) "0x"

def hex32 (v : BitVec 32) : String := hexWord 8 v.toNat
def hex64 (v : BitVec 64) : String := hexWord 16 v.toNat

/-- The bytes of a lower-case hex string, two digits per byte. -/
def bytesOfHex (s : String) : Except String ByteArray := do
  let u := s.toUTF8
  unless u.size % 2 == 0 do throw "odd-length hex string"
  let mut out := ByteArray.empty
  for i in [0:u.size / 2] do
    match hexVal (u.get! (2 * i)), hexVal (u.get! (2 * i + 1)) with
    | some h, some l => out := out.push (UInt8.ofNat (16 * h + l))
    | _, _ => throw s!"bad hex digit at {2 * i}"
  return out

def hexOfBytes (b : ByteArray) : String :=
  b.foldl (fun s x => (s.push (hexDigit (x.toNat / 16))).push (hexDigit (x.toNat % 16))) ""

/-- Little-endian 32-bit words of a byte string. -/
def wordsOfBytes (b : ByteArray) : Array (BitVec 32) :=
  (Array.range (b.size / 4)).map fun i =>
    BitVec.ofNat 32 ((b.get! (4 * i)).toNat ||| (b.get! (4 * i + 1)).toNat <<< 8 |||
      (b.get! (4 * i + 2)).toNat <<< 16 ||| (b.get! (4 * i + 3)).toNat <<< 24)

def bytesOfWords (ws : Array (BitVec 32)) : ByteArray :=
  ws.foldl (fun b w =>
    let v := w.toNat
    ((b.push (UInt8.ofNat v)).push (UInt8.ofNat (v >>> 8))).push (UInt8.ofNat (v >>> 16)) |>.push
      (UInt8.ofNat (v >>> 24))) ByteArray.empty

def bytesEq (a b : ByteArray) : Bool := a.data == b.data

/-! ## JSON access -/

def field (j : Json) (k : String) : Except String Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error s!"missing member {k}"

def str (j : Json) (k : String) : Except String String := do (← field j k).getStr?
def nat (j : Json) (k : String) : Except String Nat := do (← field j k).getNat?
def int (j : Json) (k : String) : Except String Int := do (← field j k).getInt?
def bool (j : Json) (k : String) : Except String Bool := do (← field j k).getBool?
def arr (j : Json) (k : String) : Except String (Array Json) := do (← field j k).getArr?
def hexOf (n : Nat) (j : Json) (k : String) : Except String (BitVec n) := do bvOfHex n (← str j k)
def bytesOf (j : Json) (k : String) : Except String ByteArray := do bytesOfHex (← str j k)

/-- Members of an object, in key order. -/
def members (j : Json) : Except String (Array (String × Json)) := do
  let kvs ← j.getObj?
  return kvs.foldl (init := #[]) fun acc k v => acc.push (k, v)

def natArr (j : Json) (k : String) : Except String (Array Nat) := do
  (← arr j k).mapM (·.getNat?)

def nj (n : Nat) : Json := toJson n
def ij (n : Int) : Json := toJson n
def hj (b : ByteArray) : Json := .str (hexOfBytes b)

/-! ## The launch -/

/-- A declared memory region: code (`code+OFFSET`), an input, output or in-out buffer, or the
kernel arguments; its bytes before the launch. -/
structure Region where
  name : String
  role : String
  addr : Nat
  bytes : ByteArray

/-- One AQL dispatch: the queue it went to (`xcd`: one queue per XCD command processor,
`fanout`: one fan-out queue, `xcd0`: XCD 0 only, `kfd-fanout`: a SimulatedKfd queue), the
workgroup id offset its command processor applies, and the 64-byte packet. -/
structure Dispatch where
  ordinal : Nat
  queue : String
  xcd : Nat
  wgIdOffset : Nat
  packet : ByteArray

structure Signal where
  addr : Nat
  initial : Int
  /-- `amd_signal_t::kind` the launch wrote, `-1` when left 0. -/
  kind : Int

structure Scratch where
  backing : Nat
  size : Nat
  computeTmpringSize : BitVec 32

structure Config where
  path : String
  engineThreads : Nat
  partitionByXcd : Bool
  dispatchThreads : Nat
  loadConfigHostThreads : String
  cpuLimit : String
  /-- Effective `ComputeUnitCore::arithmetic_flags()` (hex) → number of CUs. -/
  cuArithmeticFlags : Array (String × Nat)

structure Code where
  artifact : String
  kernel : String
  /-- `segments` (`load_to_memory`) or `sections` (`.rodata` and `.text` only). -/
  load : String
  loadBase : Nat
  kernelObject : Nat
  kernelDescriptor : ByteArray
  deviceElf : ByteArray

/-- The launch inputs (`docs/o3.md`, "Launch inputs"). -/
structure Launch where
  target : String
  driver : String
  config : Config
  code : Code
  memory : Array Region
  dispatches : Array Dispatch
  signal : Option Signal
  scratch : Option Scratch
  /-- How the caches were primed before the launch (`fanout-primed`), else empty. -/
  prime : String

/-! ## The observation -/

structure Outcome where
  engine : String
  exitCode : Int
  exitMessage : String
  anyCuActiveAfter : Bool
  /-- The completion signal's value after the run, `-1` without a signal. -/
  signalAfter : Int
  wavesDispatched : Nat
  wavesHalted : Nat
  wavesCancelled : Nat
  wavesResident : Nat
  traps : Nat
  execErrors : Nat
  wgsPerXcd : Array Nat

structure WaveKey where
  dispatch : Nat
  wg : Nat
  wave : Nat
  deriving BEq, Hashable, Repr, Inhabited

instance : ToString WaveKey := ⟨fun k => s!"({k.dispatch},{k.wg},{k.wave})"⟩

def WaveKey.lt (a b : WaveKey) : Bool :=
  a.dispatch < b.dispatch || (a.dispatch == b.dispatch &&
    (a.wg < b.wg || (a.wg == b.wg && a.wave < b.wave)))

/-- Where the wave ran: XCD, shader engine, CU, wave slot and its generation, register and LDS
bases, and rocjitsu's raw dispatch id. -/
structure Placement where
  xcd : Nat
  se : Nat
  cu : Nat
  slot : Nat
  generation : Nat
  sgprBase : Nat
  vgprBase : Nat
  ldsBase : Nat
  ldsSize : Nat
  rawDispatchId : Nat
  deriving Inhabited

/-- One wave: its key, schedule (coordinates, placement, dispatch and end sequence numbers) and
its live-outs immediately before retirement. -/
structure WaveRec where
  key : WaveKey
  wgCoord : Array Nat
  placement : Placement
  dispatchSeq : Nat
  endSeq : Nat
  /-- `halted` or `cancelled`. -/
  ending : String
  execError : String
  traps : Nat
  /-- Instructions the wave issued (0 when recorded without a trace). -/
  insts : Nat
  wfSize : Nat
  numSgprs : Nat
  numVgprs : Nat
  accumBase : Nat
  pc : BitVec 64
  exec : BitVec 64
  vcc : BitVec 64
  flatScratch : BitVec 64
  m0 : BitVec 32
  status : BitVec 32
  mode : BitVec 32
  trapsts : BitVec 32
  ttmp : Array (BitVec 32)
  sgpr : Array (BitVec 32)
  /-- `[register][lane]`: `v0..` of the ordinary bank, then `a0..` when ACCUM_OFFSET splits the
  allocation. -/
  vgpr : Array (Array (BitVec 32))
  deriving Inhabited

/-- A declared region after completion: `none` when unchanged. -/
structure FinalRegion where
  name : String
  addr : Nat
  bytes : Option ByteArray

structure Trace where
  instructions : Nat
  mnemonics : Array (String × Nat)

structure Recording where
  fixture : String
  corpus : String
  launch : Launch
  outcome : Outcome
  waves : Array WaveRec
  memory : Array FinalRegion
  trace : Option Trace

def schema : String := "lean-rj-isa/o3-recording/v1"

/-! ## Parsing -/

def Region.parse (j : Json) : Except String Region := do
  pure { name := ← str j "name", role := ← str j "role", addr := ← natOfHex (← str j "addr"),
         bytes := ← bytesOf j "bytes" }

def Dispatch.parse (j : Json) : Except String Dispatch := do
  pure { ordinal := ← nat j "ordinal", queue := ← str j "queue", xcd := ← nat j "xcd",
         wgIdOffset := ← nat j "wg_id_offset", packet := ← bytesOf j "packet" }

def Launch.parse (j : Json) : Except String Launch := do
  let c ← field j "config"
  let flags ← (← members (← field c "cu_arithmetic_flags")).mapM fun (k, v) => do
    pure (k, ← v.getNat?)
  let config : Config := {
    path := ← str c "path", engineThreads := ← nat c "engine_threads",
    partitionByXcd := ← bool c "partition_by_xcd", dispatchThreads := ← nat c "dispatch_threads",
    loadConfigHostThreads := ← str c "load_config_host_threads", cpuLimit := ← str c "cpu_limit",
    cuArithmeticFlags := flags }
  let k ← field j "code"
  let code : Code := {
    artifact := ← str k "artifact", kernel := ← str k "kernel", load := ← str k "load",
    loadBase := ← natOfHex (← str k "load_base"),
    kernelObject := ← natOfHex (← str k "kernel_object"),
    kernelDescriptor := ← bytesOf k "kernel_descriptor", deviceElf := ← bytesOf k "device_elf" }
  let signal ← match ← field j "signal" with
    | .null => pure none
    | s => pure (some { addr := ← natOfHex (← str s "addr"), initial := ← int s "initial",
                        kind := ← int s "kind" : Signal })
  let scratch ← match ← field j "scratch" with
    | .null => pure none
    | s => pure (some { backing := ← natOfHex (← str s "backing"), size := ← nat s "size",
                        computeTmpringSize := ← hexOf 32 s "compute_tmpring_size" : Scratch })
  pure { target := ← str j "target", driver := ← str j "driver", config, code,
         memory := ← (← arr j "memory").mapM Region.parse,
         dispatches := ← (← arr j "dispatches").mapM Dispatch.parse, signal, scratch,
         prime := ← str j "prime" }

def Outcome.parse (j : Json) : Except String Outcome := do
  pure { engine := ← str j "engine", exitCode := ← int j "exit_code",
         exitMessage := ← str j "exit_message", anyCuActiveAfter := ← bool j "any_cu_active_after",
         signalAfter := ← int j "signal_after", wavesDispatched := ← nat j "waves_dispatched",
         wavesHalted := ← nat j "waves_halted", wavesCancelled := ← nat j "waves_cancelled",
         wavesResident := ← nat j "waves_resident", traps := ← nat j "traps",
         execErrors := ← nat j "exec_errors", wgsPerXcd := ← natArr j "wgs_per_xcd" }

def parseVgpr (j : Json) : Except String (Array (BitVec 32)) := do
  let b ← bytesOfHex (← j.getStr?)
  unless b.size % 4 == 0 do throw s!"VGPR of {b.size} bytes"
  return wordsOfBytes b

def WaveRec.parse (j : Json) : Except String WaveRec := do
  let k ← field j "key"
  let p ← field j "placement"
  let q ← field j "seq"
  let words (key : String) : Except String (Array (BitVec 32)) := do
    (← arr j key).mapM fun w => do bvOfHex 32 (← w.getStr?)
  pure {
    key := { dispatch := ← nat k "dispatch", wg := ← nat k "wg", wave := ← nat k "wave" },
    wgCoord := ← natArr j "wg_coord",
    placement := {
      xcd := ← nat p "xcd", se := ← nat p "se", cu := ← nat p "cu", slot := ← nat p "slot",
      generation := ← nat p "generation", sgprBase := ← nat p "sgpr_base",
      vgprBase := ← nat p "vgpr_base", ldsBase := ← nat p "lds_base", ldsSize := ← nat p "lds_size",
      rawDispatchId := ← nat p "raw_dispatch_id" },
    dispatchSeq := ← nat q "dispatch", endSeq := ← nat q "end",
    ending := ← str j "end", execError := ← str j "exec_error", traps := ← nat j "traps",
    insts := ← nat j "insts", wfSize := ← nat j "wf_size", numSgprs := ← nat j "num_sgprs",
    numVgprs := ← nat j "num_vgprs", accumBase := ← nat j "accum_base",
    pc := ← hexOf 64 j "pc", exec := ← hexOf 64 j "exec", vcc := ← hexOf 64 j "vcc",
    flatScratch := ← hexOf 64 j "flat_scratch", m0 := ← hexOf 32 j "m0",
    status := ← hexOf 32 j "status", mode := ← hexOf 32 j "mode",
    trapsts := ← hexOf 32 j "trapsts", ttmp := ← words "ttmp", sgpr := ← words "sgpr",
    vgpr := ← (← arr j "vgpr").mapM parseVgpr }

def FinalRegion.parse (j : Json) : Except String FinalRegion := do
  let bytes ← match j.getObjVal? "unchanged" with
    | .ok (.bool true) => pure none
    | _ => pure (some (← bytesOf j "bytes"))
  pure { name := ← str j "name", addr := ← natOfHex (← str j "addr"), bytes }

def Recording.parse (j : Json) : Except String Recording := do
  unless (← nat j "v") == 1 && (← str j "schema") == schema do
    throw s!"not an {schema} recording"
  let trace ← match ← field j "trace" with
    | .null => pure none
    | t => pure (some { instructions := ← nat t "instructions",
                        mnemonics := ← (← members (← field t "mnemonics")).mapM fun (k, v) => do
                          pure (k, ← v.getNat?) : Trace })
  pure { fixture := ← str j "fixture", corpus := ← str j "corpus",
         launch := ← Launch.parse (← field j "launch"), outcome := ← Outcome.parse (← field j "outcome"),
         waves := ← (← arr j "waves").mapM WaveRec.parse,
         memory := ← (← arr j "memory").mapM FinalRegion.parse, trace }

/-! ## Rendering -/

def Launch.render (l : Launch) : Json :=
  let c := l.config
  let k := l.code
  Json.mkObj [
    ("target", .str l.target), ("driver", .str l.driver),
    ("config", Json.mkObj [
      ("path", .str c.path), ("engine_threads", nj c.engineThreads),
      ("partition_by_xcd", .bool c.partitionByXcd), ("dispatch_threads", nj c.dispatchThreads),
      ("load_config_host_threads", .str c.loadConfigHostThreads), ("cpu_limit", .str c.cpuLimit),
      ("cu_arithmetic_flags", Json.mkObj (c.cuArithmeticFlags.toList.map fun (f, n) => (f, nj n)))]),
    ("code", Json.mkObj [
      ("artifact", .str k.artifact), ("kernel", .str k.kernel), ("load", .str k.load),
      ("load_base", .str (hexWord 16 k.loadBase)), ("kernel_object", .str (hexWord 16 k.kernelObject)),
      ("kernel_descriptor", hj k.kernelDescriptor), ("device_elf", hj k.deviceElf)]),
    ("memory", .arr (l.memory.map fun r => Json.mkObj [
      ("name", .str r.name), ("role", .str r.role), ("addr", .str (hexWord 16 r.addr)),
      ("bytes", hj r.bytes)])),
    ("dispatches", .arr (l.dispatches.map fun d => Json.mkObj [
      ("ordinal", nj d.ordinal), ("queue", .str d.queue), ("xcd", nj d.xcd),
      ("wg_id_offset", nj d.wgIdOffset), ("packet", hj d.packet)])),
    ("signal", match l.signal with
      | none => .null
      | some s => Json.mkObj [("addr", .str (hexWord 16 s.addr)), ("initial", ij s.initial),
                              ("kind", ij s.kind)]),
    ("scratch", match l.scratch with
      | none => .null
      | some s => Json.mkObj [("backing", .str (hexWord 16 s.backing)), ("size", nj s.size),
                              ("compute_tmpring_size", .str (hex32 s.computeTmpringSize))]),
    ("prime", .str l.prime)]

def Outcome.render (o : Outcome) : Json := Json.mkObj [
  ("engine", .str o.engine), ("exit_code", ij o.exitCode), ("exit_message", .str o.exitMessage),
  ("any_cu_active_after", .bool o.anyCuActiveAfter), ("signal_after", ij o.signalAfter),
  ("waves_dispatched", nj o.wavesDispatched), ("waves_halted", nj o.wavesHalted),
  ("waves_cancelled", nj o.wavesCancelled), ("waves_resident", nj o.wavesResident),
  ("traps", nj o.traps), ("exec_errors", nj o.execErrors),
  ("wgs_per_xcd", .arr (o.wgsPerXcd.map nj))]

def renderVgpr (lanes : Array (BitVec 32)) : Json := .str (hexOfBytes (bytesOfWords lanes))

def Placement.render (p : Placement) : Json := Json.mkObj [
  ("xcd", nj p.xcd), ("se", nj p.se), ("cu", nj p.cu), ("slot", nj p.slot),
  ("generation", nj p.generation), ("sgpr_base", nj p.sgprBase), ("vgpr_base", nj p.vgprBase),
  ("lds_base", nj p.ldsBase), ("lds_size", nj p.ldsSize), ("raw_dispatch_id", nj p.rawDispatchId)]

def WaveRec.render (w : WaveRec) : Json := Json.mkObj [
  ("key", Json.mkObj [("dispatch", nj w.key.dispatch), ("wg", nj w.key.wg), ("wave", nj w.key.wave)]),
  ("wg_coord", .arr (w.wgCoord.map nj)), ("placement", w.placement.render),
  ("seq", Json.mkObj [("dispatch", nj w.dispatchSeq), ("end", nj w.endSeq)]),
  ("end", .str w.ending), ("exec_error", .str w.execError), ("traps", nj w.traps),
  ("insts", nj w.insts), ("wf_size", nj w.wfSize), ("num_sgprs", nj w.numSgprs),
  ("num_vgprs", nj w.numVgprs), ("accum_base", nj w.accumBase),
  ("pc", .str (hex64 w.pc)), ("exec", .str (hex64 w.exec)), ("vcc", .str (hex64 w.vcc)),
  ("flat_scratch", .str (hex64 w.flatScratch)), ("m0", .str (hex32 w.m0)),
  ("status", .str (hex32 w.status)), ("mode", .str (hex32 w.mode)),
  ("trapsts", .str (hex32 w.trapsts)), ("ttmp", .arr (w.ttmp.map (.str ∘ hex32))),
  ("sgpr", .arr (w.sgpr.map (.str ∘ hex32))), ("vgpr", .arr (w.vgpr.map renderVgpr))]

def FinalRegion.render (r : FinalRegion) : Json :=
  match r.bytes with
  | none => Json.mkObj [("name", .str r.name), ("addr", .str (hexWord 16 r.addr)),
                        ("unchanged", .bool true)]
  | some b => Json.mkObj [("name", .str r.name), ("addr", .str (hexWord 16 r.addr)), ("bytes", hj b)]

def Recording.render (r : Recording) : Json := Json.mkObj [
  ("v", nj 1), ("schema", .str schema), ("fixture", .str r.fixture), ("corpus", .str r.corpus),
  ("launch", r.launch.render), ("outcome", r.outcome.render),
  ("waves", .arr (r.waves.map WaveRec.render)), ("memory", .arr (r.memory.map FinalRegion.render)),
  ("trace", match r.trace with
    | none => .null
    | some t => Json.mkObj [("instructions", nj t.instructions),
                            ("mnemonics", Json.mkObj (t.mnemonics.toList.map fun (m, n) => (m, nj n)))])]

/-! ## Views -/

/-- The bytes of declared region `name` before the launch. -/
def Launch.initial? (l : Launch) (name : String) : Option ByteArray :=
  (l.memory.find? (·.name == name)).map (·.bytes)

/-- The final bytes of a final region (`unchanged` resolved against the launch). -/
def Launch.finalBytes? (l : Launch) (r : FinalRegion) : Option ByteArray :=
  match r.bytes with
  | some b => some b
  | none => l.initial? r.name

/-- What a machine is given besides the launch: for every wave the recording saw, its key,
coordinates, placement and dispatch/end order (`docs/o3.md`, "Schedule"). -/
structure ScheduleEntry where
  key : WaveKey
  wgCoord : Array Nat
  placement : Placement
  dispatchSeq : Nat
  endSeq : Nat
  deriving Inhabited

def Recording.schedule (r : Recording) : Array ScheduleEntry :=
  r.waves.map fun w => { key := w.key, wgCoord := w.wgCoord, placement := w.placement,
                         dispatchSeq := w.dispatchSeq, endSeq := w.endSeq }

end RjIsaTest.O3
