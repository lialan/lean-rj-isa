-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.Cdna5State
import RjIsaTest.O1.Cdna5MemCompare
import RjIsaTest.O1.MemIssue

/-!
# cdna5 O2 region records: parsing and the register round trip

A gfx1250 region record (`oracle/region/rec/cdna5/README.md`) is the gfx950 region record
(`RjIsaTest.O2.Replay`) with:

* `"arch":"cdna5"`, the cdna5 register shapes and the ALU misc keys (`RjIsaTest.O1.Cdna5`:
  32-lane VGPRs v0..v1023, the frame extensions, the debugger keys and `setreg_msb_hazard`);
* releases over the twelve counter names (`counterOf`);
* step records with `hazard` (the setreg latch) and `mode` (MODE, the VGPR-MSB banks in
  bits 19:12) after the gfx950 keys (`StepRec5`);
* an `env` with no clock values (no gfx1250 instruction reads a clock through the wave);
* for a case with a cluster, `cluster {rank, size, deliver}` and
  `multicast {targets_calls, submits, deliveries, held_at_end}` (`Multicast`).

`parse` checks the shape (exact key sets), the wave configuration (`Cdna5.configOf`: the
recorded arithmetic flags), the register round trip (`Cdna5.roundTrip`: pre side, post side,
full-state diff, execution error), the memory setup, the steps (every step record renders back),
the releases, the cluster and the multicast section, and returns the parsed record with its
pre/post states, the pre-state carrying the memory setup and cluster placement (`withCase`).
Nothing here depends on the machine.
-/

namespace RjIsaTest.O2.Cdna5

open Lean RjIsa RjIsaTest.O1 RjIsaTest.O1.Mem

/-- Top-level keys of a cdna5 region record (`record_json`, `oracle/region/rec/cdna5/main.cpp`);
`cluster` and `multicast` only on a case with a cluster. -/
def recordKeys (cluster : Bool) : List String :=
  ["v", "arch", "corpus", "class", "mnemonic", "region", "index", "seed", "control", "boundary",
   "mode", "trap_handler", "cfg", "flags", "words", "handler", "budget", "releases", "decode",
   "decl", "pre", "post", "diff", "effects", "mem", "outcome", "steps", "executed", "env",
   "accesses", "faults", "memviol", "fetches", "translation_faults", "execution_failures",
   "aperture_violations", "pages_touched", "pages", "lds"] ++
  (if cluster then ["cluster", "multicast"] else [])

def effectsKeys : List String :=
  ["result", "exec_error", "detail", "halted", "cancelled", "slot_released", "trap_entries",
   "sendmsg", "alu_exceptions", "isa_diagnostics", "step", "load_mismatch"]
def stepKeys : List String := ["ret", "run", "pc", "wait", "sleep", "hazard", "mode"]
def clusterKeys : List String := ["rank", "size", "deliver"]
def multicastKeys : List String := ["targets_calls", "submits", "deliveries", "held_at_end"]
def targetsCallKeys : List String := ["dispatch_id", "wg_id", "mask", "returned"]
def deliveryKeys : List String := ["step", "delivered", "bytes_written"]
/-- The recorded outcomes (`RunResult::outcome`). -/
def outcomes : List String := ["halted", "cancelled", "idle", "budget"]

/-- A release's counter (`regionrec5::counter_of`, `oracle/region/rec/cdna5/harness.cpp`). -/
def counterOf : String → Except String WaitCounterType
  | "vmcnt" => .ok .vmcnt | "lgkmcnt" => .ok .lgkmcnt | "expcnt" => .ok .expcnt
  | "vscnt" => .ok .vscnt | "loadcnt" => .ok .loadcnt | "storecnt" => .ok .storecnt
  | "dscnt" => .ok .dscnt | "kmcnt" => .ok .kmcnt | "tensorcnt" => .ok .tensorcnt
  | "asynccnt" => .ok .asynccnt | "samplecnt" => .ok .samplecnt | "bvhcnt" => .ok .bvhcnt
  | s => .error s!"counter {s}"

/-- One step record (`StepInfo`): `step()`'s return value, the run state after it, the PC, the
ten wait counters (record order), the sleep cycles, the setreg latch and MODE. -/
structure StepRec5 where
  ret : Bool
  run : String
  pc : BitVec 64
  wait : Array Nat
  sleep : Nat
  hazard : Bool
  mode : BitVec 32
  deriving BEq, Repr

def StepRec5.toJson (r : StepRec5) : Json :=
  Json.mkObj [("ret", .bool r.ret), ("run", .str r.run), ("pc", .str (hex64 r.pc)),
    ("wait", Lean.toJson r.wait.toList), ("sleep", Lean.toJson r.sleep),
    ("hazard", .bool r.hazard), ("mode", .str (hex32 r.mode))]

def StepRec5.parse (j : Json) : Except String StepRec5 := do
  unless Cdna5.Mem.sameKeys (← objKeys j) stepKeys do throw s!"step keys {← objKeys j}"
  let wait ← j.getObjValAs? (Array Nat) "wait"
  unless wait.size == 10 do throw s!"step wait counters: {wait.size}"
  let r : StepRec5 := {
    ret := ← j.getObjValAs? Bool "ret", run := ← j.getObjValAs? String "run",
    pc := ← hexBV 64 (← j.getObjValAs? String "pc"), wait,
    sleep := ← j.getObjValAs? Nat "sleep", hazard := ← j.getObjValAs? Bool "hazard",
    mode := ← hexBV 32 (← j.getObjValAs? String "mode") }
  unless jeq r.toJson j do throw s!"step record does not render back: {j.compress}"
  pure r

/-- The case's cluster placement and the steps before which held multicast transactions are
delivered. -/
structure Cluster where
  rank : Nat
  size : Nat
  deliver : Array Nat
  deriving BEq, Repr

/-- A multicast delivery (`Multicast::Delivery`). -/
structure Delivery where
  step : Nat
  delivered : Nat
  bytesWritten : Nat
  deriving BEq, Repr

/-- The recorded multicast witness: the `lds_targets` calls (dispatch, workgroup, mask, targets
returned), the transactions handed to the engine (the O1 memory record's submission keys), the
deliveries and the transactions still held when the run stopped. -/
structure Multicast where
  targetsCalls : Array (Nat × Nat × Nat × Nat)
  submits : Array Json
  deliveries : Array Delivery
  heldAtEnd : Nat

def Cluster.parse (j : Json) : Except String Cluster := do
  unless Cdna5.Mem.sameKeys (← objKeys j) clusterKeys do throw s!"cluster keys {← objKeys j}"
  pure { rank := ← j.getObjValAs? Nat "rank", size := ← j.getObjValAs? Nat "size",
         deliver := ← j.getObjValAs? (Array Nat) "deliver" }

def Multicast.parse (j : Json) : Except String Multicast := do
  unless Cdna5.Mem.sameKeys (← objKeys j) multicastKeys do throw s!"multicast keys {← objKeys j}"
  let calls ← (← j.getObjValAs? (Array Json) "targets_calls").mapM fun c => do
    unless Cdna5.Mem.sameKeys (← objKeys c) targetsCallKeys do throw "targets_calls keys"
    pure (← c.getObjValAs? Nat "dispatch_id", ← c.getObjValAs? Nat "wg_id",
          (← hexBV 32 (← c.getObjValAs? String "mask")).toNat, ← c.getObjValAs? Nat "returned")
  let submits ← j.getObjValAs? (Array Json) "submits"
  for s in submits do
    unless Cdna5.Mem.sameKeys (← objKeys s) Cdna5.Mem.submitKeys do
      throw s!"multicast.submits keys {← objKeys s}"
  let deliveries ← (← j.getObjValAs? (Array Json) "deliveries").mapM fun d => do
    unless Cdna5.Mem.sameKeys (← objKeys d) deliveryKeys do throw "deliveries keys"
    pure { step := ← d.getObjValAs? Nat "step", delivered := ← d.getObjValAs? Nat "delivered",
           bytesWritten := ← d.getObjValAs? Nat "bytes_written" : Delivery }
  pure { targetsCalls := calls, submits, deliveries, heldAtEnd := ← j.getObjValAs? Nat "held_at_end" }

/-- The machine inputs a record fixes: counter releases before a step, multicast deliveries
before a step. -/
def releasesOf (j : Json) : Except String (List (Nat × WaitCounterType)) := do
  (← j.getObjValAs? (Array Json) "releases").toList.mapM fun e => do
    unless Cdna5.Mem.sameKeys (← objKeys e) ["step", "counter"] do throw "release keys"
    pure (← e.getObjValAs? Nat "step", ← counterOf (← e.getObjValAs? String "counter"))

/-- `env` carries no clock values. -/
def checkEnv (j : Json) : Except String Unit := do
  let env ← j.getObjVal? "env"
  unless jeq env (Json.mkObj [("shader_cycles", Json.arr #[]), ("realtime", Json.arr #[])]) do
    throw s!"env carries clock values: {env.compress}"

variable {c : WaveConfig}

/-- The case's memory setup (`withIssue`: LDS window, scratch lane size, apertures, process id
`kVmid`, `oracle/region/rec/cdna5/harness.cpp`) and cluster placement in a wave state. -/
def withCase (s : WaveState c) (m : MemSetup) (cl : Option Cluster) : WaveState c :=
  let s := withIssue s m
  match cl with
  | some k => { s with ident := s.ident.setClusterInfo (BitVec.ofNat 32 k.rank)
                                                         (BitVec.ofNat 32 k.size) }
  | none => s

/-- A parsed cdna5 region record. -/
structure Parsed (c : WaveConfig) where
  record : Rec
  region : String
  outcome : String
  pre : WaveState c
  post : WaveState c
  setup : MemSetup
  words : Array (BitVec 32)
  handler : Array (BitVec 32)
  budget : Nat
  releases : List (Nat × WaitCounterType)
  cluster : Option Cluster
  multicast : Option Multicast
  steps : Array StepRec5

/-- Parse and round-trip one record (module docstring). -/
def parse (j : Json) : Except String (Σ c : WaveConfig, Parsed c) := do
  let cl? := (j.getObjVal? "cluster").toOption
  unless Cdna5.Mem.sameKeys (← objKeys j) (recordKeys cl?.isSome) do
    throw s!"record keys {← objKeys j}"
  unless (← j.getObjValAs? String "arch") == "cdna5" do throw "not a cdna5 record"
  unless (← j.getObjValAs? String "boundary") == "region" do throw "boundary is not region"
  let outcome ← j.getObjValAs? String "outcome"
  unless outcomes.contains outcome do throw s!"outcome {outcome}"
  unless Cdna5.Mem.sameKeys (← objKeys (← j.getObjVal? "effects")) effectsKeys do
    throw "effects keys"
  unless (← (← j.getObjVal? "effects").getObjValAs? String "load_mismatch") == "" do
    throw "the recorder's pre-state load mismatched"
  checkEnv j
  let r ← Rec.parse j
  let vc ← Cdna5.configOf r
  let c := vc.1
  -- `cuOf` reads clock values from `env`; a cdna5 region record has none.
  let r := { r with json := j.setObjVal! "env" (Json.mkObj []) }
  let (pre, post) ← Cdna5.roundTrip c r
  let setup ← MemSetup.parse (← j.getObjVal? "mem")
  let cluster ← cl?.mapM Cluster.parse
  let multicast ← (j.getObjVal? "multicast").toOption.mapM Multicast.parse
  let steps ← (← j.getObjValAs? (Array Json) "steps").mapM StepRec5.parse
  let words ← (← j.getObjValAs? (Array String) "words").mapM (hexBV 32)
  let handler ← (← j.getObjValAs? (Array String) "handler").mapM (hexBV 32)
  pure ⟨c, { record := r, region := ← j.getObjValAs? String "region", outcome,
             pre := withCase pre setup cluster, post := withCase post setup cluster, setup,
             words, handler, budget := ← j.getObjValAs? Nat "budget",
             releases := ← releasesOf j, cluster, multicast, steps }⟩

#guard (recordKeys false).length == 39 && (recordKeys true).length == 41
#guard ["vmcnt", "loadcnt", "lgkmcnt", "expcnt", "vscnt", "storecnt", "dscnt", "kmcnt",
  "tensorcnt", "asynccnt", "samplecnt", "bvhcnt"].all fun n => (counterOf n).toOption.isSome

end RjIsaTest.O2.Cdna5
