-- SPDX-License-Identifier: MIT
import RjIsa.Machine.Step
import RjIsaTest.O1.MemIssue

/-!
# O2 region records: replay on the wave machine

One O2 record (`docs/machine.md`, "O2 records") is one native run of a region on a one-wave
gfx950 CU. The replay builds the machine's initial state from it and runs `RjIsa.Machine.run`
for the record's step budget:

* the wave: the record's pre-state on the seed's background (`RjIsaTest.O1.preState`) with the
  case's memory setup (`withIssue`: LDS window, scratch lane size, apertures, process id) and the
  trap handler addresses when the case has a handler;
* the memory: the recorder's address space (`regionMemSys`: the O1 memory recorder's layout,
  pre-images and injected outcomes, with the trap handler's words at TBA);
* the inputs: the recorded clock values as the clock streams, the case's counter releases, and a
  barrier that completes at every step (a one-wave workgroup).

`compareRun` compares everything the record holds: how the run ended, every step's record
(return value, run state, PC, wait counters, sleep cycles), the instructions that reached
execution (step, PC, mnemonic), the final register state and wave fields, the effects, the
backing access log, the fault reports, the memory-violation offers, the fetch,
translation-fault, execution-failure and aperture-violation counts, the touched data pages and
their final bytes, the final LDS bytes, and the cycle counter at each `S_MEMTIME` read against
the recorded value.
-/

namespace RjIsaTest.O2

open Lean RjIsa RjIsa.Mem RjIsa.Machine RjIsaTest.O1 RjIsaTest.O1.Mem

/-- The region recorder's initial bytes (`RegionModel::initial_byte`): the region at the code
PC, the trap handler at TBA, `s_nop` elsewhere on the code pages; data bytes as the O1 memory
recorder's. -/
def initialByte (seed : UInt64) (code handler : Array (BitVec 32)) (init : Array ByteRun)
    (pageBytes a : Nat) : BitVec 8 :=
  let page := a - a % pageBytes
  if codePages.contains page then
    let w := if page == kCodePc && (a - kCodePc) / 4 < code.size then code[(a - kCodePc) / 4]!.toNat
      else if page == kTba && (a - kTba) / 4 < handler.size then handler[(a - kTba) / 4]!.toNat
      else kSNop
    BitVec.ofNat 8 (w >>> (8 * (a % 4)))
  else RjIsaTest.O1.Mem.initialByte seed #[] init pageBytes a

/-- The case's memory as the region recorder builds it. -/
def regionMemSys (seed : UInt64) (code handler : Array (BitVec 32)) (m : MemSetup) : MemSys :=
  let pb := m.layout.pageBytes
  { vm := { layout := { runs := m.layout.runs.toList.map fun r => ⟨r.base, r.pages, permOf r.perm⟩,
                        pageBytes := pb, codePages }
            mem := { init := initialByte seed code handler m.init pb }
            script := fun n => match m.script.find? (·.1 == n) with
              | some (_, "unavailable") => .unavailable
              | some _ => .faulted
              | none => .complete }
    lds := (ldsInitial seed m.layout.ldsBytes m.ldsInit).data.map fun b => BitVec.ofNat 8 b.toNat
    vmid := m.layout.vmid }

def counterOf : String → Except String WaitCounterType
  | "vmcnt" => .ok .vmcnt | "lgkmcnt" => .ok .lgkmcnt | "expcnt" => .ok .expcnt
  | "vscnt" => .ok .vscnt | s => .error s!"counter {s}"

/-- The recorded clock values. -/
def clocksOf (j : Json) : Except String (List (BitVec 64) × List (BitVec 64)) := do
  let env ← j.getObjVal? "env"
  let hexs (k : String) : Except String (List (BitVec 64)) := do
    (← (← env.getObjVal? k).getArr?).toList.mapM fun v => do hexBV 64 (← v.getStr?)
  pure (← hexs "shader_cycles", ← hexs "realtime")

/-- The machine's inputs for a record. -/
def inputsOf (j : Json) : Except String Inputs := do
  let (cycles, rt) ← clocksOf j
  let rels ← (← (← j.getObjVal? "releases").getArr?).toList.mapM fun e => do
    pure (← (← e.getObjVal? "step").getNat?, ← counterOf (← (← e.getObjVal? "counter").getStr?))
  pure { env := Env.replay cycles rt [] [],
         releases := fun n => (rels.filter (·.1 == n)).map (·.2) }

def wordsOf (j : Json) (k : String) : Except String (Array (BitVec 32)) := do
  (← j.getObjValAs? (Array String) k).mapM (hexBV 32)

def runName' : Issue.StepRun → String
  | .state r => runName r
  | .cancelled => "cancelled"

def stepJson (r : StepRec) : Json :=
  Json.mkObj [("ret", .bool r.ret), ("run", .str (runName' r.run)), ("pc", .str (hex64 r.pc)),
    ("wait", toJson ((counters r.wait).toList.map (·.toNat))), ("sleep", toJson r.sleep.toNat)]

def executedJson (e : Nat × BitVec 64 × String) : Json :=
  .arr #[toJson e.1, .str (hex64 e.2.1), .str e.2.2]

def memviolJson (e : Nat × Bool × Nat) : Json :=
  Json.mkObj [("addr", hexStr 16 e.1), ("is_write", .bool e.2.1), ("issue_pc", hexStr 16 e.2.2)]

def faultJson (e : Nat × AccessKind) : Json :=
  Json.mkObj [("addr", hexStr 16 e.1), ("kind", .str e.2.name)]

/-- How a run ended, in the record's terms. -/
def runEndName : RunEnd → String
  | .status .halted => "halted"
  | .status (.cancelled _) => "cancelled"
  | .status .live => "live"
  | .status (.gap _) => "gap"
  | .budget => "budget"
  | .idle => "idle"

/-- First difference between two JSON arrays, element by element. -/
def compareArr (what : String) (want got : Array Json) : Option String :=
  if want.size != got.size then
    some s!"{what}: want {want.size} got {got.size} (first want {(want[0]?.map (·.compress))}, got {(got[0]?.map (·.compress))})"
  else
    (want.zip got).zipIdx.findSome? fun ((w, g), i) =>
      if jeq w g then none else some s!"{what}[{i}]: want {w.compress} got {g.compress}"

/-- The record's region outcome class for the counts: how the run ended, refined by what it
exercised. -/
def outcomeOf (j : Json) : String :=
  (j.getObjValAs? String "outcome").toOption.getD "?"

variable {c : WaveConfig}

/-- The effects of a run in record form. -/
def effectsOf (st : State c) (e : RunEnd) (recs : Array StepRec) : List (String × Json) :=
  let o := st.slot.obs
  [("result", .str "ok"), ("exec_error", .str (execErrorName st.slot.wave.execError)),
   ("halted", .bool (match e with | .status .halted => true | _ => false)),
   ("cancelled", .bool st.slot.cancelled), ("slot_released", .bool false),
   ("trap_entries", toJson o.trapEntries),
   ("sendmsg", toJson (o.sendmsg.toList.map fun (m, m0) =>
      [hex32 (BitVec.ofNat 32 m), hex32 (BitVec.ofNat 32 m0)])),
   ("alu_exceptions", toJson (o.aluExceptions.toList.map fun e => hex32 (BitVec.ofNat 32 e))),
   ("isa_diagnostics", toJson (0 : Nat)),
   ("step", .bool ((recs.back?.map (·.ret)).getD false)),
   ("load_mismatch", .str "")]

/-- Compare a finished run with the record (module docstring); `none` when they agree. -/
def compareRun (r : Rec) (j : Json) (setup : MemSetup) (post : WaveState c) (st : State c)
    (e : RunEnd) (recs : Array StepRec) : Except String (Option String) := do
  let arr (k : String) : Except String (Array Json) := do (← j.getObjVal? k).getArr?
  let nat (k : String) : Except String Nat := do (← j.getObjVal? k).getNat?
  let want ← j.getObjValAs? String "outcome"
  if want != runEndName e then return some s!"outcome: want {want} got {runEndName e}"
  if let some d := compareArr "steps" (← arr "steps") (recs.map stepJson) then return some d
  if let some d := compareArr "executed" (← arr "executed") (st.slot.obs.executed.map executedJson) then
    return some d
  let cmp : Comparator := { exactModes := #[0, 1, 2, 3, 7], nanModes := #[] }
  if let some d := compareStates cmp noNanAllowance r [] post st.slot.wave then
    return some s!"state: {d}"
  let fx ← j.getObjVal? "effects"
  for (k, v) in effectsOf st e recs do
    let w := fx.getObjValD k
    if !jeq w v then return some s!"effects.{k}: want {w.compress} got {v.compress}"
  let ms := st.cu.mem
  let wantAcc ← (← arr "accesses").mapM (parseFields accessFields)
  if let some d := compareRows "accesses" wantAcc (ms.vm.log.map accessVals)
      (compareFields accessFields .exact) then return some d
  if let some d := compareArr "faults" (← arr "faults") (ms.vm.faults.map faultJson) then return some d
  if let some d := compareArr "memviol" (← arr "memviol") (st.slot.obs.memviol.map memviolJson) then
    return some d
  for (k, w, g) in [("fetches", ← nat "fetches", ms.vm.fetches),
      ("translation_faults", ← nat "translation_faults", ms.vm.translationFaults),
      ("execution_failures", ← nat "execution_failures", st.slot.obs.executionFailures),
      ("aperture_violations", ← nat "aperture_violations", 0)] do
    if w != g then return some s!"{k}: want {w} got {g}"
  let wantTouched ← (← arr "pages_touched").mapM fun x => do hexPrefixed 16 (← x.getStr?)
  let touched := ms.vm.pages.qsort (· < ·)
  if wantTouched != touched then
    return some s!"pages_touched: want {wantTouched} got {touched}"
  let wantPages ← (← arr "pages").mapM (parseRun "addr" 16)
  unless runsEq (pageRuns r.seed setup ms.vm touched) wantPages do return some "pages: final bytes differ"
  let ldsPre := ldsInitial r.seed setup.layout.ldsBytes setup.ldsInit
  let ldsPost : ByteArray := ⟨ms.lds.map (·.toNat.toUInt8)⟩
  unless runsEq (diffRuns 0 ldsPre ldsPost) (← (← arr "lds").mapM (parseRun "off" 8)) do
    return some "lds: final bytes differ"
  let (cycles, rt) ← clocksOf j
  if st.slot.obs.cycleReads.toList != cycles.map (·.toNat) then
    return some s!"shader_cycles: recorded {cycles.map (·.toNat)}, machine cycle counter {st.slot.obs.cycleReads}"
  if st.cu.cursor.shaderCycles != cycles.length || st.cu.cursor.realtime != rt.length then
    return some "clock reads: the machine read a different number of clock values"
  return none

/-- The verdict of one record: the machine's run compared with it. -/
def verdictOf (table : Nat → Option Exec.Cdna4.Form) (j : Json) : Except String Verdict := do
  let r ← Rec.parse j
  let vc ← configOf r
  let c := vc.1
  let r := { r with json := j.setObjVal! "env" (Json.mkObj []) }
  let (pre, post) ← roundTrip c r
  let setup ← MemSetup.parse (← j.getObjVal? "mem")
  let pre := withIssue pre setup
  let post := withIssue post setup
  let ms := regionMemSys r.seed (← wordsOf j "words") (← wordsOf j "handler") setup
  let inp ← inputsOf j
  let budget ← (← j.getObjVal? "budget").getNat?
  let (st, e, recs) := Machine.run table inp budget { slot := { wave := pre }, cu := { mem := ms } } #[]
  match e with
  | .status (.gap g) => pure (.gap g.reason)
  | _ =>
    match ← compareRun r j setup post st e recs with
    | some d => pure (.fail d)
    | none => pure .pass

end RjIsaTest.O2
