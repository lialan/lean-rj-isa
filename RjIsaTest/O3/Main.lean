-- SPDX-License-Identifier: MIT
import RjIsaTest.O3.Compare
import RjIsaTest.O3.Run

/-!
`isatest_o3`: the O3 kernel-level test driver (`docs/o3.md`).

For the decompressed recordings given (`NAME.json` is manifest recording `NAME.json.gz`):

1. identity: every recording's corpus identity is the manifest's, its fixture is the manifest's
   fixture for that file, and every manifest recording is given;
2. reader: the recording parses, and renders back to the same JSON (round trip);
3. wave state: every recorded wave becomes a `WaveState` of the recorded configuration (which
   validates and has the recorded arithmetic flags) and comes back unchanged through
   `WaveRec.ofWaveState`, the helper a machine uses to report its waves;
4. comparator: the recording compared with itself has no mismatch, and each injected difference
   (one wave member, a missing, extra or repeated wave, an outcome member, a memory byte, a
   missing region) gives exactly one mismatch, at the injected place;
5. relational: every relational fixture has its reference's launch inputs and compares equal to
   it under the relational rules, and an injected difference is detected there too;
6. machine: `machine` (`RjIsaTest.O3.Run`) runs every fixture, one task per recording in
   parallel: `pass`, `fail` or `not-runnable` (printed with the machine's reason), reported in the
   order given.

Exit status 1 on any failure of 1-5 or a `fail` in 6; with `--require-runnable` also when a
fixture is `not-runnable`, except a fixture named by `--unsupported FIXTURE`, which must be
`not-runnable`. `--replay` runs the replay machine instead (every fixture must pass).

Usage: isatest_o3 --manifest FILE --fixtures FILE --comparator FILE [--results FILE]
  [--require-runnable] [--unsupported FIXTURE]... [--replay] RECORDING.json...
-/

open Lean RjIsaTest.O3

structure ManifestEntry where
  fixture : String
  path : String

structure Manifest where
  corpusIdentity : String
  resultsIdentity : String
  recordings : Array ManifestEntry

def Manifest.parse (j : Json) : Except String Manifest := do
  unless (← str j "schema") == "lean-rj-isa/o3-manifest/v1" do throw "not an O3 manifest"
  pure { corpusIdentity := ← str j "corpus_identity", resultsIdentity := ← str j "results_identity",
         recordings := ← (← arr j "recordings").mapM fun r => do
           pure { fixture := ← str r "fixture", path := ← str r "path" : ManifestEntry } }

structure FixtureInfo where
  id : String
  kind : String
  reference : Option String

/-- The recorded fixtures of `o3_fixtures.json` and their determinism. -/
def fixturesParse (j : Json) : Except String (Array FixtureInfo) := do
  let fs ← arr j "fixtures"
  let mut out := #[]
  for f in fs do
    if (← str f "status") == "recorded" then
      let d ← field f "determinism"
      let kind ← str d "kind"
      let reference ← if kind == "relational" then some <$> str d "reference" else pure none
      out := out.push { id := ← str f "id", kind, reference }
  return out

def has (s tok : String) : Bool := (s.splitOn tok).length > 1

/-! ## Injected differences -/

def flipW (w : BitVec 32) : BitVec 32 := w ^^^ 1

def mutWave (r : Result) (i : Nat) (f : WaveRec → WaveRec) : Result :=
  { r with waves := r.waves.modify i f }

/-- `(name, token the single mismatch must mention, mutated result)`. -/
def injections (rec : Recording) : Array (String × String × Result) := Id.run do
  let r := rec.result
  let i := rec.waves.size / 2
  let some w := rec.waves[i]? | return #[]
  let mut out : Array (String × String × Result) := #[
    ("vgpr lane", "vgpr", mutWave r i fun w =>
      { w with vgpr := w.vgpr.modify 0 fun ls => ls.modify (ls.size - 1) flipW }),
    ("sgpr", "sgpr", mutWave r i fun w => { w with sgpr := w.sgpr.modify 0 (· + 1) }),
    ("ttmp", "ttmp", mutWave r i fun w => { w with ttmp := w.ttmp.modify 15 flipW }),
    ("pc", "pc", mutWave r i fun w => { w with pc := w.pc + 4 }),
    ("exec", "exec", mutWave r i fun w => { w with exec := w.exec ^^^ (1 <<< 63) }),
    ("vcc", "vcc", mutWave r i fun w => { w with vcc := w.vcc ^^^ 1 }),
    ("flat_scratch", "flat_scratch", mutWave r i fun w => { w with flatScratch := w.flatScratch ^^^ 4096 }),
    ("m0", "m0", mutWave r i fun w => { w with m0 := w.m0 + 1 }),
    ("scc", "status", mutWave r i fun w => { w with status := w.status ^^^ 1 }),
    ("mode", "mode", mutWave r i fun w => { w with mode := w.mode ^^^ 1 }),
    ("trapsts", "trapsts", mutWave r i fun w => { w with trapsts := w.trapsts ^^^ 1 }),
    ("exec error", "exec_error", mutWave r i fun w => { w with execError := "illegalInstruction" }),
    ("end", "end", mutWave r i fun w =>
      { w with ending := if w.ending == "halted" then "cancelled" else "halted" }),
    ("traps", "traps", mutWave r i fun w => { w with traps := w.traps + 1 }),
    ("wg_coord", "wg_coord", mutWave r i fun w => { w with wgCoord := w.wgCoord.modify 0 (· + 1) }),
    ("missing wave", "missing", { r with waves := r.waves.pop }),
    ("extra wave", "unexpected",
      { r with waves := r.waves.push { w with key := { w.key with wave := w.key.wave + 1000 } } }),
    ("repeated wave", "twice", { r with waves := r.waves.push w }),
    ("engine", "engine", { r with outcome := { r.outcome with engine := "timeout" } }),
    ("signal", "signal_after", { r with outcome := { r.outcome with signalAfter := r.outcome.signalAfter + 1 } }),
    ("halted count", "waves_halted",
      { r with outcome := { r.outcome with wavesHalted := r.outcome.wavesHalted + 1 } })]
  if let some m := rec.memory[0]? then
    if let some b := rec.launch.finalBytes? m then
      if b.size > 0 then
        let flipped := b.set! (b.size - 1) (b.get! (b.size - 1) ^^^ 1)
        out := out.push ("memory byte", s!"memory {m.name}",
          { r with memory := r.memory.modify 0 fun m => { m with bytes := some flipped } })
    out := out.push ("missing region", "not returned", { r with memory := r.memory.extract 1 })
  return out

/-! ## Driver -/

structure Tally where
  recordings : Nat := 0
  roundTripOk : Nat := 0
  waves : Nat := 0
  waveStateOk : Nat := 0
  selfOk : Nat := 0
  injections : Nat := 0
  detected : Nat := 0
  relational : Nat := 0
  relationalOk : Nat := 0
  verdicts : Std.HashMap String Nat := {}
  perFixture : Array (String × String) := #[]
  notRunnable : Array (String × String) := #[]
  failures : Array String := #[]
  failed : Nat := 0

def Tally.fail (t : Tally) (msg : String) : Tally :=
  { t with failed := t.failed + 1,
           failures := if t.failures.size < 40 then t.failures.push msg else t.failures }

def bump (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat :=
  m.insert k (m.getD k 0 + 1)

def baseName (p : String) : String := (p.splitOn "/").getLast!

/-- The recorded configuration of a wave (gfx950 wave64, the CUs' arithmetic flags). The SGPR
block is the launch device's `sgprs_per_wf` (`deviceOf`, as the machine run), which the
recorded placement must agree with (`sgpr_base` is the slot times the block). -/
def configOf (rec : Recording) (w : WaveRec) : Except String RjIsa.WaveConfig := do
  let some (f, _) := rec.launch.config.cuArithmeticFlags[0]?
    | throw "no CU arithmetic flags"
  unless rec.launch.config.cuArithmeticFlags.size == 1 do throw "CUs with different flags"
  let flags ← bvOfHex 64 f
  let dev ← deviceOf rec.launch
  unless w.placement.sgprBase == w.placement.slot * dev.sgprsPerWf do
    throw s!"sgpr_base {w.placement.sgprBase} is not slot {w.placement.slot} times \
      sgprs_per_wf {dev.sgprsPerWf}"
  let c : RjIsa.WaveConfig := {
    arch := .gfx950, waveSize := .w64, numSgprs := w.numSgprs, numVgprs := w.numVgprs,
    accumOffset := w.accumBase,
    semantics := ← RjIsaTest.O1.semanticsOf ((flags.toNat >>> 16) % 8),
    hostFlags := flags.setWidth 16, sgprsPerWf := some dev.sgprsPerWf }
  let _ ← c.validate
  unless c.arithmeticFlags == flags do
    throw s!"arithmetic flags {hex64 c.arithmeticFlags} != recorded {f}"
  unless w.wfSize == c.lanes do throw s!"wave size {w.wfSize}"
  return c

def checkWaveStates (t : Tally) (rec : Recording) : Tally := Id.run do
  let mut t := t
  for (w, e) in rec.waves.zip rec.schedule do
    t := { t with waves := t.waves + 1 }
    match configOf rec w >>= fun c => (WaveRec.toWaveState c w).map fun s =>
        WaveRec.ofWaveState e s w.ending w.traps w.insts with
    | .error e => t := t.fail s!"{rec.fixture} wave {w.key}: {e}"
    | .ok w' =>
      if w'.render.compress == w.render.compress then t := { t with waveStateOk := t.waveStateOk + 1 }
      else t := t.fail s!"{rec.fixture} wave {w.key}: WaveState round trip differs"
  return t

def checkComparator (t : Tally) (cmp : Comparator) (rec : Recording) : Tally := Id.run do
  let mut t := t
  let d := compareMachine cmp rec rec.result
  let d' := compareRelational cmp rec rec
  if d.count == 0 && d'.count == 0 then t := { t with selfOk := t.selfOk + 1 }
  else t := t.fail s!"{rec.fixture}: self-comparison reports {d.count + d'.count} mismatches: {d.shown ++ d'.shown}"
  let inj := injections rec
  if inj.size < 20 then t := t.fail s!"{rec.fixture}: only {inj.size} injections"
  for (name, tok, r) in inj do
    t := { t with injections := t.injections + 1 }
    let d := compareMachine cmp rec r
    if d.count == 1 && d.shown.all (has · tok) then t := { t with detected := t.detected + 1 }
    else t := t.fail s!"{rec.fixture}: injected {name}: {d.count} mismatches {d.shown}"
  return t

def checkRelational (t : Tally) (cmp : Comparator) (ref rec : Recording) : Tally := Id.run do
  let mut t := { t with relational := t.relational + 1 }
  let inputs := launchInputDiffs ref.launch rec.launch
  unless inputs.isEmpty do
    return t.fail s!"{rec.fixture}: launch inputs differ from {ref.fixture}: {inputs}"
  let d := compareRelational cmp ref rec
  if d.count != 0 then
    return t.fail s!"{rec.fixture} vs {ref.fixture}: {d.count} mismatches {d.shown}"
  -- The relational rules see a moved wave and a changed output byte.
  let i := rec.waves.size / 2
  let moved := { rec with waves := rec.waves.modify i fun w =>
    { w with placement := { w.placement with cu := w.placement.cu + 1 } } }
  let dm := compareRelational cmp ref moved
  unless dm.count == 1 && dm.shown.all (has · "placement") do
    return t.fail s!"{rec.fixture}: relational rules miss a moved wave: {dm.shown}"
  return { t with relationalOk := t.relationalOk + 1 }

def runMachine (t : Tally) (m : Machine) (cmp : Comparator) (rec : Recording) (run : Run) : Tally :=
  let (v, t) := match run with
    | .notRunnable why => ("not-runnable", { t with notRunnable := t.notRunnable.push (rec.fixture, why) })
    | .ran r =>
      let d := compareMachine cmp rec r
      if d.count == 0 then ("pass", t)
      else ("fail", t.fail s!"{rec.fixture}: machine {m.name}: {d.count} mismatches {d.shown}")
  { t with verdicts := bump t.verdicts v, perFixture := t.perFixture.push (rec.fixture, v) }

def main (args : List String) : IO UInt32 := do
  let requireRunnable := args.contains "--require-runnable"
  let replay := args.contains "--replay"
  let args := args.filter fun a => a != "--require-runnable" && a != "--replay"
  let rec unsupportedOf : List String → Array String × List String
    | "--unsupported" :: v :: rest => let (u, r) := unsupportedOf rest; (u.push v, r)
    | x :: rest => let (u, r) := unsupportedOf rest; (u, x :: r)
    | [] => (#[], [])
  let (unsupported, args) := unsupportedOf args
  let rec parse (as : List String) (m f c o : Option String) (fs : Array String) :
      Option String × Option String × Option String × Option String × Array String :=
    match as with
    | "--manifest" :: v :: rest => parse rest (some v) f c o fs
    | "--fixtures" :: v :: rest => parse rest m (some v) c o fs
    | "--comparator" :: v :: rest => parse rest m f (some v) o fs
    | "--results" :: v :: rest => parse rest m f c (some v) fs
    | x :: rest => parse rest m f c o (fs.push x)
    | [] => (m, f, c, o, fs)
  let (some mPath, some fPath, some cPath, out, files) := parse args none none none none #[]
    | IO.eprintln "usage: isatest_o3 --manifest FILE --fixtures FILE --comparator FILE [--results FILE] [--require-runnable] [--unsupported FIXTURE]... [--replay] RECORDING.json..."
      return 2
  let readJson (p : String) : IO Json := do IO.ofExcept (Json.parse (← IO.FS.readFile p))
  let man ← IO.ofExcept (Manifest.parse (← readJson mPath))
  let fixtures ← IO.ofExcept (fixturesParse (← readJson fPath))
  let cmp ← IO.ofExcept (Comparator.parse (← readJson cPath))
  let mut t : Tally := {}
  let mut recs : Array Recording := #[]
  let mut seen : Array String := #[]
  for f in files do
    let name := baseName f ++ ".gz"
    let some e := man.recordings.find? (·.path == name)
      | t := t.fail s!"{f}: {name} is not a manifest recording"
        continue
    seen := seen.push name
    t := { t with recordings := t.recordings + 1 }
    match Json.parse (← IO.FS.readFile f) with
    | .error err => t := t.fail s!"{name}: bad JSON: {err}"
    | .ok j =>
      match Recording.parse j with
      | .error err => t := t.fail s!"{name}: unparsable recording: {err}"
      | .ok rec =>
        if rec.corpus != man.corpusIdentity then
          t := t.fail s!"{name}: corpus identity {rec.corpus} != manifest {man.corpusIdentity}"
          continue
        if rec.fixture != e.fixture then
          t := t.fail s!"{name}: fixture {rec.fixture}, manifest says {e.fixture}"
          continue
        if rec.render.compress == j.compress then t := { t with roundTripOk := t.roundTripOk + 1 }
        else t := t.fail s!"{name}: render (parse j) differs from j"
        recs := recs.push rec
  for e in man.recordings do
    unless seen.contains e.path do t := t.fail s!"manifest recording {e.path} not given"
  for rec in recs do
    t := checkWaveStates t rec
    t := checkComparator t cmp rec
  for fx in fixtures do
    if let some refId := fx.reference then
      match recs.find? (·.fixture == fx.id), recs.find? (·.fixture == refId) with
      | some rec, some ref => t := checkRelational t cmp ref rec
      | _, _ => t := t.fail s!"{fx.id}: relational pair with {refId} not given"
  let m := if replay then replayMachine recs else machine
  -- The fixtures run in parallel, one dedicated thread each; the verdicts are taken in order.
  let runs := recs.map fun rec => (rec, Task.spawn (prio := .dedicated) fun _ => m.run rec.input)
  for (rec, run) in runs do t := runMachine t m cmp rec run.get
  for u in unsupported do
    unless t.notRunnable.any (·.1 == u) do
      t := t.fail s!"{u}: listed as unsupported but not a not-runnable fixture"
  let verdicts := t.verdicts.toList.toArray.qsort (fun a b => a.1 < b.1)
  IO.println s!"isatest_o3: {t.recordings} recordings, round trip ok {t.roundTripOk}; waves {t.waves}, WaveState round trip ok {t.waveStateOk}; self-compare ok {t.selfOk}; injected differences detected {t.detected}/{t.injections}; relational ok {t.relationalOk}/{t.relational}; machine {m.name}: {verdicts.toList}; failures {t.failed}"
  for msg in t.failures do IO.println s!"  {msg}"
  for (f, why) in t.notRunnable do IO.println s!"  not-runnable {f}: {why}"
  if let some o := out then
    let j := Json.mkObj [
      ("results_identity", .str man.resultsIdentity),
      ("corpus_identity", .str man.corpusIdentity),
      ("machine", .str m.name),
      ("recordings", toJson t.recordings), ("round_trip_ok", toJson t.roundTripOk),
      ("waves", toJson t.waves), ("wave_state_round_trip_ok", toJson t.waveStateOk),
      ("self_compare_ok", toJson t.selfOk),
      ("injections", toJson t.injections), ("injections_detected", toJson t.detected),
      ("relational", toJson t.relational), ("relational_ok", toJson t.relationalOk),
      ("failures", toJson t.failed),
      ("verdicts", Json.mkObj (verdicts.toList.map fun (k, v) => (k, toJson v))),
      ("fixtures", Json.mkObj (t.perFixture.toList.map fun (k, v) => (k, Json.str v)))]
    IO.FS.writeFile o (j.pretty ++ "\n")
  let notRunnable := (t.notRunnable.filter fun (f, _) => !unsupported.contains f).size
  return if t.failed == 0 && (!requireRunnable || notRunnable == 0) then 0 else 1
