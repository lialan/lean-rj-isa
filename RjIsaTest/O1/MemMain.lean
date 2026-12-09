-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Core
import RjIsaTest.O1.MemImage

/-!
`isatest_o1_mem`: replay O1 memory records (`docs/memory_oracle.md`).

For every record of every shard:
1. identity: the record's corpus identity equals the manifest's; every manifest shard is replayed
   and has the manifest's record count; a shard the manifest does not list is refused;
2. decode: the Lean cdna4 decoder decodes the record's words to the record's class id and size;
3. register round trip, both boundaries: the wave configuration validates with the recorded
   arithmetic flags; the full pre-state and the issue boundary's post-state built from the record
   render back to its `pre`, `post`, `diff` and execution error (`RjIsaTest.O1.roundTrip`), and
   the same for the callback boundary (`callback.post`, `.diff`, `.effects`);
4. memory round trip: `mem`, both boundaries' memory parts (request by the `MemCompare` schema,
   routed observations, accesses, faults, memory-violation offers, steps, counts) and both
   effects objects parse into typed values and render back to the record; the LDS window,
   scratch lane size and apertures go through the Lean `WaveState` and back; the touched pages'
   and the LDS's pre-images (from the seed and overrides) with the recorded final-byte runs render
   back to the same runs; the callback request's `pipeline` fields are at their reset values; the
   recorder's pre-state read-back check (`load_mismatch`) is empty;
5. verdict: the Lean executor (`Compare.leanExecutor`) must not cover memory classes yet, so every
   record is `not-started` (`MemCompare.verdictMem`); a covered memory class is an error.

Exit status 1 on any failure.

Usage: isatest_o1_mem --manifest FILE --comparator FILE [--results FILE] [--partial] [--subset]
  SHARD.jsonl...   (shards decompressed; `NAME.jsonl` is manifest shard `NAME.jsonl.gz`)
-/

open Lean RjIsa RjIsaTest.O1 RjIsaTest.O1.Mem

structure Tally where
  records : Nat := 0
  decodeOk : Nat := 0
  roundTripOk : Nat := 0
  memRoundTripOk : Nat := 0
  verdicts : Std.HashMap String Nat := {}
  /-- family → (records, fully round-tripped records). -/
  families : Std.HashMap String (Nat × Nat) := {}
  failures : Array String := #[]
  failed : Nat := 0

def Tally.fail (t : Tally) (msg : String) : Tally :=
  { t with failed := t.failed + 1,
           failures := if t.failures.size < 30 then t.failures.push msg else t.failures }

def bump (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat :=
  m.insert k (m.getD k 0 + 1)

/-- Top-level keys of a memory record: the O1 record keys, then `mem`, `callback`, `issue`. -/
def recordKeys : List String :=
  ["v", "corpus", "class", "mnemonic", "family", "index", "seed", "control", "boundary", "mode",
   "trap_handler", "cfg", "flags", "words", "decode", "decl", "implicit", "pre", "post", "diff",
   "effects", "mem", "callback", "issue"]

/-- The callback boundary's register part (`callbackView`) from the issue boundary's pre-state:
its post side, full-state diff and execution error render back (the pieces of `roundTrip`). -/
def callbackRoundTrip {c : WaveConfig} (cr : Rec) (pre : WaveState c) : Except String Unit := do
  let post ← postState c cr pre
  unless jeq (renderSide cr post) (← cr.json.getObjVal? "post") do throw "post side differs"
  unless jeq (renderDiff pre post) (← cr.json.getObjVal? "diff") do
    throw "full-state diff differs"
  let fx ← cr.json.getObjVal? "effects"
  unless execErrorName post.execError == (← fx.getObjValAs? String "exec_error") do
    throw "execution error differs"

/-- The memory round trip of a parsed record (step 4). -/
def memRoundTrip (j : Json) (r : Rec) {c : WaveConfig} (pre : WaveState c) :
    Except String Unit := do
  let keys ← objKeys j
  unless keys.all recordKeys.contains && recordKeys.all keys.contains do
    throw s!"record keys {keys}"
  let m ← MemRec.parse j
  let memJ ← j.getObjVal? "mem"
  unless jeq m.setup.render memJ do throw "mem does not round-trip"
  unless jeq (Json.mkObj (memSide (withMem pre m.setup))) (Json.mkObj (← memSideOf memJ)) do
    throw "LDS window, scratch lane size or apertures do not round-trip through WaveState"
  let cbJ ← j.getObjVal? "callback"
  let cbEffects := renderObj effectsMembers m.callbackEffects
  let cbR := Json.mkObj (m.callback.toJsonFields ++
    [("post", ← cbJ.getObjVal? "post"), ("diff", ← cbJ.getObjVal? "diff"),
     ("effects", cbEffects)])
  unless jeq cbR cbJ do throw "callback memory part does not round-trip"
  unless jeq (Json.mkObj m.issue.toJsonFields) (← j.getObjVal? "issue") do
    throw "issue memory part does not round-trip"
  unless jeq (renderObj effectsMembers m.issueEffects) (← j.getObjVal? "effects") do
    throw "effects do not round-trip"
  for (name, fx) in [("callback", m.callbackEffects), ("issue", m.issueEffects)] do
    unless (fx.get? "load_mismatch") == some (.str "") do
      throw s!"{name}: recorder load mismatch {(fx.get? "load_mismatch").map repr}"
  if let some e := checkPipelineReset m.callback.requestTag m.callback.request then
    throw s!"callback request: {e}"
  unless m.issue.isDelta && !m.callback.isDelta do throw "request kinds"
  let ldsPre := ldsInitial r.seed m.setup.layout.ldsBytes m.setup.ldsInit
  discard <| (roundTripImages r.seed m.setup m.callback ldsPre).mapError (s!"callback: {·}")
  discard <| (roundTripImages r.seed m.setup m.issue ldsPre).mapError (s!"issue: {·}")

def checkRecord (m : Manifest) (t : Tally) (where_ : String) (j : Json) : Tally := Id.run do
  let mut t := { t with records := t.records + 1 }
  match Rec.parse j with
  | .error e => return t.fail s!"{where_}: unparsable record: {e}"
  | .ok r =>
    let fam := (j.getObjValAs? String "family").toOption.getD "?"
    let tag := s!"{where_} class {r.cls} #{r.index} {r.control}"
    let (n0, ok0) := t.families.getD fam (0, 0)
    t := { t with families := t.families.insert fam (n0 + 1, ok0) }
    if r.corpus != m.corpusIdentity then
      return t.fail s!"{tag}: corpus identity {r.corpus} != manifest {m.corpusIdentity}"
    let padded := r.words ++ Array.replicate (4 - min 4 r.words.size) 0
    match RjIsa.Decode.decodeWindow padded with
    | .error e => t := t.fail s!"{tag}: Lean decode failed: {e}"
    | .ok (i, _) =>
      if (i.cls : Int) == r.decodeId && i.cls == r.cls && i.size == r.decodeSize then
        t := { t with decodeOk := t.decodeOk + 1 }
      else
        t := t.fail s!"{tag}: Lean decodes class {i.cls} size {i.size}, record {r.decodeId} size {r.decodeSize}"
    match configOf r with
    | .error e => return t.fail s!"{tag}: config: {e}"
    | .ok vc =>
      match roundTrip vc.1 r with
      | .error e => return t.fail s!"{tag}: issue round trip: {e}"
      | .ok (pre, _) =>
        if let .error e := (do callbackRoundTrip (← Rec.parse (← callbackView j)) pre) then
          return t.fail s!"{tag}: callback round trip: {e}"
        t := { t with roundTripOk := t.roundTripOk + 1 }
        match memRoundTrip j r pre with
        | .error e => return t.fail s!"{tag}: memory round trip: {e}"
        | .ok () =>
          t := { t with memRoundTripOk := t.memRoundTripOk + 1 }
          let (n1, ok1) := t.families.getD fam (0, 0)
          t := { t with families := t.families.insert fam (n1, ok1 + 1) }
        let v := verdictMem leanExecutor r pre
        t := { t with verdicts := bump t.verdicts v.name }
        match v with
        | .error e => t := t.fail s!"{tag}: {e}"
        | _ => pure ()
        return t

def baseName (p : String) : String := (p.splitOn "/").getLast!

def main (args : List String) : IO UInt32 := do
  let subset := args.contains "--subset"
  let partialRun := args.contains "--partial" || subset
  let args := args.filter fun a => a != "--subset" && a != "--partial"
  let rec parse (as : List String) (m c o : Option String) (fs : Array String) :
      Option String × Option String × Option String × Array String :=
    match as with
    | "--manifest" :: v :: rest => parse rest (some v) c o fs
    | "--comparator" :: v :: rest => parse rest m (some v) o fs
    | "--results" :: v :: rest => parse rest m c (some v) fs
    | f :: rest => parse rest m c o (fs.push f)
    | [] => (m, c, o, fs)
  let (some mPath, some cPath, out, files) := parse args none none none #[]
    | IO.eprintln
        "usage: isatest_o1_mem --manifest FILE --comparator FILE [--results FILE] [--partial] [--subset] SHARD..."
      return 2
  let man ← IO.ofExcept (Manifest.parse (← IO.ofExcept (Json.parse (← IO.FS.readFile mPath))))
  let _cmp ← IO.ofExcept (Comparator.parse (← IO.ofExcept (Json.parse (← IO.FS.readFile cPath))))
  let mut t : Tally := {}
  let mut seen : Array String := #[]
  for f in files do
    let name := baseName f ++ ".gz"
    let some sh := man.shards.find? (·.path == name)
      | t := t.fail s!"{f}: shard {name} is not in the manifest"
        continue
    seen := seen.push name
    let lines := (← IO.FS.lines f).filter (· ≠ "")
    if !subset && lines.size != sh.records then
      t := t.fail s!"{name}: {lines.size} records, manifest says {sh.records}"
    let mut k := 0
    for line in lines do
      k := k + 1
      match Json.parse line with
      | .error e => t := t.fail s!"{name}:{k}: bad JSON: {e}"
      | .ok j => t := checkRecord man t s!"{name}:{k}" j
  unless partialRun do
    for sh in man.shards do
      unless seen.contains sh.path do t := t.fail s!"manifest shard {sh.path} not replayed"
  let verdicts := t.verdicts.toList.toArray.qsort (fun a b => a.1 < b.1)
  let fams := t.families.toList.toArray.qsort (fun a b => a.1 < b.1)
  IO.println s!"isatest_o1_mem: {t.records} records; decode ok {t.decodeOk}; register round trip ok {t.roundTripOk}; memory round trip ok {t.memRoundTripOk}; verdicts {verdicts.toList}; failures {t.failed}"
  for (f, (n, ok)) in fams do IO.println s!"  family {f}: {ok}/{n} round-trip"
  for msg in t.failures do IO.println s!"  {msg}"
  if let some o := out then
    let j := Json.mkObj [
      ("results_identity", .str man.resultsIdentity),
      ("corpus_identity", .str man.corpusIdentity),
      ("records", toJson t.records), ("decode_ok", toJson t.decodeOk),
      ("round_trip_ok", toJson t.roundTripOk), ("memory_round_trip_ok", toJson t.memRoundTripOk),
      ("failures", toJson t.failed),
      ("verdicts", Json.mkObj (verdicts.toList.map fun (k, v) => (k, toJson v))),
      ("families", Json.mkObj (fams.toList.map fun (k, (n, ok)) =>
        (k, Json.mkObj [("records", toJson n), ("round_trip_ok", toJson ok)])))]
    IO.FS.writeFile o (j.pretty ++ "\n")
  return if t.failed = 0 then 0 else 1
