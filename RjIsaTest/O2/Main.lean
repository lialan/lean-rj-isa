-- SPDX-License-Identifier: MIT
import RjIsaTest.O2.Replay

/-!
`isatest_o2`: replay O2 region records on the wave machine (`docs/machine.md`, "O2 region
oracle").

For every record of every shard:
1. identity: the record's corpus identity equals the manifest's; every manifest shard is replayed
   with the manifest's record count; a shard the manifest does not list is refused;
2. round trip: the wave configuration validates with the recorded arithmetic flags and the
   record's pre/post sides and diff go through `WaveState` and back (`RjIsaTest.O1.roundTrip`);
   the memory setup parses;
3. verdict: `RjIsaTest.O2.verdictOf` runs the machine and compares everything the record holds;
   `pass`, `fail` (a difference) or `gap` (the machine stopped at a model gap).

Every `fail`, `gap` or unparsable record is a failure (exit status 1). `--results FILE` writes the
counts per region and outcome and the failing records with the results identity of the manifest
(`tools/region/gen.py check-results`).

Usage: isatest_o2 --manifest FILE [--results FILE] SHARD.jsonl...   (shards decompressed;
`NAME.jsonl` is manifest shard `NAME.jsonl.gz`)
-/

open Lean RjIsa RjIsaTest.O1 RjIsaTest.O2

structure Tally where
  records : Nat := 0
  pass : Nat := 0
  /-- `region` → `verdict` → records. -/
  regions : Std.HashMap String (Std.HashMap String Nat) := {}
  /-- recorded outcome → records. -/
  outcomes : Std.HashMap String Nat := {}
  fail : Array String := #[]
  messages : Array String := #[]

def bump (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat :=
  m.insert k (m.getD k 0 + 1)

def Tally.failed (t : Tally) (id msg : String) : Tally :=
  { t with fail := t.fail.push id,
           messages := if t.messages.size < 40 then t.messages.push s!"{id}: {msg}" else t.messages }

def counts (m : Std.HashMap String Nat) : Json :=
  Json.mkObj ((m.toList.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (k, v) => (k, toJson v))

def checkRecord (corpus : String) (t : Tally) (where_ : String) (j : Json) : Tally := Id.run do
  let t := { t with records := t.records + 1 }
  let id := (j.getObjValAs? String "control").toOption.getD where_
  let region := (j.getObjValAs? String "region").toOption.getD "?"
  let rc := (j.getObjValAs? String "corpus").toOption.getD ""
  if rc != corpus then return t.failed id s!"corpus identity {rc} != manifest {corpus}"
  let t := { t with outcomes := bump t.outcomes (outcomeOf j) }
  let tag (v : String) (t : Tally) : Tally :=
    { t with regions := t.regions.insert region (bump (t.regions.getD region {}) v) }
  match verdictOf Exec.Table.forms j with
  | .error e => return tag "error" (t.failed id s!"error: {e}")
  | .ok .pass => return tag "pass" { t with pass := t.pass + 1 }
  | .ok (.fail d) => return tag "fail" (t.failed id s!"fail: {d}")
  | .ok (.gap g) => return tag "gap" (t.failed id s!"gap: {g}")
  | .ok v => return tag v.name (t.failed id v.name)

def baseName (p : String) : String := (p.splitOn "/").getLast!

def main (args : List String) : IO UInt32 := do
  let rec parse (as : List String) (m o : Option String) (fs : Array String) :
      Option String × Option String × Array String :=
    match as with
    | "--manifest" :: v :: rest => parse rest (some v) o fs
    | "--results" :: v :: rest => parse rest m (some v) fs
    | f :: rest => parse rest m o (fs.push f)
    | [] => (m, o, fs)
  let (some mPath, out, files) := parse args none none #[]
    | IO.eprintln "usage: isatest_o2 --manifest FILE [--results FILE] SHARD.jsonl..."
      return 2
  let man ← IO.ofExcept (Json.parse (← IO.FS.readFile mPath))
  let corpus ← IO.ofExcept (man.getObjValAs? String "corpus_identity")
  let resultsId ← IO.ofExcept (man.getObjValAs? String "results_identity")
  let shards ← IO.ofExcept (man.getObjValAs? (Array Json) "shards")
  let mut t : Tally := {}
  let mut seen : Array String := #[]
  let mut bad : Array String := #[]
  for f in files do
    let name := baseName f ++ ".gz"
    let some sh := shards.find? fun s => (s.getObjValAs? String "path").toOption == some name
      | bad := bad.push s!"{f}: shard {name} is not in the manifest"
        continue
    seen := seen.push name
    let lines := (← IO.FS.lines f).filter (· ≠ "")
    let want := (sh.getObjValAs? Nat "records").toOption.getD 0
    if lines.size != want then bad := bad.push s!"{name}: {lines.size} records, manifest says {want}"
    let mut k := 0
    for line in lines do
      k := k + 1
      match Json.parse line with
      | .error e => t := t.failed s!"{name}:{k}" s!"bad JSON: {e}"
      | .ok j => t := checkRecord corpus t s!"{name}:{k}" j
  for sh in shards do
    let p := (sh.getObjValAs? String "path").toOption.getD ""
    unless seen.contains p do bad := bad.push s!"manifest shard {p} not replayed"
  let regions := t.regions.toList.toArray.qsort (fun a b => a.1 < b.1)
  IO.println s!"isatest_o2: {t.records} records; pass {t.pass}; fail {t.fail.size}; outcomes {(counts t.outcomes).compress}"
  for (r, vs) in regions do IO.println s!"  region {r}: {(counts vs).compress}"
  for m in t.messages do IO.println s!"  {m}"
  for m in bad do IO.println s!"  {m}"
  if let some o := out then
    let j := Json.mkObj [
      ("results_identity", .str resultsId), ("corpus_identity", .str corpus),
      ("records", toJson t.records), ("pass", toJson t.pass), ("fail", toJson t.fail),
      ("outcomes", counts t.outcomes),
      ("regions", Json.mkObj (regions.toList.map fun (k, v) => (k, counts v))),
      ("problems", toJson bad)]
    IO.FS.writeFile o (j.pretty ++ "\n")
  return if t.fail.isEmpty && bad.isEmpty then 0 else 1
