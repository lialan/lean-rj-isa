-- SPDX-License-Identifier: MIT
import RjIsaTest.O2.Replay
import RjIsaTest.O2.Manifest
import RjIsaTest.O2.Cdna5Replay

/-!
`isatest_o2`: replay O2 region records on the wave machine (`docs/machine.md`, "O2 region
oracle").

For every record of every shard:
1. identity (`RjIsaTest.O2.Manifest`): the manifest's target architecture is `--arch`; the
   record's corpus identity and architecture are the manifest's; every manifest shard is replayed
   with the manifest's record count; a shard the manifest does not list is refused;
2. round trip: the wave configuration validates with the recorded arithmetic flags and the
   record's pre/post sides and diff go through `WaveState` and back (cdna4:
   `RjIsaTest.O1.roundTrip`; cdna5: `RjIsaTest.O2.Cdna5.parse`, which also checks the record's
   shape, steps, releases, cluster and multicast); the memory setup parses;
3. verdict: the machine runs the record and everything the record holds is compared (cdna4:
   `RjIsaTest.O2.verdictOf` on `RjIsa.Machine`; cdna5: `RjIsaTest.O2.Cdna5.verdict` on
   `Isa.cdna5`, with the policy of `RjIsaTest.O2.Cdna5Policy`); `pass`, `fail` (a difference) or
   `gap` (the machine stopped at a model gap). A cdna5 gap is `gap-decided` when the policy lists
   it (`decidedGaps`) and `pending` when it waits on a part of the machine another unit owns
   (`pendingGaps`); neither is a pass or a failure, and both are counted.

`--parse-only` (cdna5) stops after step 2: the count is of records that round-trip, not of
records that pass.

Every `fail`, `gap` (but a decided or pending one) or unparsable record is a failure (exit
status 1). `--results FILE` writes the counts per region and outcome and the
failing records with the results identity of the manifest (`tools/region/gen.py check-results`).

Usage: isatest_o2 [--arch cdna4|cdna5] [--parse-only] --manifest FILE [--results FILE]
SHARD.jsonl...   (shards decompressed; `NAME.jsonl` is manifest shard `NAME.jsonl.gz`)
-/

open Lean RjIsa RjIsaTest.O1 RjIsaTest.O2

def checkRecord (t : Tally) (where_ : String) (j : Json) : Tally := Id.run do
  let id := (j.getObjValAs? String "control").toOption.getD where_
  let region := (j.getObjValAs? String "region").toOption.getD "?"
  match verdictOf Exec.Table.forms j with
  | .error e => return (t.tag region "error").failed id s!"error: {e}"
  | .ok .pass => return { t.tag region "pass" with pass := t.pass + 1 }
  | .ok (.fail d) => return (t.tag region "fail").failed id s!"fail: {d}"
  | .ok (.gap g) => return (t.tag region "gap").failed id s!"gap: {g}"
  | .ok v => return (t.tag region v.name).failed id v.name

/-- cdna5, `--parse-only`: the record's shape and round trip (`RjIsaTest.O2.Cdna5.parse`). -/
def parseRecord5 (t : Tally) (where_ : String) (j : Json) : Tally :=
  let id := (j.getObjValAs? String "control").toOption.getD where_
  let region := (j.getObjValAs? String "region").toOption.getD "?"
  match RjIsaTest.O2.Cdna5.parse j with
  | .error e => (t.tag region "error").failed id s!"error: {e}"
  | .ok _ => { t.tag region "round-trip" with pass := t.pass + 1 }

/-- cdna5: the verdict on the gfx1250 machine, counted by the policy (`Cdna5.classify`). -/
def checkRecord5 (t : Tally) (where_ : String) (j : Json) : Tally :=
  let id := (j.getObjValAs? String "control").toOption.getD where_
  let region := (j.getObjValAs? String "region").toOption.getD "?"
  match RjIsaTest.O2.Cdna5.verdict RjIsa.Machine.Isa.cdna5.table j with
  | .error e => (t.tag region "error").failed id s!"error: {e}"
  | .ok (v, n) =>
    let (tag, k) := RjIsaTest.O2.Cdna5.classify region v
    let t := t.tag region tag
    match k with
    | .pass => { t with pass := t.pass + 1 }
    | .decided => { t with decided := t.decided + 1 }
    | .pending => { t with pending := t.pending + 1, pendingSteps := t.pendingSteps + n }
    | .failure m => t.failed id m

def usage : String :=
  "usage: isatest_o2 [--arch cdna4|cdna5] [--parse-only] --manifest FILE [--results FILE] SHARD.jsonl..."

def main (args : List String) : IO UInt32 := do
  let rec parse (as : List String) (arch : String) (only : Bool) (m o : Option String)
      (fs : Array String) : String × Bool × Option String × Option String × Array String :=
    match as with
    | "--arch" :: v :: rest => parse rest v only m o fs
    | "--parse-only" :: rest => parse rest arch true m o fs
    | "--manifest" :: v :: rest => parse rest arch only (some v) o fs
    | "--results" :: v :: rest => parse rest arch only m (some v) fs
    | f :: rest => parse rest arch only m o (fs.push f)
    | [] => (arch, only, m, o, fs)
  let (arch, only, some mPath, out, files) := parse args "cdna4" false none none #[]
    | IO.eprintln usage
      return 2
  unless arch == "cdna4" || arch == "cdna5" do
    IO.eprintln s!"isatest_o2: unknown architecture {arch}"
    return 2
  if only && (arch != "cdna5" || out.isSome) then
    IO.eprintln "isatest_o2: --parse-only is a cdna5 check and writes no results"
    return 2
  let man ← IO.ofExcept (Manifest.parse (← IO.ofExcept (Json.parse (← IO.FS.readFile mPath))) arch)
  if arch == "cdna4" then
    let (t, bad) ← runShards man files checkRecord
    report "isatest_o2" man t bad out
  else if only then
    let (t, bad) ← runShards man files parseRecord5
    report "isatest_o2 --arch cdna5 --parse-only" man t bad none (pass := "round trip ok")
  else
    let (t, bad) ← runShards man files checkRecord5
    report "isatest_o2 --arch cdna5" man t bad out
