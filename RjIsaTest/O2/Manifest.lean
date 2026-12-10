-- SPDX-License-Identifier: MIT
import Lean.Data.Json

/-!
# O2 replay: the manifest binding (both architectures)

`isatest_o2` replays the shards of one manifest (`tools/region/gen.py`, cdna4:
`oracle/region/fixtures/manifest.json`, `inventory/isa/cdna4/o2_manifest.json`; cdna5:
`inventory/isa/cdna5/o2_fixtures/manifest.json`, `inventory/isa/cdna5/o2_manifest.json`). The
binding does not depend on the machine:

* the manifest's `identity.target.arch` is the architecture asked for (`--arch`);
* every record carries the manifest's `corpus_identity`, and its `arch` key is the manifest's
  architecture (cdna4 records have no `arch` key);
* every replayed file is a manifest shard (`NAME.jsonl` is shard `NAME.jsonl.gz`) with the
  manifest's record count, and every manifest shard is replayed;
* the results carry the manifest's `results_identity` (`gen.py check-results`).

`Tally` counts the verdicts per region, the recorded outcomes and (cdna5) the decided and pending
gaps;
`runShards` drives a per-record check over the files; `report` prints the tally and writes the
results. A cdna4 run prints and writes exactly what `isatest_o2` did before cdna5 existed.
-/

namespace RjIsaTest.O2

open Lean

structure Tally where
  records : Nat := 0
  pass : Nat := 0
  /-- `region` → `verdict` → records. -/
  regions : Std.HashMap String (Std.HashMap String Nat) := {}
  /-- recorded outcome → records. -/
  outcomes : Std.HashMap String Nat := {}
  /-- Records whose verdict is a decided gap (`RjIsaTest.O2.Cdna5.decidedGaps`). -/
  decided : Nat := 0
  /-- Records whose verdict is a pending gap (`RjIsaTest.O2.Cdna5.pendingGaps`). -/
  pending : Nat := 0
  /-- The steps the machine took, and that agree with the record, before the pending gaps. -/
  pendingSteps : Nat := 0
  fail : Array String := #[]
  messages : Array String := #[]

def bump (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat :=
  m.insert k (m.getD k 0 + 1)

def Tally.failed (t : Tally) (id msg : String) : Tally :=
  { t with fail := t.fail.push id,
           messages := if t.messages.size < 40 then t.messages.push s!"{id}: {msg}" else t.messages }

/-- Count one record of `region` under verdict `v`. -/
def Tally.tag (t : Tally) (region v : String) : Tally :=
  { t with regions := t.regions.insert region (bump (t.regions.getD region {}) v) }

def counts (m : Std.HashMap String Nat) : Json :=
  Json.mkObj ((m.toList.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (k, v) => (k, toJson v))

def baseName (p : String) : String := (p.splitOn "/").getLast!

/-- The manifest fields the replay binds to. -/
structure Manifest where
  arch : String
  corpus : String
  resultsId : String
  shards : Array Json

/-- Parse a manifest; its target architecture must be `arch`. -/
def Manifest.parse (j : Json) (arch : String) : Except String Manifest := do
  let target ← (← j.getObjVal? "identity").getObjVal? "target"
  let a ← target.getObjValAs? String "arch"
  unless a == arch do throw s!"manifest target architecture {a}, not {arch}"
  pure { arch, corpus := ← j.getObjValAs? String "corpus_identity",
         resultsId := ← j.getObjValAs? String "results_identity",
         shards := ← j.getObjValAs? (Array Json) "shards" }

/-- The identity part of a record check: the corpus and the architecture key (absent on cdna4
records). `none` when the record belongs to the manifest. -/
def Manifest.refuses (m : Manifest) (j : Json) : Option String :=
  let rc := (j.getObjValAs? String "corpus").toOption.getD ""
  let ra := (j.getObjValAs? String "arch").toOption
  if rc != m.corpus then some s!"corpus identity {rc} != manifest {m.corpus}"
  else if ra != (if m.arch == "cdna4" then none else some m.arch) then
    some s!"record architecture {ra.getD "(none)"} on a {m.arch} manifest"
  else none

/-- Replay `files` against the manifest's shards with the per-record `check` (which sees the
record after the identity part passed and its recorded outcome was counted); returns the tally
and the shard problems. -/
def runShards (m : Manifest) (files : Array String)
    (check : Tally → String → Json → Tally) : IO (Tally × Array String) := do
  let mut t : Tally := {}
  let mut seen : Array String := #[]
  let mut bad : Array String := #[]
  for f in files do
    let name := baseName f ++ ".gz"
    let some sh := m.shards.find? fun s => (s.getObjValAs? String "path").toOption == some name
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
      | .ok j =>
        let id := (j.getObjValAs? String "control").toOption.getD s!"{name}:{k}"
        match m.refuses j with
        | some msg => t := { t with records := t.records + 1 }.failed id msg
        | none =>
          let o := (j.getObjValAs? String "outcome").toOption.getD "?"
          t := check { t with records := t.records + 1, outcomes := bump t.outcomes o } s!"{name}:{k}" j
  for sh in m.shards do
    let p := (sh.getObjValAs? String "path").toOption.getD ""
    unless seen.contains p do bad := bad.push s!"manifest shard {p} not replayed"
  pure (t, bad)

/-- Print the tally and write the results file (`gen.py check-results`); the exit status. `pass`
names what `Tally.pass` counts. A cdna5 run adds the decided and pending gaps. -/
def report (tool : String) (m : Manifest) (t : Tally) (bad : Array String) (out : Option String)
    (pass : String := "pass") : IO UInt32 := do
  let regions := t.regions.toList.toArray.qsort (fun a b => a.1 < b.1)
  let decided := if m.arch == "cdna4" then ""
    else s!"; decided gaps {t.decided}; pending {t.pending} ({t.pendingSteps} steps before the gap agree)"
  IO.println s!"{tool}: {t.records} records; {pass} {t.pass}{decided}; fail {t.fail.size}; outcomes {(counts t.outcomes).compress}"
  for (r, vs) in regions do IO.println s!"  region {r}: {(counts vs).compress}"
  for msg in t.messages do IO.println s!"  {msg}"
  for msg in bad do IO.println s!"  {msg}"
  if let some o := out then
    let j := Json.mkObj [
      ("results_identity", .str m.resultsId), ("corpus_identity", .str m.corpus),
      ("records", toJson t.records), ("pass", toJson t.pass), ("fail", toJson t.fail),
      ("outcomes", counts t.outcomes),
      ("regions", Json.mkObj (regions.toList.map fun (k, v) => (k, counts v))),
      ("problems", toJson bad)]
    let j := if m.arch == "cdna4" then j
      else ((j.setObjVal! "decided_gaps" (toJson t.decided)).setObjVal! "pending"
        (toJson t.pending)).setObjVal! "pending_steps" (toJson t.pendingSteps)
    IO.FS.writeFile o (j.pretty ++ "\n")
  return if t.fail.isEmpty && bad.isEmpty then 0 else 1

end RjIsaTest.O2
