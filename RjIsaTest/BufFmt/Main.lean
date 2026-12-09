-- SPDX-License-Identifier: MIT
import RjIsaTest.BufFmt.Direct
import RjIsaTest.BufFmt.Mem

/-!
`isatest_buffmt`: replay the buffer-format oracles against `RjIsa.Mem.BufFmt` (docs/buffmt.md).

Direct mode (default): every record of every shard of the direct oracle (`oracle/buffmt`):
1. identity: the record's corpus identity equals the manifest's; every manifest shard is replayed
   and has the manifest's record count; a shard the manifest does not list is refused;
2. comparison, bit for bit (`RjIsaTest.BufFmt.checkDirect`); the summary gives items and
   mismatches per kind, and per format the load and store items.

Memory mode (`--mem`): the O1 memory corpus's MTBUF and MUBUF `*_FORMAT_*` records
(`RjIsaTest.BufFmt.checkMem`): the request's format fields, the store data, the loaded registers
and the stored bytes computed from the instruction fields and the pre-state.

Exit status 1 on any mismatch or malformed record.

Usage: isatest_buffmt [--mem] --manifest FILE [--results FILE] [--partial] SHARD.jsonl...
  (shards decompressed; `NAME.jsonl` is manifest shard `NAME.jsonl.gz`)
-/

open Lean RjIsaTest.BufFmt

def baseName (p : String) : String := (p.splitOn "/").getLast!

def main (args : List String) : IO UInt32 := do
  let memMode := args.contains "--mem"
  let partialRun := args.contains "--partial"
  let args := args.filter fun a => a != "--mem" && a != "--partial"
  let rec parse (as : List String) (m o : Option String) (fs : Array String) :
      Option String × Option String × Array String :=
    match as with
    | "--manifest" :: v :: rest => parse rest (some v) o fs
    | "--results" :: v :: rest => parse rest m (some v) fs
    | f :: rest => parse rest m o (fs.push f)
    | [] => (m, o, fs)
  let (some mPath, out, files) := parse args none none #[]
    | IO.eprintln "usage: isatest_buffmt [--mem] --manifest FILE [--results FILE] [--partial] SHARD..."
      return 2
  let man ← IO.ofExcept (Manifest.parse (← IO.ofExcept (Json.parse (← IO.FS.readFile mPath))))
  let mut t : Tally := {}
  let mut seen : Array String := #[]
  for f in files do
    let name := baseName f ++ ".gz"
    let some sh := man.shards.find? (·.1 == name)
      | t := t.error s!"{f}: shard {name} is not in the manifest"
        continue
    seen := seen.push name
    let lines := (← IO.FS.lines f).filter (· ≠ "")
    if lines.size != sh.2 then
      t := t.error s!"{name}: {lines.size} records, manifest says {sh.2}"
    let mut k := 0
    for line in lines do
      k := k + 1
      match Json.parse line with
      | .error e => t := t.error s!"{name}:{k}: bad JSON: {e}"
      | .ok j =>
        if (j.getObjValAs? String "corpus").toOption != some man.corpusIdentity then
          t := t.error s!"{name}:{k}: corpus identity differs from the manifest"
          continue
        t := { t with records := t.records + 1 }
        let r := if memMode then checkMem t j else checkDirect t j
        match r with
        | .ok t' => t := t'
        | .error e => t := t.error s!"{name}:{k}: {e}"
  unless partialRun do
    for (p, _) in man.shards do
      unless seen.contains p do t := t.error s!"manifest shard {p} not replayed"
  let items := t.items.toList.toArray.qsort (fun a b => a.1 < b.1)
  -- Kind totals: the first word of a key.
  let mut kinds : Std.HashMap String (Nat × Nat) := {}
  for (k, n) in items do
    let kind := (k.splitOn " ").head!
    let (a, b) := kinds.getD kind (0, 0)
    kinds := kinds.insert kind (a + n, b + t.bad.getD k 0)
  let kindsSorted := kinds.toList.toArray.qsort (fun a b => a.1 < b.1)
  IO.println s!"isatest_buffmt{if memMode then " --mem" else ""}: {t.records} records, {items.foldl (· + ·.2) 0} items, {t.mismatches} mismatches, {t.errors} errors"
  for (k, (n, b)) in kindsSorted do IO.println s!"  {k}: {n} items, {b} mismatches"
  let info := t.info.toList.toArray.qsort (fun a b => a.1 < b.1)
  for (k, n) in info do IO.println s!"  [{k}]: {n}"
  -- Per-format direction counts.
  let mut perFmt : Std.HashMap String (Array (String × Nat)) := {}
  for (k, n) in items do
    match k.splitOn " " with
    | [dir, fmt] =>
      if dir ∈ ["load", "store", "cload", "cstore", "mem-load", "mem-store", "mem-req",
          "mem-bytes"] then
        perFmt := perFmt.insert fmt ((perFmt.getD fmt #[]).push (dir, n))
    | _ => pure ()
  let fmts := perFmt.toList.toArray.qsort (fun a b => a.1 < b.1)
  IO.println s!"  formats: {fmts.size}"
  for (f, ds) in fmts do
    IO.println s!"    {f}: {" ".intercalate (ds.toList.map fun (d, n) => s!"{d} {n}")}"
  for msg in t.failures do IO.println s!"  FAIL {msg}"
  if let some o := out then
    let j := Json.mkObj [
      ("results_identity", .str man.resultsIdentity),
      ("corpus_identity", .str man.corpusIdentity),
      ("mode", .str (if memMode then "mem" else "direct")),
      ("records", toJson t.records), ("mismatches", toJson (t.mismatches + t.errors)),
      ("info", Json.mkObj (info.toList.map fun (k, n) => (k, toJson n))),
      ("kinds", Json.mkObj (kindsSorted.toList.map fun (k, (n, b)) =>
        (k, Json.mkObj [("items", toJson n), ("mismatches", toJson b)]))),
      ("items", Json.mkObj (items.toList.map fun (k, n) =>
        (k, Json.mkObj [("items", toJson n), ("mismatches", toJson (t.bad.getD k 0))])))]
    IO.FS.writeFile o (j.pretty ++ "\n")
  return if t.mismatches = 0 && t.errors = 0 then 0 else 1
