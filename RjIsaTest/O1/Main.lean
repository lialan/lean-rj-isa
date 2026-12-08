-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Core
import RjIsaTest.O1.Compare

/-!
`isatest_o1`: replay O1 per-instruction oracle records (`oracle/isarec`).

For every record of every shard:
1. identity: the record's corpus identity equals the manifest's; every manifest shard is replayed
   and has the manifest's record count; a shard the manifest does not list is refused;
2. decode: the Lean cdna4 decoder (`RjIsa.Decode.decodeWindow`) decodes the record's words to
   the record's class id and size;
3. round trip: the record's wave configuration validates and has the recorded arithmetic flags;
   the full pre- and post-state built from the record render back to the record's pre side,
   post side, full-state diff and execution error;
4. comparison: the Lean executor (`Compare.executor`) against the recorded post-state and
   effects: `pass`, `fail`, `gap` (a model gap: the Lean model does not execute the input),
   `not-started` (the class is not covered). Covered classes are tallied per class, boundary
   and semantics mode, and gaps per reason.

Exit status 1 on any identity, decode or round-trip failure, or on a comparison failure.

`--seed-wrong-mask` replays with the seeded wrong-write-mask executor (`seededExecutor`, VOP2
`v_add_f32` writes inactive lanes): the exit status is 0 only when the comparison detects it (some
class-551 record fails at a VGPR word and no record of another class fails). `--failed FILE`
writes the failing records (one JSON line each) for replay. `--no-nan-allowance` compares every
word exactly (`noNanAllowance`): the records that then fail are those the NaN allowance admits.
`--subset` replays some records of a manifest shard (a file named like the shard, e.g. the
preserved records under `oracle/pilot/o1`): no record count check, implies `--partial`.

Usage: isatest_o1 --manifest FILE --comparator FILE [--results FILE] [--partial] [--subset]
  [--seed-wrong-mask] [--no-nan-allowance] [--failed FILE] SHARD.jsonl...
(shards decompressed; `NAME.jsonl` is manifest shard `NAME.jsonl.gz`; `--partial` replays a
subset of the manifest's shards, for parallel full-corpus runs).
-/

open Lean RjIsa RjIsaTest.O1

structure Tally where
  records : Nat := 0
  decodeOk : Nat := 0
  roundTripOk : Nat := 0
  verdicts : Std.HashMap String Nat := {}
  failures : Array String := #[]
  failed : Nat := 0
  /-- `class boundary mN` → verdict → count, for records the executor covers. -/
  perForm : Std.HashMap String (Std.HashMap String Nat) := {}
  gaps : Std.HashMap String Nat := {}
  /-- Seeded run: class-551 failures at a VGPR word, failures of other classes. -/
  seedHits : Nat := 0
  seedOther : Nat := 0
  failedLines : Array String := #[]

def Tally.fail (t : Tally) (msg : String) : Tally :=
  { t with failed := t.failed + 1,
           failures := if t.failures.size < 20 then t.failures.push msg else t.failures }

def bump (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat :=
  m.insert k (m.getD k 0 + 1)

def checkRecord (m : Manifest) (cmp : Comparator) (exe : ExecFn) (hook : NanHook) (t : Tally)
    (where_ : String) (j : Json) : Tally := Id.run do
  let mut t := { t with records := t.records + 1 }
  match Rec.parse j with
  | .error e => return t.fail s!"{where_}: unparsable record: {e}"
  | .ok r =>
    let tag := s!"{where_} class {r.cls} #{r.index} {r.control}"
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
      | .error e => return t.fail s!"{tag}: round trip: {e}"
      | .ok (pre, post) =>
        t := { t with roundTripOk := t.roundTripOk + 1 }
        let v := verdict cmp hook (some exe) r pre post
        t := { t with verdicts := bump t.verdicts v.name }
        match v with
        | .notStarted => pure ()
        | _ =>
          let key := s!"{r.cls} {r.boundary} m{r.mode}"
          t := { t with perForm := t.perForm.insert key (bump (t.perForm.getD key {}) v.name) }
        match v with
        | .fail d =>
          t := t.fail s!"{tag}: differs at {d}"
          t := { t with failedLines := t.failedLines.push j.compress }
          if r.cls == 551 && d.startsWith "v" then t := { t with seedHits := t.seedHits + 1 }
          else t := { t with seedOther := t.seedOther + 1 }
        | .gap g => t := { t with gaps := bump t.gaps s!"{r.cls}: {g}" }
        | .error e => t := t.fail s!"{tag}: executor error: {e}"
        | _ => pure ()
        return t

def baseName (p : String) : String := (p.splitOn "/").getLast!

def main (args : List String) : IO UInt32 := do
  let exactNan := args.contains "--no-nan-allowance"
  let subset := args.contains "--subset"
  let args := args.filter fun a => a != "--no-nan-allowance" && a != "--subset"
  let rec parse (as : List String) (m c o fo : Option String) (p seed : Bool)
      (fs : Array String) :
      Option String × Option String × Option String × Option String × Bool × Bool ×
        Array String :=
    match as with
    | "--manifest" :: v :: rest => parse rest (some v) c o fo p seed fs
    | "--comparator" :: v :: rest => parse rest m (some v) o fo p seed fs
    | "--results" :: v :: rest => parse rest m c (some v) fo p seed fs
    | "--failed" :: v :: rest => parse rest m c o (some v) p seed fs
    | "--partial" :: rest => parse rest m c o fo true seed fs
    | "--seed-wrong-mask" :: rest => parse rest m c o fo p true fs
    | f :: rest => parse rest m c o fo p seed (fs.push f)
    | [] => (m, c, o, fo, p, seed, fs)
  let (some mPath, some cPath, out, failedOut, partialRun, seed, files) :=
      parse args none none none none false false #[]
    | IO.eprintln
        "usage: isatest_o1 --manifest FILE --comparator FILE [--results FILE] [--partial] [--subset] [--seed-wrong-mask] [--no-nan-allowance] [--failed FILE] SHARD..."
      return 2
  let exe : ExecFn := if seed then seededExecutor else leanExecutor
  let hook : NanHook := if exactNan then noNanAllowance else mirrorAllowance
  let man ← IO.ofExcept (Manifest.parse (← IO.ofExcept (Json.parse (← IO.FS.readFile mPath))))
  let cmp ← IO.ofExcept (Comparator.parse (← IO.ofExcept (Json.parse (← IO.FS.readFile cPath))))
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
      | .ok j => t := checkRecord man cmp exe hook t s!"{name}:{k}" j
  unless partialRun || subset do
    for sh in man.shards do
      unless seen.contains sh.path do t := t.fail s!"manifest shard {sh.path} not replayed"
  let verdicts := t.verdicts.toList.toArray.qsort (fun a b => a.1 < b.1)
  IO.println s!"isatest_o1: {t.records} records; decode ok {t.decodeOk}; round trip ok {t.roundTripOk}; verdicts {verdicts.toList}; failures {t.failed}"
  for msg in t.failures do IO.println s!"  {msg}"
  let forms := t.perForm.toList.toArray.qsort (fun a b => a.1 < b.1)
  for (k, vs) in forms do
    let vs := vs.toList.toArray.qsort (fun a b => a.1 < b.1)
    IO.println s!"  form {k}: {vs.toList}"
  let gaps := t.gaps.toList.toArray.qsort (fun a b => a.1 < b.1)
  for (k, n) in gaps do IO.println s!"  gap {k}: {n}"
  if let some fo := failedOut then
    IO.FS.writeFile fo (String.join (t.failedLines.toList.map (· ++ "\n")))
  if let some o := out then
    let j := Json.mkObj [
      ("results_identity", .str man.resultsIdentity),
      ("corpus_identity", .str man.corpusIdentity),
      ("records", toJson t.records), ("decode_ok", toJson t.decodeOk),
      ("round_trip_ok", toJson t.roundTripOk), ("failures", toJson t.failed),
      ("verdicts", Json.mkObj (verdicts.toList.map fun (k, v) => (k, toJson v))),
      ("forms", Json.mkObj (forms.toList.map fun (k, vs) =>
        (k, Json.mkObj (vs.toList.map fun (a, n) => (a, toJson n))))),
      ("gaps", Json.mkObj (gaps.toList.map fun (k, n) => (k, toJson n)))]
    IO.FS.writeFile o (j.pretty ++ "\n")
  if seed then
    IO.println s!"seeded wrong write mask: {t.seedHits} class-551 records fail at a VGPR word, {t.seedOther} other failures"
    return if t.seedHits > 0 && t.seedOther = 0 && t.failed = t.seedHits then 0 else 1
  return if t.failed = 0 then 0 else 1
