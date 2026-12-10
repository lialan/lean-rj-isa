-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.Cdna5Results

/-!
`isatest_o1_cdna5`: replay cdna5 (gfx1250) O1 ALU records (`oracle/isarec/README.md`, "cdna5
(gfx1250)") on the Lean model.

For every record of every shard:
1. identity: the record is a cdna5 record of the manifest's corpus; every manifest shard is
   replayed and has the manifest's record count (unless `--partial`/`--subset`); a shard the
   manifest does not list is refused;
2. decode: the Lean gfx1250 decoder decodes the record's words to the record's class, size and
   disassembly (`decode`), and for a sequence every instruction to its `sequence.decode` entry;
3. round trip: the record's gfx1250 wave configuration validates with the recorded arithmetic
   flags; the full pre- and post-state built from the record render back to its pre side, post
   side, full-state diff and execution error (`RjIsaTest.O1.Cdna5.roundTrip`);
4. comparison (`RjIsaTest.O1.Cdna5.verdict`) at the record's boundary (`callback`, `issue`,
   `sequence`): `pass`, `fail` or `gap`. A class without a form is a `gap` (reason `no form`),
   never a failure. Records are tallied per form key `class boundary mMODE path` (path
   `execute_impl`, `modifier:dpp`, `modifier:dpp8`), with the native outcome, the comparator
   coverage of the passing records (VGPR-MSB banks set, latch armed, EXEC/VCC upper halves set,
   TRAP_CTRL set, UB reports, native execution errors, sequence steps) and the gap reasons
   (`RjIsaTest.O1.Cdna5.Tally`).

Exit status 1 on any identity, decode, round-trip or comparison failure.

Options:
* `--classes LIST`: replay only the records of these classes (comma-separated ids; the shard
  record counts are still checked); for one family's run (`tools/o1_cdna5/o1.py`);
* `--seed wrong-mask|no-hazard-drop`: replay on a seeded faulty table
  (`seedWrongMask`, `seedNoHazardDrop`); the exit status is 0 only when the comparison detects
  it: some record of the seeded class (292, resp. a sequence through 142) fails and no record of
  another class fails;
* `--failed FILE`: the failing records, one JSON line each;
* `--no-nan-allowance`: compare every word exactly;
* `--nan-classes LIST`: the NaN allowance hook applies to these classes only, the others compare
  exactly (`tools/o1_cdna5/o1.py run` lists the classes of the families whose config sets
  `"nan_allowance": true`; `RjIsaTest.O1.Cdna5.nanHookOf`);
* `--subset`: replay some records of manifest shards (files named like the shards, e.g. the
  preserved records of `oracle/o1_cdna5/preserved`): no record count check, implies `--partial`.

Usage: isatest_o1_cdna5 --manifest FILE --comparator FILE [--results FILE] [--partial] [--subset]
  [--classes LIST] [--seed KIND] [--no-nan-allowance] [--nan-classes LIST] [--failed FILE]
  SHARD.jsonl...
-/

open Lean RjIsa RjIsaTest.O1 RjIsaTest.O1.Cdna5

/-- The decode step: the record's words (and every instruction of a sequence). -/
def checkDecodes (r : Rec) : Except String Unit := do
  unless r.decodeId == r.cls do throw s!"record class {r.cls} decoded as {r.decodeId}"
  checkDecode r.words (← r.json.getObjVal? "decode")
  if r.boundary == "sequence" then
    let ds ← (← r.json.getObjVal? "sequence").getObjValAs? (Array Json) "decode"
    let mut off := 0
    for d in ds do
      checkDecode (r.words.extract off r.words.size) d
      off := off + (← d.getObjValAs? Nat "size") / 4
    unless off == r.words.size do throw s!"sequence decodes {off} of {r.words.size} words"

/-- The number of sequence steps of a record (0 at the other boundaries). -/
def stepsOf (r : Rec) : Nat :=
  ((r.json.getObjVal? "sequence" >>= (·.getObjValAs? (Array Json) "steps")).toOption.map
    (·.size)).getD 0

def checkRecord (m : Manifest) (cmp : Comparator) (table : Table) (hook : NanHook)
    (seeded : Option (Rec → Bool)) (t : Tally) (where_ : String) (j : Json) : Tally := Id.run do
  let mut t := { t with records := t.records + 1 }
  match Rec.parse j with
  | .error e => return t.fail s!"{where_}: unparsable record: {e}"
  | .ok r =>
    let tag := s!"{where_} class {r.cls} #{r.index} {r.control}"
    if (j.getObjValAs? String "arch").toOption != some "cdna5" then
      return t.fail s!"{tag}: not a cdna5 record"
    if r.corpus != m.corpusIdentity then
      return t.fail s!"{tag}: corpus identity {r.corpus} != manifest {m.corpusIdentity}"
    match checkDecodes r with
    | .error e => t := t.fail s!"{tag}: {e}"
    | .ok () => t := { t with decodeOk := t.decodeOk + 1 }
    let path := match decodeFirst r.words with
      | .ok (d, _) => pathOf d
      | .error _ => "execute_impl"
    match Cdna5.configOf r with
    | .error e => return t.fail s!"{tag}: config: {e}"
    | .ok vc =>
      match Cdna5.roundTrip vc.1 r with
      | .error e => return t.fail s!"{tag}: round trip: {e}"
      | .ok (pre, post) =>
        t := { t with roundTripOk := t.roundTripOk + 1 }
        let v := Cdna5.verdict cmp hook table r (stepsOf r) pre post
        let fx := j.getObjValD "effects"
        t := { t with verdicts := bump t.verdicts v.name }
        t := t.cell r.cls (formKey r.cls r.boundary r.mode path) v (nativeOf fx)
          (coverageFlags r fx pre)
        match v with
        | .fail d =>
          t := t.fail s!"{tag}: differs at {d}"
          t := { t with failedLines := t.failedLines.push j.compress }
          if seeded.any (· r) then t := { t with seedHits := t.seedHits + 1 }
          else t := { t with seedOther := t.seedOther + 1 }
        | .error e => t := t.fail s!"{tag}: executor error: {e}"
        | _ => pure ()
        return t

/-- The comparator's `compare` entries this replay implements. -/
def implemented : List String :=
  ["frame", "misc", "s", "t", "v", "effects.result", "effects.exec_error", "effects.halted",
   "effects.trap_entries", "effects.sendmsg", "sequence.steps"]

def main (args : List String) : IO UInt32 := do
  let exactNan := args.contains "--no-nan-allowance"
  let subset := args.contains "--subset"
  let (nanArg, args) := takeOpt "--nan-classes" args
  let args := args.filter fun a => a != "--no-nan-allowance" && a != "--subset"
  let rec parse (as : List String) (m c o fo cl sd : Option String) (p : Bool)
      (fs : Array String) :
      Option String × Option String × Option String × Option String × Option String ×
        Option String × Bool × Array String :=
    match as with
    | "--manifest" :: v :: rest => parse rest (some v) c o fo cl sd p fs
    | "--comparator" :: v :: rest => parse rest m (some v) o fo cl sd p fs
    | "--results" :: v :: rest => parse rest m c (some v) fo cl sd p fs
    | "--failed" :: v :: rest => parse rest m c o (some v) cl sd p fs
    | "--classes" :: v :: rest => parse rest m c o fo (some v) sd p fs
    | "--seed" :: v :: rest => parse rest m c o fo cl (some v) p fs
    | "--partial" :: rest => parse rest m c o fo cl sd true fs
    | f :: rest => parse rest m c o fo cl sd p (fs.push f)
    | [] => (m, c, o, fo, cl, sd, p, fs)
  let (some mPath, some cPath, out, failedOut, classesArg, seedArg, partialRun, files) :=
      parse args none none none none none none false #[]
    | IO.eprintln
        "usage: isatest_o1_cdna5 --manifest FILE --comparator FILE [--results FILE] [--partial] [--subset] [--classes LIST] [--seed wrong-mask|no-hazard-drop] [--no-nan-allowance] [--nan-classes LIST] [--failed FILE] SHARD..."
      return 2
  let partialRun := partialRun || subset
  -- A seeded table and the records whose failure detects it.
  let (table, seeded) ← match seedArg with
    | none => pure (Exec.Table.forms5, (none : Option (Rec → Bool)))
    | some "wrong-mask" => pure (seedWrongMask Exec.Table.forms5, some fun r => r.cls == 292)
    | some "no-hazard-drop" =>
      pure (seedNoHazardDrop Exec.Table.forms5,
        some fun r => r.cls == 142 || r.boundary == "sequence")
    | some k => do IO.eprintln s!"unknown seed {k}"; return 2
  let only : Option (List Nat) := classesArg.map parseIds
  let hook : NanHook := nanHookOf exactNan (nanArg.map parseIds)
  let man ← IO.ofExcept (Manifest.parse (← IO.ofExcept (Json.parse (← IO.FS.readFile mPath))))
  let cmpJ ← IO.ofExcept (Json.parse (← IO.FS.readFile cPath))
  let cmp ← IO.ofExcept (Comparator.parse cmpJ)
  let mut t : Tally := {}
  -- The comparator must be a cdna5 one whose compared keys this replay implements.
  if (cmpJ.getObjValAs? String "arch").toOption != some "cdna5" then
    t := t.fail s!"{cPath}: not a cdna5 comparator"
  for k in (cmpJ.getObjValAs? (Array String) "compare").toOption.getD #[] do
    unless implemented.contains k do t := t.fail s!"{cPath}: compared key {k} is not implemented"
  unless ((cmpJ.getObjValAs? (Array Json) "masked").toOption.getD #[]).isEmpty do
    t := t.fail s!"{cPath}: masked keys are not supported"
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
      if let some cs := only then
        if let some cls := classOfLine line then
          unless cs.contains cls do
            t := { t with skipped := t.skipped + 1 }
            continue
      match Json.parse line with
      | .error e => t := t.fail s!"{name}:{k}: bad JSON: {e}"
      | .ok j => t := checkRecord man cmp table hook seeded t s!"{name}:{k}" j
  unless partialRun do
    for sh in man.shards do
      unless seen.contains sh.path do t := t.fail s!"manifest shard {sh.path} not replayed"
  IO.println s!"isatest_o1_cdna5: {t.records} records ({t.skipped} skipped); decode ok {t.decodeOk}; round trip ok {t.roundTripOk}; verdicts {(sortedPairs t.verdicts).toList}; failures {t.failed}"
  t.print
  if let some fo := failedOut then
    IO.FS.writeFile fo (String.join (t.failedLines.toList.map (· ++ "\n")))
  if let some o := out then
    let seed := match seedArg with
      | some k => [("seed", Json.mkObj [("kind", .str k), ("hits", toJson t.seedHits),
          ("other", toJson t.seedOther)])]
      | none => []
    IO.FS.writeFile o ((t.json man seed).pretty ++ "\n")
  if seeded.isSome then
    IO.println s!"seeded {seedArg.getD ""}: {t.seedHits} records of the seeded fault fail, {t.seedOther} other failures"
    return if t.seedHits > 0 && t.seedOther = 0 && t.failed = t.seedHits then 0 else 1
  return if t.failed = 0 then 0 else 1
