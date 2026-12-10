-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Cdna5.Disasm
import RjIsaTest.O1.Cdna5Compare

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
   `execute_impl`, `modifier:dpp`, `modifier:dpp8`), with the native outcome and the comparator
   coverage of the passing records (VGPR-MSB banks set, latch armed, EXEC/VCC upper halves set,
   TRAP_CTRL set, UB reports, native execution errors, sequence steps).

Exit status 1 on any identity, decode, round-trip or comparison failure.

Options:
* `--classes LIST`: replay only the records of these classes (comma-separated ids; the shard
  record counts are still checked); for one family's run (`tools/o1_cdna5/o1h.py`);
* `--seed wrong-mask|no-hazard-drop`: replay on a seeded faulty table
  (`seedWrongMask`, `seedNoHazardDrop`); the exit status is 0 only when the comparison detects
  it: some record of the seeded class (292, resp. a sequence through 142) fails and no record of
  another class fails;
* `--failed FILE`: the failing records, one JSON line each;
* `--no-nan-allowance`: compare every word exactly;
* `--subset`: replay some records of manifest shards (files named like the shards, e.g. the
  preserved records of `oracle/o1_cdna5/preserved`): no record count check, implies `--partial`.

Usage: isatest_o1_cdna5 --manifest FILE --comparator FILE [--results FILE] [--partial] [--subset]
  [--classes LIST] [--seed KIND] [--no-nan-allowance] [--failed FILE] SHARD.jsonl...
-/

open Lean RjIsa RjIsaTest.O1 RjIsaTest.O1.Cdna5

/-- Counters of one form key. -/
abbrev Counts := Std.HashMap String Nat

structure Tally where
  records : Nat := 0
  skipped : Nat := 0
  decodeOk : Nat := 0
  roundTripOk : Nat := 0
  verdicts : Counts := {}
  failures : Array String := #[]
  failed : Nat := 0
  /-- `class boundary mN path` → verdict → count, for classes with a form. -/
  forms : Std.HashMap String Counts := {}
  /-- The same key → native outcome (`success` or the execution error) → count. -/
  native : Std.HashMap String Counts := {}
  /-- The same key → coverage flag → passing records with it. -/
  coverage : Std.HashMap String Counts := {}
  /-- class → records of a class without a form. -/
  noForm : Std.HashMap Nat Nat := {}
  /-- `class: reason` → gaps of a class with a form. -/
  gaps : Counts := {}
  /-- Seeded run: failures of the seeded class, failures of other classes. -/
  seedHits : Nat := 0
  seedOther : Nat := 0
  failedLines : Array String := #[]

def Tally.fail (t : Tally) (msg : String) : Tally :=
  { t with failed := t.failed + 1,
           failures := if t.failures.size < 30 then t.failures.push msg else t.failures }

def bump (m : Counts) (k : String) (n : Nat := 1) : Counts := m.insert k (m.getD k 0 + n)

def bumpIn (m : Std.HashMap String Counts) (k v : String) (n : Nat := 1) :
    Std.HashMap String Counts :=
  m.insert k (bump (m.getD k {}) v n)

/-- The decode check of one instruction against a recorded `{id, size, dis}`. -/
def checkDecode (ws : Array (BitVec 32)) (want : Json) : Except String Unit := do
  let id ← want.getObjValAs? Int "id"
  let size ← want.getObjValAs? Nat "size"
  let dis ← want.getObjValAs? String "dis"
  match decodeFirst ws with
  | .error e => throw s!"Lean decode failed: {e} (record class {id})"
  | .ok (d, _) =>
    unless (d.cls : Int) == id && d.size == size do
      throw s!"Lean decodes class {d.cls} size {d.size}, record {id} size {size}"
    unless d.disasm == dis do throw s!"Lean disassembles \"{d.disasm}\", record \"{dis}\""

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

/-- Coverage flags of a record: what its pre-state and native effects exercise. -/
def coverageFlags (r : Rec) {c : WaveConfig} (pre : WaveState c) : List String :=
  let fx := r.json.getObjValD "effects"
  let ub := ((fx.getObjValAs? Nat "isa_diagnostics").toOption.getD 0) > 0
  let err := (fx.getObjValAs? String "exec_error").toOption.getD "none" != "none"
  [("msb", vgprMsbOfMode pre.mode != 0), ("latch", pre.ext.setregVgprMsbHazard),
   ("exec_hi", pre.exec >>> 32 != 0), ("vcc_hi", pre.vcc >>> 32 != 0),
   ("trap_ctrl", pre.ext.gfx12TrapCtrl != 0), ("ub", ub), ("exec_error", err),
   ("sequence", r.boundary == "sequence")].filterMap fun (k, b) => if b then some k else none

def nativeOf (r : Rec) : String :=
  match (r.json.getObjVal? "effects" >>= (·.getObjValAs? String "exec_error")).toOption with
  | some "none" => "success"
  | some e => e
  | none => "?"

/-- The class id of a record line without parsing it (`"class":N,`). -/
def classOfLine (line : String) : Option Nat := do
  let rest ← (line.splitOn "\"class\":")[1]?
  (String.ofList (rest.toList.takeWhile Char.isDigit)).toNat?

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
        t := { t with verdicts := bump t.verdicts v.name }
        let key := s!"{r.cls} {r.boundary} m{r.mode} {path}"
        match v with
        | .gap g =>
          if g == noForm then t := { t with noForm := t.noForm.insert r.cls (t.noForm.getD r.cls 0 + 1) }
          else t := { t with gaps := bump t.gaps s!"{r.cls}: {g}" }
        | _ => pure ()
        unless (match v with | .gap g => g == noForm | _ => false) do
          t := { t with forms := bumpIn t.forms key v.name, native := bumpIn t.native key (nativeOf r) }
        if let .pass := v then
          for f in coverageFlags r pre do t := { t with coverage := bumpIn t.coverage key f }
        match v with
        | .fail d =>
          t := t.fail s!"{tag}: differs at {d}"
          t := { t with failedLines := t.failedLines.push j.compress }
          if seeded.any (· r) then t := { t with seedHits := t.seedHits + 1 }
          else t := { t with seedOther := t.seedOther + 1 }
        | .error e => t := t.fail s!"{tag}: executor error: {e}"
        | _ => pure ()
        return t

def baseName (p : String) : String := (p.splitOn "/").getLast!

def sorted {α : Type} (m : Std.HashMap String α) : Array (String × α) :=
  m.toList.toArray.qsort (fun a b => a.1 < b.1)

def countsJson (m : Counts) : Json :=
  Json.mkObj ((sorted m).toList.map fun (k, v) => (k, toJson v))

def nestedJson (m : Std.HashMap String Counts) : Json :=
  Json.mkObj ((sorted m).toList.map fun (k, v) => (k, countsJson v))

/-- The comparator's `compare` entries this replay implements. -/
def implemented : List String :=
  ["frame", "misc", "s", "t", "v", "effects.result", "effects.exec_error", "effects.halted",
   "effects.trap_entries", "effects.sendmsg", "sequence.steps"]

def main (args : List String) : IO UInt32 := do
  let exactNan := args.contains "--no-nan-allowance"
  let subset := args.contains "--subset"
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
        "usage: isatest_o1_cdna5 --manifest FILE --comparator FILE [--results FILE] [--partial] [--subset] [--classes LIST] [--seed wrong-mask|no-hazard-drop] [--no-nan-allowance] [--failed FILE] SHARD..."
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
  let only : Option (List Nat) := classesArg.map fun s =>
    (s.splitOn ",").filterMap fun x => x.toNat?
  let hook : NanHook := if exactNan then noNanAllowance else mirrorAllowance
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
  let verdicts := sorted t.verdicts
  IO.println s!"isatest_o1_cdna5: {t.records} records ({t.skipped} skipped); decode ok {t.decodeOk}; round trip ok {t.roundTripOk}; verdicts {verdicts.toList}; failures {t.failed}"
  for msg in t.failures do IO.println s!"  {msg}"
  for (k, vs) in sorted t.forms do IO.println s!"  form {k}: {(sorted vs).toList}"
  for (k, n) in sorted t.gaps do IO.println s!"  gap {k}: {n}"
  let noForm := t.noForm.toList.toArray.qsort (fun a b => a.1 < b.1)
  IO.println s!"  no form: {noForm.size} classes, {noForm.foldl (· + ·.2) 0} records"
  if let some fo := failedOut then
    IO.FS.writeFile fo (String.join (t.failedLines.toList.map (· ++ "\n")))
  if let some o := out then
    let j := Json.mkObj [
      ("arch", .str "cdna5"),
      ("results_identity", .str man.resultsIdentity),
      ("corpus_identity", .str man.corpusIdentity),
      ("records", toJson t.records), ("skipped", toJson t.skipped),
      ("decode_ok", toJson t.decodeOk), ("round_trip_ok", toJson t.roundTripOk),
      ("failures", toJson t.failed),
      ("covered_classes", toJson Exec.Table.coveredClasses5),
      ("verdicts", Json.mkObj (verdicts.toList.map fun (k, v) => (k, toJson v))),
      ("forms", nestedJson t.forms), ("native", nestedJson t.native),
      ("coverage", nestedJson t.coverage),
      ("gaps", countsJson t.gaps),
      ("no_form", Json.mkObj (noForm.toList.map fun (k, n) => (toString k, toJson n)))]
    IO.FS.writeFile o (j.pretty ++ "\n")
  if seeded.isSome then
    IO.println s!"seeded {seedArg.getD ""}: {t.seedHits} records of the seeded fault fail, {t.seedOther} other failures"
    return if t.seedHits > 0 && t.seedOther = 0 && t.failed = t.seedHits then 0 else 1
  return if t.failed = 0 then 0 else 1
