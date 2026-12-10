-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.Cdna5MemCompare
import RjIsaTest.O1.Cdna5Results

/-!
`isatest_o1_mem_cdna5`: replay cdna5 (gfx1250) O1 memory records (`docs/memory_oracle.md`,
"cdna5 (gfx1250)") on the Lean model.

For every record of every shard:
1. identity: the record is a cdna5 record of the manifest's corpus; every manifest shard is
   replayed and has the manifest's record count (unless `--partial`/`--subset`); a shard the
   manifest does not list is refused;
2. decode: the Lean gfx1250 decoder decodes the record's words to its class, size and
   disassembly;
3. register round trip, both boundaries: the gfx1250 wave configuration validates with the
   recorded arithmetic flags; the pre-state and the issue boundary's post-state render back to
   the record (`RjIsaTest.O1.Cdna5.roundTrip`, memory misc keys), and the callback boundary's
   post side, diff and execution error from the same pre-state
   (`RjIsaTest.O1.Cdna5.Mem.callbackRoundTrip`);
4. memory round trip (`RjIsaTest.O1.Cdna5.Mem.memRoundTrip`): `mem`, both boundaries' memory
   parts and effects, the LDS window / scratch / apertures through `WaveState`, pipeline fields
   at reset, empty `load_mismatch`, page and LDS images, the `deferred` structure;
5. verdicts: at the callback boundary `verdictCallback` (a class without a form is a `gap`, reason
   `no form`, never a failure) on the pre-state with the case's memory setup and, on a deferred
   gate, its cluster placement; at the issue boundary `issueVerdict` and for the deferred
   transaction `deferredVerdict` (`RjIsaTest/O1/Cdna5MemIssue.lean`: `not-started` until the
   cdna5 memory pipeline exists); for a tensor class (`tensorClasses`, exactly the records whose
   callback request is `other`) the tensor DMA's `tensorVerdict`
   (`RjIsaTest/O1/Cdna5MemTensor.lean`: `not-started` until the tensor DMA exists). Cells are
   tallied per form key `class boundary mMODE path` as in `isatest_o1_cdna5`
   (`RjIsaTest.O1.Cdna5.Tally`; the deferred transaction under boundary `deferred`, the tensor
   DMA under `tensor`), so `tools/o1_cdna5/o1.py` reads both results alike; `verdicts` counts
   `boundary:verdict`, `families` the records per record family and how many round-trip.

Exit status 1 on any identity, decode, round-trip or comparison failure (a `fail` or `error`
verdict at any boundary).

Usage: isatest_o1_mem_cdna5 --manifest FILE --comparator FILE [--results FILE] [--partial]
  [--subset] [--classes LIST] [--no-nan-allowance] [--nan-classes LIST] [--failed FILE]
  SHARD.jsonl...
(`--no-nan-allowance` / `--nan-classes` as in `isatest_o1_cdna5`: `RjIsaTest.O1.Cdna5.nanHookOf`.)
-/

open Lean RjIsa RjIsaTest.O1 RjIsaTest.O1.Mem RjIsaTest.O1.Cdna5 RjIsaTest.O1.Cdna5.Mem

/-- The decode step: the record's class, and the Lean decode of its words. -/
def checkDecodes (r : Rec) : Except String Unit := do
  unless r.decodeId == r.cls do throw s!"record class {r.cls} decoded as {r.decodeId}"
  checkDecode r.words (← r.json.getObjVal? "decode")

/-- The record's callback, issue, (deferred gate) deferred and (tensor class) tensor verdicts; a
tensor class is exactly a record whose callback request is the `other` request. -/
def memVerdicts (cmp : Comparator) (hook : NanHook) (table : Table) (j : Json) (r : Rec)
    {c : WaveConfig} (pre : WaveState c) :
    Except String (Verdict × Verdict × Option Verdict × Option Verdict) := do
  let m ← parseMemRec j
  let tensor := tensorClasses.contains r.cls
  unless tensor == (m.callback.requestTag == otherTag) do
    throw s!"callback request tag {m.callback.requestTag} on class {r.cls}"
  let cb ← Rec.parse (← callbackView j)
  let preM := withSetup j pre m.setup
  let postCb ← Cdna5.postState c cb preM true
  let postIs ← Cdna5.postState c r preM true
  let deferred := (j.getObjVal? "deferred").toOption
  pure (verdictCallback cmp hook table cb m.callback.requestTag m.callback.request preM postCb,
    issueVerdict cmp hook table r m preM postIs,
    deferred.map fun d => deferredVerdict cmp hook table r m d preM,
    if tensor then some (tensorVerdict cmp hook table r cb m preM postCb postIs) else none)

def checkRecord (man : Manifest) (cmp : Comparator) (table : Table) (hook : NanHook) (t : Tally)
    (where_ : String) (j : Json) : Tally := Id.run do
  let mut t := { t with records := t.records + 1 }
  match Rec.parse j with
  | .error e => return t.fail s!"{where_}: unparsable record: {e}"
  | .ok r =>
    let fam := (j.getObjValAs? String "family").toOption.getD "?"
    let tag := s!"{where_} class {r.cls} #{r.index} {r.control}"
    let (n0, ok0) := t.families.getD fam (0, 0)
    t := { t with families := t.families.insert fam (n0 + 1, ok0) }
    if (j.getObjValAs? String "arch").toOption != some "cdna5" then
      return t.fail s!"{tag}: not a cdna5 record"
    if r.corpus != man.corpusIdentity then
      return t.fail s!"{tag}: corpus identity {r.corpus} != manifest {man.corpusIdentity}"
    match checkDecodes r with
    | .error e => t := t.fail s!"{tag}: {e}"
    | .ok () => t := { t with decodeOk := t.decodeOk + 1 }
    let path := match decodeFirst r.words with
      | .ok (d, _) => pathOf d
      | .error _ => "execute_impl"
    match Cdna5.configOf r with
    | .error e => return t.fail s!"{tag}: config: {e}"
    | .ok vc =>
      match Cdna5.roundTrip vc.1 r true with
      | .error e => return t.fail s!"{tag}: issue round trip: {e}"
      | .ok (pre, _) =>
        if let .error e := (do callbackRoundTrip (← Rec.parse (← callbackView j)) pre) then
          return t.fail s!"{tag}: callback round trip: {e}"
        t := { t with roundTripOk := t.roundTripOk + 1 }
        match memRoundTrip j r pre with
        | .error e => return t.fail s!"{tag}: memory round trip: {e}"
        | .ok () =>
          let (n1, ok1) := t.families.getD fam (0, 0)
          t := { t with memRoundTripOk := t.memRoundTripOk + 1,
                        families := t.families.insert fam (n1, ok1 + 1) }
        match memVerdicts cmp hook table j r pre with
        | .error e => return t.fail s!"{tag}: verdict: {e}"
        | .ok (vc, vi, vd, vt) =>
          let cbFx := (j.getObjVal? "callback" >>= (·.getObjVal? "effects")).toOption.getD .null
          let isFx := j.getObjValD "effects"
          let cells : List (String × Verdict × Json) :=
            [("callback", vc, cbFx), ("issue", vi, isFx)] ++
              (vd.map fun v => [("deferred", v, isFx)]).getD [] ++
              (vt.map fun v => [("tensor", v, isFx)]).getD []
          for (b, v, fx) in cells do
            t := { t with verdicts := bump t.verdicts s!"{b}:{v.name}" }
            t := t.cell r.cls (formKey r.cls b r.mode path) v (nativeOf fx)
              (coverageFlags r fx pre)
            match v with
            | .fail d | .error d =>
              t := t.fail s!"{tag}: {b} {v.name}: {d}"
              t := { t with failedLines := t.failedLines.push j.compress }
            | _ => pure ()
          return t

def main (args : List String) : IO UInt32 := do
  let exactNan := args.contains "--no-nan-allowance"
  let subset := args.contains "--subset"
  let partialRun := args.contains "--partial" || subset
  let (nanArg, args) := takeOpt "--nan-classes" args
  let args := args.filter fun a =>
    a != "--no-nan-allowance" && a != "--subset" && a != "--partial"
  let rec parse (as : List String) (m c o fo cl : Option String) (fs : Array String) :
      Option String × Option String × Option String × Option String × Option String ×
        Array String :=
    match as with
    | "--manifest" :: v :: rest => parse rest (some v) c o fo cl fs
    | "--comparator" :: v :: rest => parse rest m (some v) o fo cl fs
    | "--results" :: v :: rest => parse rest m c (some v) fo cl fs
    | "--failed" :: v :: rest => parse rest m c o (some v) cl fs
    | "--classes" :: v :: rest => parse rest m c o fo (some v) fs
    | f :: rest => parse rest m c o fo cl (fs.push f)
    | [] => (m, c, o, fo, cl, fs)
  let (some mPath, some cPath, out, failedOut, classesArg, files) :=
      parse args none none none none none #[]
    | IO.eprintln
        "usage: isatest_o1_mem_cdna5 --manifest FILE --comparator FILE [--results FILE] [--partial] [--subset] [--classes LIST] [--no-nan-allowance] [--nan-classes LIST] [--failed FILE] SHARD..."
      return 2
  let only : Option (List Nat) := classesArg.map parseIds
  let hook : NanHook := nanHookOf exactNan (nanArg.map parseIds)
  let man ← IO.ofExcept (Manifest.parse (← IO.ofExcept (Json.parse (← IO.FS.readFile mPath))))
  let cmpJ ← IO.ofExcept (Json.parse (← IO.FS.readFile cPath))
  let cmp ← IO.ofExcept (Comparator.parse cmpJ)
  let mut t : Tally := {}
  -- The comparator must be the cdna5 memory one (it compares the callback request).
  let keys := (cmpJ.getObjValAs? (Array String) "compare").toOption.getD #[]
  unless (cmpJ.getObjValAs? String "arch").toOption == some "cdna5" &&
      keys.contains "callback.request" do
    t := t.fail s!"{cPath}: not the cdna5 memory comparator"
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
      | .ok j => t := checkRecord man cmp Exec.Table.forms5 hook t s!"{name}:{k}" j
  unless partialRun do
    for sh in man.shards do
      unless seen.contains sh.path do t := t.fail s!"manifest shard {sh.path} not replayed"
  let fams := t.families.toList.toArray.qsort (fun a b => a.1 < b.1)
  IO.println s!"isatest_o1_mem_cdna5: {t.records} records ({t.skipped} skipped); decode ok {t.decodeOk}; register round trip ok {t.roundTripOk}; memory round trip ok {t.memRoundTripOk}; verdicts {(sortedPairs t.verdicts).toList}; failures {t.failed}"
  for (f, (n, ok)) in fams do IO.println s!"  family {f}: {ok}/{n} round-trip"
  t.print
  if let some fo := failedOut then
    IO.FS.writeFile fo (String.join (t.failedLines.toList.map (· ++ "\n")))
  if let some o := out then
    let extra := [("memory_round_trip_ok", toJson t.memRoundTripOk),
      ("families", Json.mkObj (fams.toList.map fun (k, (n, ok)) =>
        (k, Json.mkObj [("records", toJson n), ("round_trip_ok", toJson ok)])))]
    IO.FS.writeFile o ((t.json man extra).pretty ++ "\n")
  return if t.failed = 0 then 0 else 1
