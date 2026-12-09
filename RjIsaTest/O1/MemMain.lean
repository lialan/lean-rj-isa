-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Core
import RjIsaTest.O1.MemIssue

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
5. verdicts, per boundary: at the callback boundary a class with a form in the Lean table
   (`RjIsa.Exec.Table.memClasses`) runs `Step.executeInstruction` on the pre-state with the
   record's memory setup and compares the full register post-state, the effects and the handed-over
   request, tag and every `exact` field (`MemCompare.verdictMemCallback`); other classes are
   `not-started`. At the issue boundary the same classes run `RjIsa.Mem.Issue.issue` on the
   pre-state with the record's memory and compare the post-state, the effects and the whole
   memory part (`MemIssue.verdictMemIssue`); other classes are `not-started`. Verdicts are
   counted per boundary, per class, per control variant and per class, variant and issue outcome
   (`--results`: `verdicts`, `classes`, `controls`, `outcomes`, the gap reasons per class
   (`gaps`), and `mem_classes`, the classes with a form; `tools/isarec/mem_verdicts.py` checks
   them).

Exit status 1 on any failure, including a callback or issue `fail` or `error` (a mismatch);
gaps are counted, not failures (`tools/isarec/mem_verdicts.py` allows only decided ones).

Usage: isatest_o1_mem --manifest FILE --comparator FILE [--results FILE] [--partial] [--subset]
  SHARD.jsonl...   (shards decompressed; `NAME.jsonl` is manifest shard `NAME.jsonl.gz`)
-/

open Lean RjIsa RjIsaTest.O1 RjIsaTest.O1.Mem

structure Tally where
  records : Nat := 0
  decodeOk : Nat := 0
  roundTripOk : Nat := 0
  memRoundTripOk : Nat := 0
  /-- `boundary:verdict` → records. -/
  verdicts : Std.HashMap String Nat := {}
  /-- class → `boundary:verdict` → records. -/
  classes : Std.HashMap Nat (Std.HashMap String Nat) := {}
  /-- `class/variant` (the control's variant, before `/`) → `boundary:verdict` → records. -/
  controls : Std.HashMap String (Std.HashMap String Nat) := {}
  /-- `class/variant/outcome` (the record's issue outcome, `MemIssue.outcomeOf`) →
  `issue:verdict` → records. -/
  outcomes : Std.HashMap String (Std.HashMap String Nat) := {}
  /-- class → `boundary: reason` of a gap → records. -/
  gaps : Std.HashMap Nat (Std.HashMap String Nat) := {}
  /-- family → (records, fully round-tripped records). -/
  families : Std.HashMap String (Nat × Nat) := {}
  failures : Array String := #[]
  failed : Nat := 0

def Tally.fail (t : Tally) (msg : String) : Tally :=
  { t with failed := t.failed + 1,
           failures := if t.failures.size < 30 then t.failures.push msg else t.failures }

/-- A listed message that is not a failure (a gap). -/
def Tally.note (t : Tally) (msg : String) : Tally :=
  { t with failures := if t.failures.size < 30 then t.failures.push msg else t.failures }

def bump (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat :=
  m.insert k (m.getD k 0 + 1)

/-- Count a gap of class `cls` at `boundary` by its reason. -/
def Tally.gap (t : Tally) (cls : Nat) (boundary reason : String) : Tally :=
  { t with gaps := t.gaps.insert cls (bump (t.gaps.getD cls {}) s!"{boundary}: {reason}") }

/-- Count one record's callback and issue verdicts and its issue outcome. -/
def Tally.verdict (t : Tally) (r : Rec) (cb is : Verdict) (outcome : String) : Tally :=
  let ks := [s!"callback:{cb.name}", s!"issue:{is.name}"]
  let variant := (r.control.splitOn "/").headD r.control
  let ck := s!"{r.cls}/{variant}"
  let ok := s!"{ck}/{outcome}"
  { t with
    verdicts := ks.foldl bump t.verdicts
    classes := t.classes.insert r.cls (ks.foldl bump (t.classes.getD r.cls {}))
    controls := t.controls.insert ck (ks.foldl bump (t.controls.getD ck {}))
    outcomes := t.outcomes.insert ok (bump (t.outcomes.getD ok {}) s!"issue:{is.name}") }

/-- The record's verdicts and issue outcome: callback (`verdictMemCallback` on the pre-state with
the record's memory setup) and issue (`verdictMemIssue` on the issue pre-state). -/
def memVerdicts (cmp : Comparator) (j : Json) (r : Rec) {c : WaveConfig} (pre : WaveState c) :
    Except String (Verdict × Verdict × String) := do
  let m ← MemRec.parse j
  let cb ← Rec.parse (← callbackView j)
  let preM := withMem pre m.setup
  let post ← postState c cb preM
  let preI := withIssue pre m.setup
  let postI ← postState c r preI
  pure (verdictMemCallback cmp mirrorAllowance leanExecutor cb m.callback.requestTag
    m.callback.request preM post,
    verdictMemIssue cmp mirrorAllowance Exec.Table.forms r m preI postI,
    outcomeOf m.issue m.issueEffects)

def verdictDetail : Verdict → String
  | .fail d | .gap d | .error d => d
  | _ => ""

def countsJson (m : Std.HashMap String Nat) : Json :=
  Json.mkObj ((m.toList.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (k, v) => (k, toJson v))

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

def checkRecord (m : Manifest) (cmp : Comparator) (t : Tally) (where_ : String) (j : Json) :
    Tally := Id.run do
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
        match memVerdicts cmp j r pre with
        | .error e => return t.fail s!"{tag}: verdict: {e}"
        | .ok (vc, vi, outcome) =>
          t := t.verdict r vc vi outcome
          match vc with
          | .fail d | .error d => t := t.fail s!"{tag}: callback {vc.name}: {d}"
          | .gap d => t := (t.note s!"{tag}: callback gap: {d}").gap r.cls "callback" d
          | _ => pure ()
          match vi with
          | .fail d | .error d => t := t.fail s!"{tag}: issue {vi.name}: {d}"
          | .gap d => t := (t.note s!"{tag}: issue gap: {d}").gap r.cls "issue" d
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
      | .ok j => t := checkRecord man cmp t s!"{name}:{k}" j
  unless partialRun do
    for sh in man.shards do
      unless seen.contains sh.path do t := t.fail s!"manifest shard {sh.path} not replayed"
  let verdicts := t.verdicts.toList.toArray.qsort (fun a b => a.1 < b.1)
  let fams := t.families.toList.toArray.qsort (fun a b => a.1 < b.1)
  IO.println s!"isatest_o1_mem: {t.records} records; decode ok {t.decodeOk}; register round trip ok {t.roundTripOk}; memory round trip ok {t.memRoundTripOk}; verdicts {verdicts.toList}; failures {t.failed}"
  for (f, (n, ok)) in fams do IO.println s!"  family {f}: {ok}/{n} round-trip"
  let classes := t.classes.toList.toArray.qsort (fun a b => a.1 < b.1)
  for (cls, vs) in classes do
    if vs.toList.any fun (k, _) =>
        (k.startsWith "callback:" && k != "callback:not-started") ||
        (k.startsWith "issue:" && k != "issue:not-started") then
      IO.println s!"  class {cls}: {(countsJson vs).compress}"
  for msg in t.failures do IO.println s!"  {msg}"
  if let some o := out then
    let j := Json.mkObj [
      ("results_identity", .str man.resultsIdentity),
      ("corpus_identity", .str man.corpusIdentity),
      ("records", toJson t.records), ("decode_ok", toJson t.decodeOk),
      ("round_trip_ok", toJson t.roundTripOk), ("memory_round_trip_ok", toJson t.memRoundTripOk),
      ("failures", toJson t.failed),
      ("mem_classes", toJson RjIsa.Exec.Table.memClasses),
      ("verdicts", Json.mkObj (verdicts.toList.map fun (k, v) => (k, toJson v))),
      ("classes", Json.mkObj (classes.toList.map fun (k, v) => (toString k, countsJson v))),
      ("controls", Json.mkObj ((t.controls.toList.toArray.qsort (fun a b => a.1 < b.1)).toList.map
        fun (k, v) => (k, countsJson v))),
      ("outcomes", Json.mkObj ((t.outcomes.toList.toArray.qsort (fun a b => a.1 < b.1)).toList.map
        fun (k, v) => (k, countsJson v))),
      ("gaps", Json.mkObj ((t.gaps.toList.toArray.qsort (fun a b => a.1 < b.1)).toList.map
        fun (k, v) => (toString k, countsJson v))),
      ("families", Json.mkObj (fams.toList.map fun (k, (n, ok)) =>
        (k, Json.mkObj [("records", toJson n), ("round_trip_ok", toJson ok)])))]
    IO.FS.writeFile o (j.pretty ++ "\n")
  return if t.failed = 0 then 0 else 1
