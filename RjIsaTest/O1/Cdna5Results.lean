-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.Cdna5Compare

/-!
# cdna5 O1 replay results

The counters `isatest_o1_cdna5` and `isatest_o1_mem_cdna5` share, so that
`tools/o1_cdna5/o1.py` reads both results alike: per form key `class boundary mMODE path` the
verdict counts (`forms`), the native outcomes (`native`), the comparator coverage of the passing
records (`coverage`) and the gap reasons (`cell_gaps`).
-/

namespace RjIsaTest.O1.Cdna5

open Lean RjIsa RjIsaTest.O1

/-- Counters of one key. -/
abbrev Counts := Std.HashMap String Nat

def bump (m : Counts) (k : String) (n : Nat := 1) : Counts := m.insert k (m.getD k 0 + n)

def bumpIn (m : Std.HashMap String Counts) (k v : String) (n : Nat := 1) :
    Std.HashMap String Counts :=
  m.insert k (bump (m.getD k {}) v n)

def sortedPairs {α : Type} (m : Std.HashMap String α) : Array (String × α) :=
  m.toList.toArray.qsort (fun a b => a.1 < b.1)

def countsJson (m : Counts) : Json :=
  Json.mkObj ((sortedPairs m).toList.map fun (k, v) => (k, toJson v))

def nestedJson (m : Std.HashMap String Counts) : Json :=
  Json.mkObj ((sortedPairs m).toList.map fun (k, v) => (k, countsJson v))

/-- The form key of a record's cell. -/
def formKey (cls : Nat) (boundary : String) (mode : Nat) (path : String) : String :=
  s!"{cls} {boundary} m{mode} {path}"

/-- The native outcome of a boundary's effects: `success` or the execution error. -/
def nativeOf (fx : Json) : String :=
  match (fx.getObjValAs? String "exec_error").toOption with
  | some "none" => "success"
  | some e => e
  | none => "?"

/-- Coverage flags of a record at a boundary (`fx`: its effects): what its pre-state and native
effects exercise. -/
def coverageFlags (r : Rec) (fx : Json) {c : WaveConfig} (pre : WaveState c) : List String :=
  let ub := ((fx.getObjValAs? Nat "isa_diagnostics").toOption.getD 0) > 0
  let err := (fx.getObjValAs? String "exec_error").toOption.getD "none" != "none"
  [("msb", vgprMsbOfMode pre.mode != 0), ("latch", pre.ext.setregVgprMsbHazard),
   ("exec_hi", pre.exec >>> 32 != 0), ("vcc_hi", pre.vcc >>> 32 != 0),
   ("trap_ctrl", pre.ext.gfx12TrapCtrl != 0), ("ub", ub), ("exec_error", err),
   ("sequence", r.boundary == "sequence")].filterMap fun (k, b) => if b then some k else none

/-- The class id of a record line without parsing it (`"class":N,`). -/
def classOfLine (line : String) : Option Nat := do
  let rest ← (line.splitOn "\"class\":")[1]?
  (String.ofList (rest.toList.takeWhile Char.isDigit)).toNat?

/-- The last path component. -/
def baseName (p : String) : String := (p.splitOn "/").getLast!

/-- A comma-separated class list (`--classes`, `--nan-classes`). -/
def parseIds (s : String) : List Nat := (s.splitOn ",").filterMap fun x => x.toNat?

/-- The value of the first `flag VALUE` pair of `args`, and `args` without it. -/
def takeOpt (flag : String) : List String → Option String × List String
  | f :: v :: rest =>
    if f == flag then (some v, rest)
    else let (o, r) := takeOpt flag (v :: rest); (o, f :: r)
  | as => (none, as)

/-- The replay's NaN hook (`tools/o1_cdna5/o1.py` passes each family's `nan_allowance`):
exact with `--no-nan-allowance`; with `--nan-classes LIST` the allowance hook for the listed
classes and exact comparison for the others; else the allowance hook for every class. -/
def nanHookOf (exact : Bool) (only : Option (List Nat)) : NanHook :=
  if exact then noNanAllowance else
  match only with
  | none => mirrorAllowance
  | some cs => fun cls m al x w g => cs.contains cls && mirrorAllowance cls m al x w g

/-- The replay's counters. -/
structure Tally where
  records : Nat := 0
  skipped : Nat := 0
  decodeOk : Nat := 0
  roundTripOk : Nat := 0
  memRoundTripOk : Nat := 0
  /-- `verdict` (ALU) or `boundary:verdict` (memory) → records. -/
  verdicts : Counts := {}
  failures : Array String := #[]
  failed : Nat := 0
  /-- Form key → verdict → records, for classes with a form. -/
  forms : Std.HashMap String Counts := {}
  /-- Form key → native outcome (`success` or the execution error) → records. -/
  native : Std.HashMap String Counts := {}
  /-- Form key → coverage flag → passing records with it. -/
  coverage : Std.HashMap String Counts := {}
  /-- class → records of a class without a form. -/
  noForm : Std.HashMap Nat Nat := {}
  /-- `class: reason` → gaps of a class with a form. -/
  gaps : Counts := {}
  /-- Form key → gap reason → gaps (the reasons per cell, for decided-gap evidence). -/
  cellGaps : Std.HashMap String Counts := {}
  /-- Memory: record family → records, records that round-trip. -/
  families : Std.HashMap String (Nat × Nat) := {}
  /-- Seeded run: failures of the seeded class, failures of other classes. -/
  seedHits : Nat := 0
  seedOther : Nat := 0
  failedLines : Array String := #[]

def Tally.fail (t : Tally) (msg : String) : Tally :=
  { t with failed := t.failed + 1,
           failures := if t.failures.size < 30 then t.failures.push msg else t.failures }

/-- Count one verdict of a cell: a class without a form only in `noForm`; any other verdict
but `not-started` under its form key with the native outcome, the coverage flags of a pass and
the reason of a gap. -/
def Tally.cell (t : Tally) (cls : Nat) (key : String) (v : Verdict) (native : String)
    (flags : List String) : Tally := Id.run do
  let mut t := t
  match v with
  | .notStarted => return t
  | .gap g =>
    if g == RjIsaTest.O1.Cdna5.noForm then
      return { t with noForm := t.noForm.insert cls (t.noForm.getD cls 0 + 1) }
    t := { t with gaps := bump t.gaps s!"{cls}: {g}", cellGaps := bumpIn t.cellGaps key g }
  | .pass => for f in flags do t := { t with coverage := bumpIn t.coverage key f }
  | _ => pure ()
  return { t with forms := bumpIn t.forms key v.name, native := bumpIn t.native key native }

/-- The results object (`--results`). -/
def Tally.json (t : Tally) (man : Manifest) (extra : List (String × Json)) : Json :=
  let noForm := t.noForm.toList.toArray.qsort (fun a b => a.1 < b.1)
  Json.mkObj ([
    ("arch", .str "cdna5"),
    ("results_identity", .str man.resultsIdentity),
    ("corpus_identity", .str man.corpusIdentity),
    ("records", toJson t.records), ("skipped", toJson t.skipped),
    ("decode_ok", toJson t.decodeOk), ("round_trip_ok", toJson t.roundTripOk),
    ("failures", toJson t.failed),
    ("covered_classes", toJson Exec.Table.coveredClasses5),
    ("verdicts", countsJson t.verdicts),
    ("forms", nestedJson t.forms), ("native", nestedJson t.native),
    ("coverage", nestedJson t.coverage),
    ("gaps", countsJson t.gaps), ("cell_gaps", nestedJson t.cellGaps),
    ("no_form", Json.mkObj (noForm.toList.map fun (k, n) => (toString k, toJson n)))] ++ extra)

/-- The verdict-independent summary lines. -/
def Tally.print (t : Tally) : IO Unit := do
  for msg in t.failures do IO.println s!"  {msg}"
  for (k, vs) in sortedPairs t.forms do IO.println s!"  form {k}: {(sortedPairs vs).toList}"
  for (k, n) in sortedPairs t.gaps do IO.println s!"  gap {k}: {n}"
  IO.println s!"  no form: {t.noForm.size} classes, {t.noForm.fold (fun a _ n => a + n) 0} records"

#guard classOfLine "{\"v\":1,\"arch\":\"cdna5\",\"corpus\":\"x\",\"class\":597,\"m\":1}" == some 597
#guard formKey 292 "issue" 7 "modifier:dpp" == "292 issue m7 modifier:dpp"
#guard takeOpt "--nan-classes" ["a", "--nan-classes", "1,2", "b"] == (some "1,2", ["a", "b"])
#guard takeOpt "--nan-classes" ["a", "--nan-classes"] == (none, ["a", "--nan-classes"])
#guard parseIds "725,,3" == [725, 3]

end RjIsaTest.O1.Cdna5
