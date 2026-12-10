-- SPDX-License-Identifier: MIT
import RjIsaTest.Launch.Compare

/-!
# `isatest_launch`

    isatest_launch --fixtures FILE --objects DIR --records DIR [--only NAME]... [--max-notes N]

For every fixture of FILE (`oracle/launch/fixtures.json`, or `oracle/launch/fixtures_cdna5.json`
whose `target` gfx1250 and `device` mi455x select `DeviceConfig.mi455x`): read the object
DIR/<code_object> and the record DIR/<name>.json (decompressed), replay the launch in Lean and
compare (`RjIsaTest.Launch.checkRecord`). Prints one line per fixture (`ok` or `mismatch` with the
first differences) and a summary; exits 1 on any mismatch, missing record or malformed input.
-/

open Lean RjIsaTest.Launch

structure Opts where
  fixtures : String := ""
  objects : String := ""
  records : String := ""
  only : List String := []
  maxNotes : Nat := 12

def parseOpts : List String → Opts → Except String Opts
  | "--fixtures" :: v :: rest, o => parseOpts rest { o with fixtures := v }
  | "--objects" :: v :: rest, o => parseOpts rest { o with objects := v }
  | "--records" :: v :: rest, o => parseOpts rest { o with records := v }
  | "--only" :: v :: rest, o => parseOpts rest { o with only := v :: o.only }
  | "--max-notes" :: v :: rest, o => parseOpts rest { o with maxNotes := v.toNat? |>.getD 12 }
  | [], o => if o.fixtures == "" || o.objects == "" || o.records == "" then
      .error "usage: isatest_launch --fixtures FILE --objects DIR --records DIR [--only NAME]..."
    else .ok o
  | a :: _, _ => .error s!"unknown argument {a}"

def main (args : List String) : IO UInt32 := do
  let o ← IO.ofExcept (parseOpts args {})
  let doc ← IO.ofExcept (Json.parse (← IO.FS.readFile o.fixtures))
  let schema ← IO.ofExcept (doc.getObjValAs? String "schema")
  unless schema == "rjisa-launch-inputs/1" do
    throw (IO.userError s!"{o.fixtures}: schema {schema}")
  let dev ← IO.ofExcept (deviceFor (doc.getObjValAs? String "target").toOption
    (doc.getObjValAs? String "device").toOption)
  let fixtures ← IO.ofExcept ((← IO.ofExcept (doc.getObjVal? "fixtures")).getArr?)
  let fixtures ← IO.ofExcept (fixtures.mapM Fixture.parse)
  let fixtures := if o.only.isEmpty then fixtures else fixtures.filter (o.only.contains ·.name)
  let mut bad := 0
  let mut launched := 0
  let mut rejected := 0
  let mut partials := 0
  let mut waves := 0
  for f in fixtures do
    let recPath := System.FilePath.mk o.records / (f.name ++ ".json")
    unless ← recPath.pathExists do
      IO.println s!"missing {f.name}: no record {recPath}"
      bad := bad + 1
      continue
    let obj ← IO.FS.readBinFile (System.FilePath.mk o.objects / f.codeObject)
    let rec ← IO.ofExcept (Json.parse (← IO.FS.readFile recPath))
    match (checkRecord dev f obj rec).run #[] with
    | .error e =>
      IO.println s!"error {f.name}: {e}"
      bad := bad + 1
    | .ok (v, notes) =>
      if notes.isEmpty then
        let d := if v.detail == "" then "" else s!" ({v.detail})"
        IO.println s!"ok {f.name}: {v.kind}, {v.waves} waves{d}"
        waves := waves + v.waves
        match v.kind with
        | "launched" => launched := launched + 1
        | "partial" => partials := partials + 1
        | _ => rejected := rejected + 1
      else
        bad := bad + 1
        IO.println s!"mismatch {f.name}: {notes.size} differences"
        for n in notes.extract 0 o.maxNotes do
          IO.println s!"  {n}"
  IO.println s!"fixtures: {fixtures.size}, launched: {launched}, rejected: {rejected}, partial: {partials}, waves compared: {waves}, mismatches: {bad}"
  return if bad == 0 then 0 else 1
