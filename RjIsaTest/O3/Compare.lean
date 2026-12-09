-- SPDX-License-Identifier: MIT
import RjIsaTest.O3.Machine

/-!
# O3 comparison

The comparator options (`oracle/kernel/comparator.json`) list the outcome and wave members each
comparison looks at:

* `machine`: a machine's `Result` against a fixture's recording. Waves are matched by
  `(dispatch, workgroup, wave)`; every listed member of every matched wave, a missing wave and an
  extra wave are mismatches; every region the recording observes must come back with the same
  final bytes.
* `relational`: one recording against another of the same launch inputs (a relational fixture
  against its deterministic reference): the same rules, with the members that the schedule may
  not change.

Members are compared on their rendered JSON (`Recording.render`), so a member means the same in
the comparator options, the recording and `tools/kernel/o3.py`.
-/

namespace RjIsaTest.O3

open Lean

structure Rules where
  outcome : Array String
  wave : Array String

structure Comparator where
  machine : Rules
  relational : Rules

def comparatorSchema : String := "lean-rj-isa/o3-comparator/v1"

def outcomeMembers : Array String :=
  #["engine", "exit_code", "exit_message", "any_cu_active_after", "signal_after",
    "waves_dispatched", "waves_halted", "waves_cancelled", "waves_resident", "traps", "exec_errors",
    "wgs_per_xcd"]

def waveMembers : Array String :=
  #["wg_coord", "placement", "seq", "end", "exec_error", "traps", "insts", "wf_size", "num_sgprs",
    "num_vgprs", "accum_base", "pc", "exec", "vcc", "flat_scratch", "m0", "status", "mode",
    "trapsts", "ttmp", "sgpr", "vgpr"]

def Rules.parse (j : Json) : Except String Rules := do
  let o ← (← arr j "outcome").mapM (·.getStr?)
  let w ← (← arr j "wave").mapM (·.getStr?)
  for m in o do unless outcomeMembers.contains m do throw s!"unknown outcome member {m}"
  for m in w do unless waveMembers.contains m do throw s!"unknown wave member {m}"
  unless (← str j "memory") == "observed" do throw "memory rule must be observed"
  return { outcome := o, wave := w }

def Comparator.parse (j : Json) : Except String Comparator := do
  unless (← str j "schema") == comparatorSchema do throw s!"not an {comparatorSchema} file"
  return { machine := ← Rules.parse (← field j "machine"),
           relational := ← Rules.parse (← field j "relational") }

/-- Mismatches of one comparison (all counted, the first `keep` described). -/
structure Diffs where
  count : Nat := 0
  shown : Array String := #[]

def Diffs.add (d : Diffs) (msg : String) (keep : Nat := 12) : Diffs :=
  { count := d.count + 1, shown := if d.shown.size < keep then d.shown.push msg else d.shown }

def member (j : Json) (k : String) : String := (j.getObjValD k).compress

/-- The first differing word of two word arrays (`[register][lane]` for VGPRs). -/
def firstWord (a b : Array (BitVec 32)) : Option Nat :=
  (List.range (max a.size b.size)).find? fun i => a[i]? != b[i]?

def describeWords (what : String) (want got : Array (BitVec 32)) : String :=
  if want.size != got.size then s!"{what}: {want.size} words expected, {got.size}"
  else match firstWord want got with
    | some i => s!"{what}[{i}]: expected {hex32 want[i]!}, got {hex32 got[i]!}"
    | none => s!"{what}: equal"

def describeVgprs (want got : Array (Array (BitVec 32))) : String :=
  if want.size != got.size then s!"vgpr: {want.size} registers expected, {got.size}"
  else match (List.range want.size).find? (fun r => want[r]! != got[r]!) with
    | some r => describeWords s!"vgpr[{r}] lane" want[r]! got[r]!
    | none => "vgpr: equal"

def compareWave (rules : Rules) (d : Diffs) (want got : WaveRec) : Diffs := Id.run do
  let jw := want.render
  let jg := got.render
  let mut d := d
  for m in rules.wave do
    if member jw m != member jg m then
      let why := match m with
        | "vgpr" => describeVgprs want.vgpr got.vgpr
        | "sgpr" => describeWords "sgpr" want.sgpr got.sgpr
        | "ttmp" => describeWords "ttmp" want.ttmp got.ttmp
        | _ => s!"{m}: expected {member jw m}, got {member jg m}"
      d := d.add s!"wave {want.key}: {why}"
  return d

def byteDiff (want got : ByteArray) : String :=
  if want.size != got.size then s!"{want.size} bytes expected, {got.size}"
  else match (List.range want.size).find? (fun i => want.get! i != got.get! i) with
    | some i => s!"byte {i}: expected {want.get! i}, got {got.get! i}"
    | none => "equal"

/-- Compare waves, outcome and observed memory. `wl`/`gl`: the launches the `unchanged` regions
resolve against. -/
def compareParts (rules : Rules) (wl gl : Launch) (wo go : Outcome) (ww gw : Array WaveRec)
    (wm gm : Array FinalRegion) : Diffs := Id.run do
  let mut d : Diffs := {}
  let jo := wo.render
  let jg := go.render
  for m in rules.outcome do
    if member jo m != member jg m then
      d := d.add s!"outcome {m}: expected {member jo m}, got {member jg m}"
  let mut got : Std.HashMap WaveKey WaveRec := {}
  for w in gw do
    if got.contains w.key then d := d.add s!"wave {w.key}: reported twice"
    got := got.insert w.key w
  let mut seen : Std.HashSet WaveKey := {}
  for w in ww do
    seen := seen.insert w.key
    match got.get? w.key with
    | none => d := d.add s!"wave {w.key}: missing"
    | some g => d := compareWave rules d w g
  for w in gw do
    unless seen.contains w.key do d := d.add s!"wave {w.key}: unexpected"
  for r in wm do
    match gm.find? (·.name == r.name) with
    | none => d := d.add s!"memory {r.name}: not returned"
    | some g =>
      match wl.finalBytes? r, gl.finalBytes? g with
      | some a, some b =>
        unless bytesEq a b do d := d.add s!"memory {r.name}: {byteDiff a b}"
      | _, _ => d := d.add s!"memory {r.name}: no initial bytes for an unchanged region"
  for g in gm do
    unless wm.any (·.name == g.name) do d := d.add s!"memory {g.name}: not observed by the recording"
  return d

/-- A machine's result against a recording. -/
def compareMachine (c : Comparator) (rec : Recording) (r : Result) : Diffs :=
  compareParts c.machine rec.launch rec.launch rec.outcome r.outcome rec.waves r.waves rec.memory
    r.memory

/-- A relational fixture's recording against its reference. -/
def compareRelational (c : Comparator) (ref rec : Recording) : Diffs :=
  compareParts c.relational ref.launch rec.launch ref.outcome rec.outcome ref.waves rec.waves
    ref.memory rec.memory

/-- Launch members that differ between two launches, the configuration aside: a relational
fixture must have its reference's code, memory, dispatches, signal, scratch and priming. -/
def launchInputDiffs (a b : Launch) : Array String :=
  let ja := a.render
  let jb := b.render
  #["target", "driver", "code", "memory", "dispatches", "signal", "scratch", "prime"].filter
    fun m => member ja m != member jb m

/-- The recording's own observation as a machine result. -/
def Recording.result (r : Recording) : Result :=
  { outcome := r.outcome, waves := r.waves, memory := r.memory }

end RjIsaTest.O3
