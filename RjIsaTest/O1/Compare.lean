-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.State
import RjIsa.Step
import RjIsa.Exec.Table

/-!
# O1 comparison driver

`ExecFn` is the Lean execution under test for one record: the boundary (`callback` or `issue`),
the encoded words and the full pre-state in; `none` when the record's class is not covered,
otherwise the outcome (`RjIsa.Exec.Outcome`): the post-state with the boundary's effects and the
NaN allowances of the words it wrote, or a model gap.

`leanExecutor` runs the cdna4 table (`RjIsa.Exec.Table.forms`): the callback boundary is
`RjIsa.Step.executeInstruction`, the issue boundary `RjIsa.Step.issue` on the record's words.

Comparison: the full post-state (frame, wave fields, execution error, every SGPR, TTMP and VGPR
word) and the effects (`result`, `exec_error`, `halted`, `cancelled`, `trap_entries`,
`sendmsg`, `alu_exceptions`, `step`). Exact in the comparator's exact modes (2 and 3); in its
NaN-allowance modes a differing VGPR word may still match when the `NanHook` accepts it. The
generic hook (`mirrorAllowance`) accepts the recorded word when the replay's arithmetic mirror
result allows it at that cell (`RjIsa.Exec.Allow`, from `RjArith.MirrorOut`); exact outputs
have no allowance, so this is equality for them.
-/

namespace RjIsaTest.O1

open Lean RjIsa

/-- The executor under test for a record's boundary; `none` for an uncovered class. -/
abbrev ExecFn := (c : WaveConfig) → (boundary : String) → Array (BitVec 32) → WaveState c →
  Option (Exec.Outcome c)

/-- The Lean executor over a class table. -/
def leanExecutor (table : Nat → Option Exec.Cdna4.Form := Exec.Table.forms) : ExecFn :=
  fun c b words s =>
    let padded := words ++ Array.replicate (4 - min 4 words.size) 0
    match Decode.decodeWindow padded with
    | .error _ => none
    | .ok (i, _) =>
      if (table i.cls).isNone then none
      else if b == "issue" then some (Step.issue c padded s table)
      else some (Step.executeInstruction c i s table)

/-- The executor under test. -/
def executor : Option ExecFn := some (leanExecutor)

/-- The seeded wrong-write-mask variant: VOP2 `v_add_f32` publishes every lane of the wave
instead of `EXEC & vgpr_write_mask`. Test-only; the production table never sets it. -/
def seededExecutor : ExecFn :=
  leanExecutor (Exec.Table.formsWith (some fun _ => BitVec.allOnes 64))

/-- `(class, mode, replay allowances, cell, recorded word, replayed word)`: may this differing
VGPR word compare equal? -/
abbrev NanHook := Nat → Nat → List Exec.Allow → Cell → BitVec 32 → BitVec 32 → Bool

def noNanAllowance : NanHook := fun _ _ _ _ _ _ => false

/-- The recorded word is in the allowed set of the replay's arithmetic result at that cell. -/
def mirrorAllowance : NanHook := fun _ _ allow x w _ => allow.any fun a => a.cell == x && a.ok w

inductive Verdict where
  | pass
  | fail (why : String)
  | notStarted
  | gap (why : String)
  | error (why : String)

def Verdict.name : Verdict → String
  | .pass => "pass" | .fail _ => "fail" | .notStarted => "not-started" | .gap _ => "gap"
  | .error _ => "error"

variable {c : WaveConfig}

/-- First difference between the recorded and the replayed post-state, if any. -/
def compareStates (cmp : Comparator) (hook : NanHook) (r : Rec) (allow : List Exec.Allow)
    (want got : WaveState c) : Option String := Id.run do
  if !jeq (Lean.Json.mkObj (frameFields want)) (Lean.Json.mkObj (frameFields got)) then
    return some s!"frame: want {(Lean.Json.mkObj (frameFields want)).compress} got {(Lean.Json.mkObj (frameFields got)).compress}"
  if !jeq (Lean.Json.mkObj (miscFields want)) (Lean.Json.mkObj (miscFields got)) then
    return some s!"wave state: want {(Lean.Json.mkObj (miscFields want)).compress} got {(Lean.Json.mkObj (miscFields got)).compress}"
  if want.execError != got.execError then
    return some s!"execution error: want {execErrorName want.execError} got {execErrorName got.execError}"
  for i in [0:c.sgprBlock] do
    if want.readCell (.sgpr i) != got.readCell (.sgpr i) then
      return some s!"s{i}: want {hex32 (want.readCell (.sgpr i))} got {hex32 (got.readCell (.sgpr i))}"
  for i in [0:16] do
    if want.readCell (.ttmp i) != got.readCell (.ttmp i) then return some s!"ttmp{i}"
  let allowNan := !cmp.exactModes.contains r.mode && cmp.nanModes.contains r.mode
  for reg in [0:c.vgprBlock] do
    for l in [0:c.vgprLanes] do
      let w := want.readCell (.vgpr reg l)
      let g := got.readCell (.vgpr reg l)
      if w != g && !(allowNan && hook r.cls r.mode allow (.vgpr reg l) w g) then
        return some s!"v{reg} lane {l}: want {hex32 w} got {hex32 g}"
  return none

/-- The replay's effects in record form. -/
def effectsJson (fx : Exec.Effects) (s : WaveState c) : List (String × Json) :=
  [("result", .str (if fx.result then "ok" else "failed")),
   ("exec_error", .str (execErrorName s.execError)), ("halted", .bool fx.halted),
   ("cancelled", .bool fx.cancelled), ("trap_entries", toJson fx.trapEntries),
   ("sendmsg", toJson (fx.sendmsg.map fun (m, m0) =>
      [hex32 (BitVec.ofNat 32 m), hex32 (BitVec.ofNat 32 m0)])),
   ("alu_exceptions", toJson (fx.aluExceptions.map fun e => hex32 (BitVec.ofNat 32 e))),
   ("step", .bool fx.step)]

/-- First difference between the recorded and the replayed effects, if any. -/
def compareEffects (r : Rec) (fx : Exec.Effects) (got : WaveState c) : Option String := Id.run do
  let rec_ := r.json.getObjValD "effects"
  for (k, v) in effectsJson fx got do
    let w := rec_.getObjValD k
    if !jeq w v then return some s!"effects.{k}: want {w.compress} got {v.compress}"
  return none

def verdict (cmp : Comparator) (hook : NanHook) (exec? : Option ExecFn) (r : Rec)
    (pre post : WaveState c) : Verdict :=
  match exec? with
  | none => .notStarted
  | some f =>
    match f c r.boundary r.words pre with
    | none => .notStarted
    | some (.gap g) => .gap g.reason
    | some (.done got fx allow) =>
      match compareStates cmp hook r allow post got with
      | some d => .fail d
      | none =>
        match compareEffects r fx got with
        | some d => .fail d
        | none => .pass

end RjIsaTest.O1
