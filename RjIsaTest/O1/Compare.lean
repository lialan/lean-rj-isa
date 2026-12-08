-- SPDX-License-Identifier: MIT
import RjIsaTest.O1.State

/-!
# O1 comparison driver

`ExecFn` is the Lean execution under test for one record: the boundary (`callback` or `issue`),
the encoded words and the full pre-state in, the full post-state out. No executor exists yet
(`executor = none`), so every record's verdict is `notStarted`.

Comparison: exact in the comparator's exact modes (2 and 3); in its NaN-allowance modes a
differing VGPR word may still match when the `NanHook` accepts the pair. The default hook accepts
nothing; a unit that implements an executor enables it per class.
-/

namespace RjIsaTest.O1

open RjIsa

/-- The executor under test for a record's boundary. -/
abbrev ExecFn := (c : WaveConfig) → (boundary : String) → Array (BitVec 32) → WaveState c →
  Except String (WaveState c)

/-- No Lean executor yet. -/
def executor : Option ExecFn := none

/-- `(class, mode, recorded word, replayed word)`: may this differing VGPR word compare equal? -/
abbrev NanHook := Nat → Nat → BitVec 32 → BitVec 32 → Bool

def noNanAllowance : NanHook := fun _ _ _ _ => false

inductive Verdict where
  | pass
  | fail (why : String)
  | notStarted
  | error (why : String)

def Verdict.name : Verdict → String
  | .pass => "pass" | .fail _ => "fail" | .notStarted => "not-started" | .error _ => "error"

variable {c : WaveConfig}

/-- First difference between the recorded and the replayed post-state, if any. -/
def compareStates (cmp : Comparator) (hook : NanHook) (r : Rec) (want got : WaveState c) :
    Option String := Id.run do
  if !jeq (Lean.Json.mkObj (frameFields want)) (Lean.Json.mkObj (frameFields got)) then
    return some "frame"
  if !jeq (Lean.Json.mkObj (miscFields want)) (Lean.Json.mkObj (miscFields got)) then
    return some "wave state"
  if want.execError != got.execError then return some "execution error"
  for i in [0:c.sgprBlock] do
    if want.readCell (.sgpr i) != got.readCell (.sgpr i) then return some s!"s{i}"
  for i in [0:16] do
    if want.readCell (.ttmp i) != got.readCell (.ttmp i) then return some s!"ttmp{i}"
  let allowNan := !cmp.exactModes.contains r.mode && cmp.nanModes.contains r.mode
  for reg in [0:c.vgprBlock] do
    for l in [0:c.vgprLanes] do
      let w := want.readCell (.vgpr reg l)
      let g := got.readCell (.vgpr reg l)
      if w != g && !(allowNan && hook r.cls r.mode w g) then return some s!"v{reg} lane {l}"
  return none

def verdict (cmp : Comparator) (hook : NanHook) (exec? : Option ExecFn) (r : Rec)
    (pre post : WaveState c) : Verdict :=
  match exec? with
  | none => .notStarted
  | some f =>
    match f c r.boundary r.words pre with
    | .error e => .error e
    | .ok got =>
      match compareStates cmp hook r post got with
      | none => .pass
      | some d => .fail d

end RjIsaTest.O1
