-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Guard
import RjIsa.Exec.Event
import RjIsa.Decode.Core
import RjArith.Core.Frame

/-!
# Instruction bodies

The execution model of plan §2.8 for whole instructions. An instruction body is a read program
over the wave's locations (`RjIsa.Operand.Rd`) that ends in one of

* a `Result`: the writes in native order (`Write`), the ALU exception causes it raises
  (`raise_alu_causes`, a wave field outside the register cells), the NaN freedom of the words
  it wrote (`Allow`) and its events outside the storage words (`Event`: ending the program, wait
  targets, trap-handler flags, messages, ...; applied after the writes, with which they commute),
  or
* a `Gap`: the Lean model does not cover this input (an arithmetic mirror that is not translated,
  a modifier path that is not implemented). A gap is never a result: test drivers count it as a
  fallback, the FFI adapter answers `modelGap`.

`BodyM` is `ExceptT Gap Rd`, so bodies read the pre-state and fail with a gap in `do` notation.
`Body.eff` forgets gaps and allowances; it is the `Eff` the operand layer's theorems are about
(`exec_eq_slice`, `writeLanes32_inactive`), and `runBody` agrees with it whenever the body does
not end in a gap (`RjIsa.Verify.ExecPilot`).
-/

namespace RjIsa.Exec

open RjIsa.Operand

/-- An input the Lean model does not execute, with the reason. -/
structure Gap where
  reason : String
  deriving Repr, Inhabited

/-- A written word whose value is one representative of an allowed set (NaN freedom of an
arithmetic output, `RjArith.MirrorOut.allowed`): `ok v` says whether an observed value `v` is
in the set. Exact words have no entry. -/
structure Allow where
  cell : Cell
  ok : BitVec 32 → Bool

/-- What a body produces when it runs. -/
structure Result where
  writes : List Write
  /-- `raise_alu_causes`: ORed into the wave's pending ALU causes. -/
  causes : BitVec 32 := 0
  allow : List Allow := []
  /-- Effects outside the storage words, in native order (`RjIsa.Exec.Event`). -/
  events : List Event := []

/-- A body under construction: reads, then a result or a gap. -/
abbrev BodyM := ExceptT Gap Rd

/-- An instruction body. -/
abbrev Body := BodyM Result

/-- Lift a read program. -/
def liftRd {α : Type} (p : Rd α) : BodyM α := ExceptT.lift p

/-- Stop with a model gap. -/
def gap {α : Type} (reason : String) : BodyM α := throw { reason }

/-- A result with writes only. -/
def done (ws : List Write) : Body := pure { writes := ws }

/-- The effect program of a body: its writes, nothing for a gap. -/
def Body.eff (b : Body) : Eff :=
  (fun r => match r with
    | .ok x => x.writes
    | .error _ => []) <$> ExceptT.run b

variable {c : WaveConfig}

/-- Run a body on a full state: the post-state and the result, or the gap. -/
def runBody (b : Body) (s : WaveState c) : Except Gap (WaveState c × Result) :=
  match (ExceptT.run b).run (readLoc s) with
  | .ok r => .ok (applyWrites s r.writes, r)
  | .error g => .error g

/-! ## Instruction-level effects

The effects a boundary reports besides the post-state, as the O1 recorder names them
(`oracle/isarec/README.md`, `effects`). -/

structure Effects where
  /-- The `execute_instruction` callback succeeded (callback boundary; `true` at issue). -/
  result : Bool := true
  /-- The wave halted (`s_endpgm`, ...). -/
  halted : Bool := false
  /-- The dispatch was cancelled (an instruction failure at issue). -/
  cancelled : Bool := false
  trapEntries : Nat := 0
  /-- `s_sendmsg` messages: `(message, M0)`. -/
  sendmsg : List (Nat × Nat) := []
  /-- ALU exception causes delivered to the exception handler. -/
  aluExceptions : List Nat := []
  /-- The issue step's return value (`false` at the callback boundary): the wave is neither
  halted nor paused afterwards (`has_runnable_wfs` of a one-wave CU). -/
  step : Bool := false
  /-- The events of the boundary in order: the body's and the issue step's (trap-handler entry
  is `trapEntries`). Not an O1 effect; it reports waits, sleeps, messages and cache requests. -/
  events : List Event := []
  deriving Repr, DecidableEq

/-- The outcome of one boundary: the post-state with its effects and allowances, or a gap. -/
inductive Outcome (c : WaveConfig) where
  | done (s : WaveState c) (fx : Effects) (allow : List Allow)
  | gap (g : Gap)

end RjIsa.Exec
