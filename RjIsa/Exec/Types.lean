-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Guard
import RjIsa.Exec.Event
import RjIsa.Decode.Core
import RjArith.Core.Frame
import RjIsa.Mem.Request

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

/-- The data form of a NaN allowance, as the FFI reply carries it (`docs/ffi.md`, "Allowances"):
the written word is word `pos` of a group of `reps.size` words (word 0 lowest) whose bits hold
whole elements of `fmt`; element `e` may be any NaN of `fmt` when `free e` holds and the
representative's element is a NaN; every other element and the bits above the last whole
element are exact. On the complete observed group this is
`RjArith.OutOperand.laneAllowed` for one lane (`NanSet.groupOk`). -/
structure NanSet where
  fmt : RjArith.ElemFormat
  /-- The representative words of the group, word 0 lowest. -/
  reps : Array (BitVec 32)
  /-- The written word's position in the group. -/
  pos : Nat
  free : Nat → Bool

namespace NanSet

/-- The group's words as one number, word 0 lowest. -/
def bits (ws : Array (BitVec 32)) : Nat :=
  ws.foldr (fun w acc => (acc <<< 32) ||| w.toNat) 0

/-- Whole elements of the group. -/
def count (s : NanSet) : Nat := 32 * s.reps.size / s.fmt.width

/-- Element `e` of a group's bits. -/
def elem (s : NanSet) (b : Nat) (e : Nat) : BitVec s.fmt.width :=
  BitVec.ofNat s.fmt.width (b >>> (e * s.fmt.width))

/-- Check all observed words together, including elements spanning word boundaries. -/
def groupOk (s : NanSet) (ws : Array (BitVec 32)) : Bool :=
  let rep := bits s.reps
  let out := bits ws
  ws.size == s.reps.size &&
    (List.range s.count).all (fun e => RjArith.elemAllowed s.fmt (s.free e) (s.elem rep e)
      (s.elem out e)) &&
    rep >>> (s.count * s.fmt.width) == out >>> (s.count * s.fmt.width)

/-- Single substitution for checking a descriptor against the body. Comparators must use
`groupOk` when multiple words can differ. -/
def ok (s : NanSet) (w : BitVec 32) : Bool :=
  s.groupOk (s.reps.set! s.pos w)

/-- The set has a value other than the representative: a free element whose representative is a
NaN. -/
def nontrivial (s : NanSet) : Bool :=
  (List.range s.count).any fun e => s.free e && s.fmt.isNaN (s.elem (bits s.reps) e)

end NanSet

/-- A written word whose value is one representative of an allowed set (NaN freedom of an
arithmetic output, `RjArith.MirrorOut.allowed`): `ok v` says whether an observed value `v` is
in the set. Exact words have no entry. `wire` is the same set as data (`NanSet`), when the body
knows it; the FFI reply carries only allowances with a data form (`docs/ffi.md`). -/
structure Allow where
  cell : Cell
  ok : BitVec 32 → Bool
  wire : Option NanSet := none
  /-- Bits still owned by this write at the end of a sequence. -/
  mask : BitVec 32 := BitVec.allOnes 32
  /-- Issue step, to distinguish overlapping groups in a sequence. -/
  writer : Nat := 0

/-- What a body produces when it runs. -/
structure Result where
  writes : List Write
  /-- `raise_alu_causes`: ORed into the wave's pending ALU causes. -/
  causes : BitVec 32 := 0
  allow : List Allow := []
  /-- Effects outside the storage words, in native order (`RjIsa.Exec.Event`). -/
  events : List Event := []
  /-- The memory request the body hands to the memory pipeline (`set_data`); `none` when it
  hands over none (every ALU body, and a memory body that returns early). -/
  mem : Option Mem.MemRequest := none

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
  /-- The memory request the callback handed over (`Result.mem`). -/
  mem : Option Mem.MemRequest := none
  /-- The CDNA5 issue body's actual writes for tracking sequence allowances. -/
  writes : List Write := []
  deriving Repr, DecidableEq

/-- The outcome of one boundary: the post-state with its effects and allowances, or a gap. -/
inductive Outcome (c : WaveConfig) where
  | done (s : WaveState c) (fx : Effects) (allow : List Allow)
  | gap (g : Gap)

end RjIsa.Exec
