-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Mirror
import RjIsa.Operand.Cdna5
import RjIsa.Mem.Cdna5.Request

/-!
# The cdna5 form

What a cdna5 (gfx1250) family table holds (`RjIsa.Exec.Table.families5`): the instruction
carrier `Inst` a body consumes, the `Form` of a covered class and its `Kernel`, over the cdna5
operand layer (`RjIsa.Operand.Cdna5`). `RjIsa.Exec.Families.Cdna5Step` runs a form at the callback
and issue boundaries; the family tables are `RjIsa/Exec/Families/Cdna5/<Family>.lean`.

The instruction carrier `Cdna5.Inst` (class id, words, rocjitsu-order operands) is independent of
the cdna5 decoder; `Step.Cdna5.instOfDecoded` builds it from a decoded instruction.
-/

namespace RjIsa.Exec.Cdna5

open RjIsa.Operand.Cdna5

/-- A cdna5 instruction as a body consumes it: the class id (`inventory/isa/cdna5/forms.jsonl`),
the words, and the operands in rocjitsu order (`src_operands_`, `dst_operands_`). -/
structure Inst where
  cls : Nat
  words : Array (BitVec 32)
  srcs : List Opnd := []
  dsts : List Opnd := []
  deriving Repr

/-- The operand past the end of a list: fieldless, neither read nor written. -/
def inertOpnd : Opnd :=
  { type := OprType.vgpr, size := 0, ev := 0, readsValue := false, writable := false,
    fieldless := true }

/-- Operand `i` of a list (`inertOpnd` past its end). -/
def opnd (os : List Opnd) (i : Nat) : Opnd := os.getD i inertOpnd

/-- How a form runs: a body over the operand layer, or a full-state function for the bodies that
change wave state outside the storage words (the HWREG write, which also arms the hazard latch). -/
inductive Kernel where
  | body (b : WaveConfig → Inst → Body)
  | full (f : (c : WaveConfig) → Inst → WaveState c → Except Gap (WaveState c × Result))

/-- A covered cdna5 class: its kernel and the flags `execute_instruction_locked` looks at
(`setVgprMsb`: `Operation::S_SET_VGPR_MSB`). There is no VSKIP flag: no cdna5 class sets
`VSKIP_AFFECTED` (only the cdna1-4 encodings do, e.g. `cdna4/encodings.cpp:417`), so MODE.VSKIP
never skips a gfx1250 instruction.

The issue step (`RjIsa.Step.Cdna5.issue`) also looks at `softwareTrap` (the `SOFTWARE_TRAP`
encoding flag: `s_trap`), `codeEnd` (`Operation::S_CODE_END`) and `indirectPc` (an
`INDIRECT_BRANCH`/`INDIRECT_CALL` instruction whose operation is `S_SET_PC_I64` or
`S_SWAP_PC_I64`, which checks its target before the body runs). -/
structure Form where
  name : String
  isValu : Bool
  isSalu : Bool
  softwareTrap : Bool := false
  codeEnd : Bool := false
  indirectPc : Bool := false
  setVgprMsb : Bool := false
  kernel : Kernel
  /-- A memory form's body with the cdna5 request it hands over (`RjIsa.Mem.Cdna5.memForm`);
  `kernel` runs the same body at register level. -/
  mem : Option (WaveConfig → Inst → RjIsa.Mem.Cdna5.Body) := none
  /-- The memory body of a form whose body reads wave state outside the read locations (such as
  `scratch.laneSize`), on the state it runs on (`RjIsa.Mem.Cdna5.memFormAt`); the issue boundary
  (`RjIsa.Mem.Cdna5.Issue`) prefers it over `mem`. -/
  memAt : Option ((c : WaveConfig) → Inst → WaveState c → RjIsa.Mem.Cdna5.Body) := none

/-- A complete one-VGPR Wave32 operand from its lane values. -/
def vgprOf32 (f : Nat → BitVec 32) : RjArith.Vgpr 32 := Vector.ofFn fun i => f i.val

end RjIsa.Exec.Cdna5
