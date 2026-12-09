-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Mirror
import RjIsa.Glue.Diag

/-!
# SALU arithmetic glue (`entry:scalar`)

The cdna4 SOP1/SOP2/SOPC/SOPK bodies that compute through an rj-arith scalar entry are emitted by
amdisa's `gen_scalar` (`codegen/execute/rj_arith_scalar.py`) as one shape: declare the inputs
(SCC, scalar operand reads, the immediate field, `exec_raw()`, the PC, zero-initialised outputs),
stop after a failed read, call the entry with the CU flags and no instruction flags, report
`UnsupportedOperandValue` for a non-zero status, then write the outputs (`write_scalar`,
`write_scalar64`, `write_exec`, `write_scc`) in order.

`RjIsa.Exec.Salu.Spec` describes one such body as data (ExecSpec `entry:scalar`;
`tools/exec_gen/salu.py` emits one per class from `execspec.jsonl`), and `RjIsa.Glue.Salu.run`
executes it. The S_MOVREL bodies (`RjIsa.Exec.Hand.Cdna4.Salu`) resolve their M0-relative
selector first (`relativeScalarSelector`, `relative_scalar_selector`).

Every scalar entry's outputs are exact (`RjArith.Api.*_exact`), so a scalar result has no NaN
allowance.
-/

namespace RjIsa.Exec.Salu

open RjIsa.Operand

/-- A local of a scalar body, computed before the entry call. `op` indexes the body's operands
(`Spec` users pass the decoded operands it names, in the order the generator lists them). -/
inductive In where
  /-- `wf.read_scc()` (0 or 1). -/
  | scc
  /-- `registers.read_scalar(op)`, cut to `bits` (`uint16_t(...)` gives 16). -/
  | read32 (op bits : Nat)
  /-- `registers.read_scalar64(op)`. -/
  | read64 (op : Nat)
  /-- `input_scc ? registers.read_scalar(op) : 0` (`onScc`), or `!input_scc ? ... : 0`. -/
  | sel32 (op : Nat) (onScc : Bool)
  /-- `input_scc ? registers.read_scalar64(op) : 0`, or its negated form. -/
  | sel64 (op : Nat) (onScc : Bool)
  /-- `uint16_t(op.encoding_value())`. -/
  | enc16 (op : Nat)
  /-- `wf.exec_raw()`. -/
  | execRaw
  /-- `wf.pc`. -/
  | pc
  /-- A zero-initialised output. -/
  | zero
  deriving Repr, DecidableEq

/-- A write after a successful call, in body order; `name` is the entry parameter whose output
is written (the output, or the local's initial value when the entry leaves it). -/
inductive Out where
  /-- `registers.write_scalar(op, ...)`. -/
  | scalar32 (op : Nat) (name : String)
  /-- `registers.write_scalar64(op, ...)`. -/
  | scalar64 (op : Nat) (name : String)
  /-- `wf.write_exec(...)`. -/
  | exec (name : String)
  /-- `wf.write_scc(...)`. -/
  | scc (name : String)
  deriving Repr, DecidableEq

/-- One `entry:scalar` body. -/
structure Spec where
  /-- The rj-arith entry. -/
  entry : String
  /-- Its lean-rj-arith mirror. -/
  mirror : RjArith.Mirror
  /-- `if (!wf.read_scc()) return;` before anything else (`S_CMOV*`). -/
  sccGuard : Bool := false
  /-- The locals, in declaration order. -/
  ins : List In
  /-- The entry's parameters after `flags` and `instruction_flags` (C order): name, the local
  passed (index into `ins`), the parameter's width in bits. -/
  args : List (String × Nat × Nat)
  /-- The local passed as `exec_mask` (the frame's EXEC), if any. -/
  execArg : Option Nat := none
  /-- The writes after a successful call. -/
  outs : List Out

/-- Operand `k` of a body's operand list (inert when absent). -/
def opAt (ops : List Opnd) (k : Nat) : Opnd := ops.getD k (Opnd.inert .ssrc 32)

/-- The value of local `k`. -/
def val (vals : List (BitVec 64)) (k : Nat) : BitVec 64 := vals.getD k 0

/-- The value a parameter of `w` bits receives from local `k` (C conversion: the low `w` bits). -/
def argNat (vals : List (BitVec 64)) (k w : Nat) : Nat := (val vals k).toNat % 2 ^ w

/-- The entry's call frame: the CU flags, no instruction flags, EXEC when passed, and every
parameter by name. -/
def frameOf (flags : BitVec 64) (sp : Spec) (vals : List (BitVec 64)) : RjArith.Frame :=
  .complete flags (some 0) (sp.execArg.map fun k => (val vals k).toNat)
    (sp.args.map fun a => (a.1, .word (argNat vals a.2.1 a.2.2)))

/-- The initial value of parameter `name` (0 when the body passes none). -/
def initOf (sp : Spec) (vals : List (BitVec 64)) (name : String) : Nat :=
  match sp.args.find? (·.1 == name) with
  | some a => argNat vals a.2.1 a.2.2
  | none => 0

/-- Scalar output `name` of a mirror result, if present. -/
def outNat? (m : RjArith.MirrorOut) (name : String) : Option Nat :=
  m.outs.findSome? fun o => match o with
    | .word w => if w.name == name then some w.rep.toNat else none
    | _ => none

/-- The value an output local holds after the call: the entry's output, or its initial value. -/
def outVal (m : RjArith.MirrorOut) (sp : Spec) (vals : List (BitVec 64)) (name : String) :
    BitVec 64 :=
  BitVec.ofNat 64 ((outNat? m name).getD (initOf sp vals name))

/-- Whether the body writes SCC. -/
def Spec.writesScc (sp : Spec) : Bool := sp.outs.any fun o => o matches .scc _

/-- Whether the body writes EXEC through `write_exec`. -/
def Spec.writesExec (sp : Spec) : Bool := sp.outs.any fun o => o matches .exec _

/-- A decoder operand: source slot `k` (`src_operands_[k]`) or destination slot `k`. -/
inductive Slot where
  | src (k : Nat)
  | dst (k : Nat)
  deriving Repr, DecidableEq

/-- The operand in a slot of the decoder's lists (inert when absent). -/
def Slot.pick (srcs dsts : List Opnd) : Slot → Opnd
  | .src k => opAt srcs k
  | .dst k => opAt dsts k

/-- A generated SALU class: its id, form name, body, and the decoder operands the body uses
(`In`/`Out` operand numbers index this list). -/
structure Entry where
  cls : Nat
  name : String
  spec : Spec
  ops : List Slot

/-- Scalar register files of `scalar_register_for_selector`. -/
inductive Storage where
  | sgpr | flatScratch | vcc | ttmp | discard | m0 | exec
  deriving DecidableEq, Repr

end RjIsa.Exec.Salu

namespace RjIsa.Glue.Salu

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Salu RjArith

/-- One local of a scalar body: its value and the error reports of its read.

Upstream: emulation/rocjitsu/lib/python/amdisa/codegen/execute/rj_arith_scalar.py:335-339,366-371,491-512,520-532,590-606 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:579,822 @ e74d2436 -/
def readIn (c : WaveConfig) (ops : List Opnd) : In → Rd (BitVec 64 × List Write)
  | .scc => do
    let b ← sccP
    pure (if b then 1 else 0, [])
  | .read32 k bits => do
    let r ← readScalar32P c (opAt ops k)
    pure (BitVec.ofNat 64 (r.1.toNat % 2 ^ bits), r.2)
  | .read64 k => readScalar64P c (opAt ops k)
  | .sel32 k onScc => do
    let b ← sccP
    if b == onScc then do
      let r ← readScalar32P c (opAt ops k)
      pure (r.1.setWidth 64, r.2)
    else pure (0, [])
  | .sel64 k onScc => do
    let b ← sccP
    if b == onScc then readScalar64P c (opAt ops k) else pure (0, [])
  | .enc16 k => pure (BitVec.ofNat 64 ((opAt ops k).ev % 2 ^ 16), [])
  | .execRaw => do
    let e ← execRawP
    pure (e, [])
  | .pc => do
    let lo ← getCell .pcLo
    let hi ← getCell .pcHi
    pure (pack hi lo, [])
  | .zero => pure (0, [])

/-- The locals of a scalar body in declaration order, with the error reports of their reads.

Upstream: emulation/rocjitsu/lib/python/amdisa/codegen/execute/rj_arith_scalar.py:597-606 @ e74d2436 -/
def readIns (c : WaveConfig) (ops : List Opnd) : List In → Rd (List (BitVec 64) × List Write)
  | [] => pure ([], [])
  | i :: is => do
    let r ← readIn c ops i
    let rs ← readIns c ops is
    pure (r.1 :: rs.1, r.2 ++ rs.2)

/-- One write after a successful call.

Upstream: emulation/rocjitsu/lib/python/amdisa/codegen/execute/rj_arith_scalar.py:536-541,620-625 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:592-595,826-829 @ e74d2436 -/
def writeOut (c : WaveConfig) (ops : List Opnd) (v : String → BitVec 64) : Out → Rd (List Write)
  | .scalar32 k n => writeScalar32P c (opAt ops k) ((v n).setWidth 32)
  | .scalar64 k n => writeScalar64P c (opAt ops k) (v n)
  | .exec n => pure (writeExecW (v n))
  | .scc n => pure (writeSccW (v n != 0))

/-- The writes after a successful call, in body order.

Upstream: emulation/rocjitsu/lib/python/amdisa/codegen/execute/rj_arith_scalar.py:620-625 @ e74d2436 -/
def writeOuts (c : WaveConfig) (ops : List Opnd) (v : String → BitVec 64) :
    List Out → Rd (List Write)
  | [] => pure []
  | o :: os => do
    let w ← writeOut c ops v o
    let ws ← writeOuts c ops v os
    pure (w ++ ws)

/-- The `entry:scalar` body: the SCC guard of `S_CMOV*`; the locals; stop after a failed read
(`instruction_execution_failed`); the entry with the CU flags and no instruction flags; a
non-zero status reports `UnsupportedOperandValue`; otherwise the writes in order.

Upstream: emulation/rocjitsu/lib/python/amdisa/codegen/execute/rj_arith_scalar.py:313-325,500-504,545-626 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sop2_exec.cpp:26-44 @ e74d2436 -/
def run (c : WaveConfig) (sp : Spec) (ops : List Opnd) : Body := do
  let go ← liftRd (if sp.sccGuard then sccP else pure true)
  if !go then return { writes := [] }
  let (vals, wr) ← liftRd (readIns c ops sp.ins)
  if failed wr then return { writes := wr }
  let out? ← callMirror sp.entry sp.mirror (frameOf c.arithmeticFlags sp vals)
  match out? with
  | none => return { writes := wr ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeOuts c ops (outVal out sp vals) sp.outs)
    return { writes := wr ++ ws }

/-- The diagnostics of one local's read (`readIn`): its 64-bit operand read, if any.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:221-226 @ e74d2436 -/
def readInUb (c : WaveConfig) (ops : List Opnd) : In → Rd (List Event)
  | .read64 k => Diag.src64P c (opAt ops k)
  | .sel64 k onScc => do
    let b ← sccP
    if b == onScc then Diag.src64P c (opAt ops k) else pure []
  | _ => pure []

/-- The diagnostics of the locals' reads, in declaration order.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:221-226 @ e74d2436 -/
def readInsUb (c : WaveConfig) (ops : List Opnd) : List In → Rd (List Event)
  | [] => pure []
  | i :: is => do
    let e ← readInUb c ops i
    let es ← readInsUb c ops is
    pure (e ++ es)

/-- The diagnostics of the writes after a successful call: the 64-bit destination writes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:369-374 @ e74d2436 -/
def writeOutsUb (c : WaveConfig) (ops : List Opnd) : List Out → Rd (List Event)
  | [] => pure []
  | o :: os => do
    let e ← match o with
      | .scalar64 k _ => Diag.dst64P c (opAt ops k)
      | _ => pure []
    let es ← writeOutsUb c ops os
    pure (e ++ es)

/-- `run` with its diagnostics: after the SCC guard, the reads' (`readInsUb`); on the successful
path, the 64-bit destination writes' (`writeOutsUb`). A crossing destination writes nothing, so
the successful path is the one without an execution error.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:221-226 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:369-374 @ e74d2436 -/
def runUb (c : WaveConfig) (sp : Spec) (ops : List Opnd) : Body :=
  Diag.withEvents
    (do
      let go ← if sp.sccGuard then sccP else pure true
      if go then readInsUb c ops sp.ins else pure [])
    (fun _ => do
      let go ← if sp.sccGuard then sccP else pure true
      if go then writeOutsUb c ops sp.outs else pure [])
    (run c sp ops)

/-- The body of a generated class: `runUb` when an operand has a crossing 64-bit selector (the
only operands with diagnostics), else `run`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:221-226 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:369-374 @ e74d2436 -/
def runForm (c : WaveConfig) (sp : Spec) (ops : List Opnd) : Body :=
  bif ops.any (fun o => scalarPairCrossesRegion c o.ev) then runUb c sp ops else run c sp ops

/-! ## M0-relative selectors (`S_MOVRELS*`, `S_MOVRELD*`) -/

/-- `scalar_register_for_selector`: the register file and index a selector names.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:21-51 @ e74d2436 -/
def scalarRegisterForSelector (f : IsaFamily) (sel : Nat) : Option (Storage × Nat) :=
  if f.usesLegacyFlatScratchSgprs && Sel.flatScratchLo ≤ sel && sel ≤ Sel.flatScratchHi then
    some (.flatScratch, sel - Sel.flatScratchLo)
  else if sel ≤ Sel.sgprLast then some (.sgpr, sel)
  else if sel ≤ Sel.vccHi then some (.vcc, sel - Sel.vccLo)
  else if sel ≤ Sel.ttmpLast then some (.ttmp, sel - Sel.ttmpFirst)
  else if scalarSelectorIsNull f sel then some (.discard, 0)
  else if sel == scalarM0Selector f then some (.m0, 0)
  else if Sel.execLo ≤ sel && sel ≤ Sel.execHi then some (.exec, sel - Sel.execLo)
  else none

/-- `resolve_scalar_storage_range`: the first register of `count` consecutive selectors that
name consecutive registers of one file inside the wave's SGPR allocation.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:53-90 @ e74d2436 -/
def resolveScalarStorageRange (c : WaveConfig) (sel count : Nat) : Option (Storage × Nat) :=
  if count == 0 || count > 255 || sel > 2 ^ 32 - 1 - (count - 1) then none
  else match scalarRegisterForSelector c.family sel with
    | none => none
    | some (st, idx) =>
      if st == .sgpr && exceedsRoundedSgprAllocation c idx count then none
      else if st == .discard then some (st, idx)
      else if (List.range count).tail.all fun k =>
          scalarRegisterForSelector c.family (sel + k) == some (st, idx + k) then
        if st == .sgpr && !ownsSgpr c idx count then none else some (st, idx)
      else none

/-- `relative_scalar_selector`: the M0-relative selector of an S_MOVREL source or destination,
none when it leaves the selector's SGPR/VCC or TTMP region or the allocation.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_read.h:103-133 @ e74d2436 -/
def relativeScalarSelector (c : WaveConfig) (sel : Nat) (m0 : BitVec 32) (width : Nat)
    (destination split : Bool) : Option Nat :=
  let offset := if split then ((m0 >>> (if destination then 16 else 0)) &&& 0x3ff#32).toNat
    else m0.toNat
  let offset := if width == 2 then offset - offset % 2 else offset
  let indexed := sel + offset
  let last := if sel ≤ Sel.vccHi then Sel.vccHi else Sel.ttmpLast
  if sel > Sel.ttmpLast || indexed + width > last + 1 then none
  else
    match scalarRegisterForSelector c.family sel, resolveScalarStorageRange c indexed width with
    | some (b, _), some (r, _) =>
      let general := fun (s : Storage) => s == .sgpr || s == .vcc
      if b != r && !(general b && general r) then none else some indexed
    | _, _ => none

end RjIsa.Glue.Salu
