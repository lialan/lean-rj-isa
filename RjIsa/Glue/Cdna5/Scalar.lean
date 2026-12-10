-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form
import RjIsa.Glue.Salu

/-!
# cdna5 SALU arithmetic glue (`entry:scalar`)

The gfx1250 SOP1/SOP2/SOPC/SOPK bodies that compute through an rj-arith scalar entry have the
cdna4 shape (`RjIsa.Glue.Salu`): declare the inputs, stop after a failed read, call the entry,
report `UnsupportedOperandValue` for a non-zero status, then write the outputs in order. gfx1250
adds four things the cdna4 `Spec` cannot say, so the cdna5 bodies are their own data type
(`RjIsa.Exec.Cdna5.Salu.Spec`, emitted by `tools/exec_gen/salu.py --arch cdna5`), run here on
the cdna5 operand layer (`RjIsa.Operand.Cdna5`):

* the scalar floating-point entries (`*_gfx1250`) take a `flags` local: the CU flags with MODE's
  denormal controls, FP16_OVFL and (for the FMA forms) the F32 rounding mode ORed in
  (`FlagRule`);
* their F16 sources read through `read_scalar_f16_carrier`: a floating inline selector gives the
  F16 pattern (in the high half for `S_CVT_HI_F32_F16`), anything else the raw scalar word
  (`In.f16`);
* the wave32 SAVEEXEC/WREXEC forms read `uint32_t(wf.exec())` (`In.execLo`) and write
  `write_exec_lo` (`Out.execLo`), leaving EXEC_HI (wave32 scalar scratch) alone;
* the 64-bit selector diagnostics (`resolve_src_scalar64`, `resolve_dst_write64`) are the cdna5
  operand accessors' (`src64UbP`, `dst64UbP`), without cdna4's VALU source remapping.

The entry's `excp_flag_user` output (`causes`) is never delivered by these bodies (no
`raise_alu_causes`), as upstream.
-/

namespace RjIsa.Exec.Cdna5.Salu

/-- A local of a cdna5 scalar body, computed before the entry call; `op` indexes the body's
operands (`Entry.ops`). -/
inductive In where
  /-- `wf.read_scc()` (0 or 1). -/
  | scc
  /-- `registers.read_scalar(op)`, cut to `bits`. -/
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
  /-- `uint32_t(wf.exec())`: the low word of the live lane mask. -/
  | execLo
  /-- `amdgpu::read_scalar_f16_carrier(op, wf, hi)`. -/
  | f16 (op : Nat) (hi : Bool)
  /-- `wf.pc`. -/
  | pc
  /-- A zero-initialised output. -/
  | zero
  deriving Repr, DecidableEq

/-- A write after a successful call, in body order; `name` is the entry parameter whose output is
written. -/
inductive Out where
  /-- `registers.write_scalar(op, ...)`. -/
  | scalar32 (op : Nat) (name : String)
  /-- `registers.write_scalar64(op, ...)`. -/
  | scalar64 (op : Nat) (name : String)
  /-- `wf.write_exec(...)`. -/
  | exec (name : String)
  /-- `wf.write_exec_lo(...)`. -/
  | execLo (name : String)
  /-- `wf.write_scc(...)`. -/
  | scc (name : String)
  deriving Repr, DecidableEq

/-- A statement that ORs a MODE-derived bit into the `flags` local before the call. -/
inductive FlagRule where
  /-- `if (!(wf.fp_denorm_mode_f32() & bit)) flags |= flag` (`f16f64 = false`), or the same on
  `fp_denorm_mode_f16_f64()`. -/
  | unlessDenorm (f16f64 : Bool) (bit : Nat) (flag : BitVec 64)
  /-- `if (wf.fp16_ovfl()) flags |= flag`. -/
  | ifFp16Ovfl (flag : BitVec 64)
  /-- `flags |= uint64_t(wf.fp_round_mode_f32()) << 24`. -/
  | roundF32
  deriving Repr, DecidableEq

/-- One cdna5 `entry:scalar` body. -/
structure Spec where
  entry : String
  mirror : RjArith.Mirror
  /-- `if (!input_scc) return;` right after `input_scc = wf.read_scc()` (`S_CMOV*`). -/
  sccGuard : Bool := false
  /-- The `flags` local's statements; empty when the call passes `wf.cu().arithmetic_flags()`. -/
  flags : List FlagRule := []
  ins : List In
  /-- The entry's parameters after `flags` and `instruction_flags`: name, the local passed, width. -/
  args : List (String × Nat × Nat)
  /-- The local passed as `exec_mask`, if any. -/
  execArg : Option Nat := none
  outs : List Out

/-- A decoder operand: source slot `k` (`src_operands_[k]`) or destination slot `k`. -/
inductive Slot where
  | src (k : Nat)
  | dst (k : Nat)
  deriving Repr, DecidableEq

/-- A generated cdna5 SALU class: its id, form name, body, and the decoder operands the body uses
(`In`/`Out` operand numbers index this list). -/
structure Entry where
  cls : Nat
  name : String
  spec : Spec
  ops : List Slot

/-- Whether the body writes SCC. -/
def Spec.writesScc (sp : Spec) : Bool := sp.outs.any fun o => o matches .scc _

/-- Whether the body writes EXEC (either word). -/
def Spec.writesExec (sp : Spec) : Bool := sp.outs.any fun o => o matches .exec _ | .execLo _

open RjIsa.Operand.Cdna5 in
/-- Operand `k` of a body's operand list (inert when absent). -/
def opAt (ops : List Opnd) (k : Nat) : Opnd := ops.getD k Exec.Cdna5.inertOpnd

open RjIsa.Operand.Cdna5 in
/-- The operand in a slot of the decoder's lists (inert when absent). -/
def Slot.pick (srcs dsts : List Opnd) : Slot → Opnd
  | .src k => opAt srcs k
  | .dst k => opAt dsts k

/-- The value of local `k`. -/
def val (vals : List (BitVec 64)) (k : Nat) : BitVec 64 := vals.getD k 0

/-- The value a parameter of `w` bits receives from local `k` (the low `w` bits). -/
def argNat (vals : List (BitVec 64)) (k w : Nat) : Nat := (val vals k).toNat % 2 ^ w

/-- The initial value of parameter `name` (0 when the body passes none). -/
def initOf (sp : Spec) (vals : List (BitVec 64)) (name : String) : Nat :=
  match sp.args.find? (·.1 == name) with
  | some a => argNat vals a.2.1 a.2.2
  | none => 0

/-- The value an output local holds after the call: the entry's output, or its initial value. -/
def outVal (m : RjArith.MirrorOut) (sp : Spec) (vals : List (BitVec 64)) (name : String) :
    BitVec 64 :=
  BitVec.ofNat 64 ((Exec.Salu.outNat? m name).getD (initOf sp vals name))

end RjIsa.Exec.Cdna5.Salu

namespace RjIsa.Glue.Cdna5.Scalar

open RjIsa.Operand (Rd Write failed sccP execRawP execMaskP getCell writeExecW writeSccW
  scalarPairCrossesRegion inlineF16)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5.Salu RjArith

/-- `Operand::has_register_selector` (cdna5): the scalar register selector types, when the
operand has a field.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.cpp:2684-2713 @ e74d2436 -/
def hasRegisterSelector (o : Opnd) : Bool :=
  !o.fieldless && match o.type with
    | .sdst | .sgpr | .smemOffset | .smemOffsetNok | .src | .srcNoinline | .srcSimple | .sreg
    | .sregM0 | .ssrc | .ssrcBarrierId | .ssrcLanesel => true
    | _ => false

/-- `read_scalar_f16_carrier`: a floating inline selector (240-248) of a reading register operand
is its F16 pattern, shifted into the high half when `hi`; anything else is the scalar read.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_f16_source.h:26-37 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_static_resolve.h:19-26 @ e74d2436 -/
def readF16CarrierP (c : WaveConfig) (o : Opnd) (hi : Bool) : Rd (BitVec 32 × List Write) :=
  if o.readsValue && hasRegisterSelector o && 240 ≤ o.ev && o.ev ≤ 248 then
    pure (vget inlineF16 (o.ev - 240) 0 <<< (if hi then 16 else 0), [])
  else readScalar32P c o

/-- One local of a scalar body: its value and the error reports of its read.

Upstream: emulation/rocjitsu/lib/python/amdisa/codegen/execute/rj_arith_scalar.py:335-339,366-371,491-512,520-532,590-606 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:572,579,822 @ e74d2436 -/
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
  | .execLo => do
    let e ← execMaskP c
    pure (e &&& 0xFFFFFFFF, [])
  | .f16 k hi => do
    let r ← readF16CarrierP c (opAt ops k) hi
    pure (r.1.setWidth 64, r.2)
  | .pc => do
    let lo ← getCell .pcLo
    let hi ← getCell .pcHi
    pure (pack hi lo, [])
  | .zero => pure (0, [])

/-- The locals in declaration order, with the error reports of their reads.

Upstream: emulation/rocjitsu/lib/python/amdisa/codegen/execute/rj_arith_scalar.py:597-606 @ e74d2436 -/
def readIns (c : WaveConfig) (ops : List Opnd) : List In → Rd (List (BitVec 64) × List Write)
  | [] => pure ([], [])
  | i :: is => do
    let r ← readIn c ops i
    let rs ← readIns c ops is
    pure (r.1 :: rs.1, r.2 ++ rs.2)

/-- One `flags` statement on the MODE word: `fp_denorm_mode_f32()` is MODE[5:4],
`fp_denorm_mode_f16_f64()` MODE[7:6], `fp16_ovfl()` MODE[23], `fp_round_mode_f32()` MODE[1:0].

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:686,711,713-714 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop2_exec.cpp:1170-1177 @ e74d2436 -/
def FlagRule.apply (mode : BitVec 32) (flags : BitVec 64) : FlagRule → BitVec 64
  | .unlessDenorm f16f64 bit flag =>
    let denorm := (mode.toNat >>> (if f16f64 then 6 else 4)) % 4
    if denorm &&& bit == 0 then flags ||| flag else flags
  | .ifFp16Ovfl flag => if mode.getLsbD 23 then flags ||| flag else flags
  | .roundF32 => flags ||| (BitVec.ofNat 64 (mode.toNat % 4) <<< 24)

/-- The flags the entry is called with: the CU flags, then the body's `flags` statements in order.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop2_exec.cpp:1170-1177 @ e74d2436 -/
def flagsP (c : WaveConfig) (sp : Spec) : Rd (BitVec 64) := do
  if sp.flags.isEmpty then pure c.arithmeticFlags
  else do
    let mode ← getCell .mode
    pure (sp.flags.foldl (FlagRule.apply mode) c.arithmeticFlags)

/-- The entry's call frame: the flags, no instruction flags, EXEC when passed, every parameter.

Upstream: emulation/rocjitsu/lib/python/amdisa/codegen/execute/rj_arith_scalar.py:545-626 @ e74d2436 -/
def frameOf (flags : BitVec 64) (sp : Spec) (vals : List (BitVec 64)) : RjArith.Frame :=
  .complete flags (some 0) (sp.execArg.map fun k => (val vals k).toNat)
    (sp.args.map fun a => (a.1, .word (argNat vals a.2.1 a.2.2)))

/-- One write after a successful call.

Upstream: emulation/rocjitsu/lib/python/amdisa/codegen/execute/rj_arith_scalar.py:536-541,620-625 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:592-601,826-829 @ e74d2436 -/
def writeOut (c : WaveConfig) (ops : List Opnd) (v : String → BitVec 64) : Out → Rd (List Write)
  | .scalar32 k n => writeScalar32P c (opAt ops k) ((v n).setWidth 32)
  | .scalar64 k n => writeScalar64P c (opAt ops k) (v n)
  | .exec n => pure (writeExecW (v n))
  | .execLo n => pure [.word .execLo ((v n).setWidth 32)]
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

/-- The cdna5 `entry:scalar` body: the SCC guard of `S_CMOV*`; the `flags` local; the locals;
stop after a failed read; the entry; a non-zero status reports `UnsupportedOperandValue`;
otherwise the writes in order.

Upstream: emulation/rocjitsu/lib/python/amdisa/codegen/execute/rj_arith_scalar.py:313-325,500-504,545-626 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/sop2_exec.cpp:1168-1194 @ e74d2436 -/
def run (c : WaveConfig) (sp : Spec) (ops : List Opnd) : Body := do
  let go ← liftRd (if sp.sccGuard then sccP else pure true)
  if !go then return { writes := [] }
  let flags ← liftRd (flagsP c sp)
  let (vals, wr) ← liftRd (readIns c ops sp.ins)
  if failed wr then return { writes := wr }
  let out? ← callMirror sp.entry sp.mirror (frameOf flags sp vals)
  match out? with
  | none => return { writes := wr ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeOuts c ops (outVal out sp vals) sp.outs)
    return { writes := wr ++ ws }

/-! ## 64-bit selector diagnostics -/

/-- `read_scalar64_exec` resolves the selector (`resolve_src_scalar64`) unless the operand reads
nothing, has a literal (a widening or a 64-bit literal) or is an immediate (`readScalar64ExecP`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:350-368 @ e74d2436 -/
def exec64Resolves (o : Opnd) : Bool :=
  o.readsValue && o.widening.isNone && o.lit64.isNone && !o.type.isImmediate

/-- The diagnostics of one `RegisterAccess::read_scalar64` (`readScalar64P`): a crossing
selector reports once when the backend resolves it, unless a VGPR base is outside the storage.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1255-1266 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:221-226 @ e74d2436 -/
def src64UbP (c : WaveConfig) (o : Opnd) : Rd (List Event) :=
  if !(scalarPairCrossesRegion c o.ev && exec64Resolves o) then pure []
  else do
    match ← simdVgprBaseP c o false with
    | some b =>
      pure (if RjIsa.Operand.validOperandVgprRange c b 2 then Glue.Diag.ub Glue.Diag.srcCross
        else [])
    | none => pure (Glue.Diag.ub Glue.Diag.srcCross)

/-- The diagnostics of one `RegisterAccess::write_scalar64` (`writeScalar64P`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1400-1407 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:369-374 @ e74d2436 -/
def dst64UbP (c : WaveConfig) (o : Opnd) : Rd (List Event) :=
  if !(scalarPairCrossesRegion c o.ev && o.writable) then pure []
  else do
    match ← simdVgprBaseP c o true with
    | some b =>
      pure (if RjIsa.Operand.validOperandVgprRange c b 2 then Glue.Diag.ub Glue.Diag.dstCross
        else [])
    | none => pure (Glue.Diag.ub Glue.Diag.dstCross)

/-- The diagnostics of one local's read: its 64-bit operand read, if any.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:221-226 @ e74d2436 -/
def readInUb (c : WaveConfig) (ops : List Opnd) : In → Rd (List Event)
  | .read64 k => src64UbP c (opAt ops k)
  | .sel64 k onScc => do
    let b ← sccP
    if b == onScc then src64UbP c (opAt ops k) else pure []
  | _ => pure []

/-- The diagnostics of the locals' reads, in declaration order.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:221-226 @ e74d2436 -/
def readInsUb (c : WaveConfig) (ops : List Opnd) : List In → Rd (List Event)
  | [] => pure []
  | i :: is => do
    let e ← readInUb c ops i
    let es ← readInsUb c ops is
    pure (e ++ es)

/-- The diagnostics of the 64-bit destination writes after a successful call.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:369-374 @ e74d2436 -/
def writeOutsUb (c : WaveConfig) (ops : List Opnd) : List Out → Rd (List Event)
  | [] => pure []
  | o :: os => do
    let e ← match o with
      | .scalar64 k _ => dst64UbP c (opAt ops k)
      | _ => pure []
    let es ← writeOutsUb c ops os
    pure (e ++ es)

/-- `run` with its diagnostics: after the SCC guard, the reads'; on the successful path, the
64-bit destination writes'.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:221-226 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_resolve.h:369-374 @ e74d2436 -/
def runUb (c : WaveConfig) (sp : Spec) (ops : List Opnd) : Body :=
  Glue.Diag.withEvents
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

end RjIsa.Glue.Cdna5.Scalar
