-- SPDX-License-Identifier: MIT
import RjIsa.Glue.VintCore
import RjIsa.Glue.Diag
import RjArith.Api.CompareInt
import RjArith.Api.CompareFp
import RjArith.Api.CompareFpArch

/-!
# Compare glue (unit U-VINT)

Ports of `execute_compare` and `execute_float_compare` (`rj_arith_compare_exec.h`) with the
Wave64 gfx950 entry points, and the mask commits the generated compare bodies pass them:

* `CmpMirror` (`RjIsa.Exec.Vint`, with `MaskCommit`): the five Wave64 mirror families the cdna4 compares call (integer, class, integer
  F/T, gfx950 relational, gfx950 F/TRU), so the frame lemmas can use the library's
  `_le_exec` facts;
* `MaskCommit`: `set_vcc_mask`, `set_vcc_mask` + `set_exec` (VOPC CMPX),
  `write_wave_mask_scalar(sdst)` (VOP3 CMP), `write_wave_mask_scalar(sdst)` + `set_exec` (VOP3
  CMPX). In Wave64 each replaces the whole register (pair); the mask the entry returns is 0 on
  every lane outside EXEC, so lanes outside EXEC read 0 afterwards
  (`RjIsa.Verify.ExecVint`).
-/

namespace RjIsa.Exec.Vint

open RjArith

/-- The Wave64 compare entry point families of cdna4. -/
inductive CmpMirror where
  /-- `V_CMP_{LT,EQ,LE,GT,NE,GE}_{I,U}{16,32,64}` (and CMPX). -/
  | int (w : Int.Width) (signed : Bool) (p : ComparePredicate)
  /-- `V_CMP_CLASS_F{16,32,64}`. -/
  | cls (w : Int.Width)
  /-- `V_CMP_{F,T}_{I,U}{16,32,64}`: no source reads. -/
  | const (value : Bool) (w : Int.Width)
  /-- gfx950 floating relational compares (`..._gfx950`). -/
  | fp (w : Int.Width) (p : ComparePredicate)
  /-- gfx950 floating `F`/`TRU` (`..._gfx950`). -/
  | fpConst (value : Bool) (w : Int.Width)

/-- Where a compare or carry mask goes. -/
inductive MaskCommit where
  /-- `wf.set_vcc_mask(result)`. -/
  | vcc
  /-- `wf.set_vcc_mask(result); wf.set_exec(result)`. -/
  | vccExec
  /-- `write_wave_mask_scalar(sdst, wf, result)`. -/
  | sdst
  /-- `write_wave_mask_scalar(sdst, wf, result); wf.set_exec(result)`. -/
  | sdstExec

end RjIsa.Exec.Vint

namespace RjIsa.Glue

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Vint RjArith

/-- The mirror of a compare entry point (the `wave64` argument of `execute_compare` /
`execute_float_compare`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:56-66 @ e74d2436 -/
def cmpMirror : CmpMirror → Mirror
  | .int w s p => Api.CompareInt.mirrorWave64 w s p
  | .cls w => Api.CompareFp.classMirrorWave64 w
  | .const v w => Api.CompareFp.constantMirrorWave64 v w
  | .fp w p => Api.CompareFpArch.gfx950MirrorWave64 w p
  | .fpConst v w => Api.CompareFpArch.gfx950ConstantMirrorWave64 v w

/-- A predicate that never reads its sources (`F`/`T`/`TRU`): the `constant` argument of the
generated bodies.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:22-31 @ e74d2436 -/
def cmpConstant : CmpMirror → Bool
  | .const .. | .fpConst .. => true
  | _ => false

/-- The writes of a mask commit, in native order.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:585-589,635-648 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:91-115 @ e74d2436 -/
def runMaskCommit (c : WaveConfig) (sd : Opnd) (m : MaskCommit) (r : BitVec 64) :
    Rd (List Write) :=
  match m with
  | .vcc => pure (setVccW c r)
  | .vccExec => pure (setVccW c r ++ setExecW c r)
  | .sdst => writeWaveMaskScalarP c sd r
  | .sdstExec => do
    let w ← writeWaveMaskScalarP c sd r
    pure (w ++ setExecW c r)

/-- An all-zero compare operand of `bits` (a VGPR pair for 64 bits): the inputs of a call that
reads no source (`nullptr` upstream; the entry does not read them).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:29-31 @ e74d2436 -/
def zeroInput (bits : Nat) : Operand := .ofVgprs (zeroVgprs (if bits == 64 then 2 else 1))

/-- One compare source on the lanes of `exec`: `VectorInput64` for 64 bits, `VectorInput32`
otherwise, 16-bit sources keeping the half that `high` selects (bytes `0xC`, else `0x3`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:34-49 @ e74d2436 -/
def compareInputP (c : WaveConfig) (o : Opnd) (exec : BitVec 64) (bits : Nat) (high : Bool) :
    Rd (Operand × List Write) :=
  if bits == 64 then do
    let (v, ws) ← vectorInput64P c o exec
    pure (.ofVgprs (vgprPairOf v), ws)
  else do
    let (v, ws) ← vectorInput32BytesP c o exec
      (if bits == 16 then (if high then 0xC else 0x3) else 0xF)
    pure (.ofVgpr (vgprOf v), ws)

/-- `with_compare_inputs`: a constant predicate or an empty mask reads nothing; otherwise A then
B on the lanes of `exec`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:22-50 @ e74d2436 -/
def compareInputsP (c : WaveConfig) (exec : BitVec 64) (a b : Opnd) (bitsA bitsB : Nat)
    (mods : BitVec 64) (skip : Bool) : Rd (Operand × Operand × List Write) :=
  if skip || exec == 0 then pure (zeroInput bitsA, zeroInput bitsB, [])
  else do
    let (va, wa) ← compareInputP c a exec bitsA (mods &&& aluHighA != 0)
    let (vb, wb) ← compareInputP c b exec bitsB (mods &&& aluHighB != 0)
    pure (va, vb, wa ++ wb)

/-- `execute_compare` with a Wave64 entry: the sources on EXEC (none for a constant predicate or
an empty EXEC); nothing more after a failed read; an error code reports
`UnsupportedOperandValue`; otherwise the commit receives the entry's mask `d`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:52-81 @ e74d2436 -/
def executeCompare (c : WaveConfig) (name : String) (m : CmpMirror) (bitsA bitsB : Nat)
    (mods : BitVec 64) (a b : Opnd) (constant : Bool) (commit : BitVec 64 → Rd (List Write)) :
    Body := do
  let exec ← liftRd (execMaskP c)
  let (va, vb, ws) ← liftRd (compareInputsP c exec a b bitsA bitsB mods constant)
  if failed ws then return { writes := ws }
  let out? ← callMirror name (cmpMirror m)
    (kernelFrame c.arithmeticFlags mods exec [("a", va), ("b", vb)])
  match out? with
  | none => return { writes := ws ++ [.error .unsupportedOperandValue] }
  | some out =>
    let cw ← liftRd (commit (outMask out "d"))
    return { writes := ws ++ cw }

/-- `gfx950_constant_compare_reads_inputs`: gfx950 F/TRU read their sources when reporting
TRAPSTS with DX10_CLAMP clear.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:90-95 @ e74d2436 -/
def gfx950ConstantCompareReadsInputs (flags : BitVec 64) (dx10 : Bool) : Bool :=
  let sem := flags &&& semanticsMask
  !dx10 && (sem == semCompatibility || sem == semStrictWithFpStatus)

/-- The floating compare flags: the CU flags, DX10_CLAMP_OFF when MODE.DX10_CLAMP is clear (the
generated bodies), FLUSH_INPUT_DENORMALS when the FP32 (or FP16/FP64) input-denormal bit of MODE
is clear and IEEE_MODE from MODE (`execute_float_compare`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:105-112 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:658-659,669,683-684,713-714 @ e74d2436 -/
def floatCompareFlags (flags : BitVec 64) (mode : BitVec 32) (bits : Nat) : BitVec 64 :=
  let flags := if mode.getLsbD 8 then flags else flags ||| fpDx10ClampOff
  let denormIn := if bits == 32 then mode.getLsbD 4 else mode.getLsbD 6
  let flags := if denormIn then flags else flags ||| fpFlushInputDenormals
  if mode.getLsbD 9 then flags ||| fpIeeeMode else flags

/-- `execute_float_compare` with a Wave64 gfx950 entry and `observe_full_exec = false`: the
sources on EXEC (none for F/TRU unless `gfx950_constant_compare_reads_inputs`, none for an empty
EXEC); nothing more after a failed read; an error code reports `UnsupportedOperandValue`;
otherwise the commit receives the mask `d`, TRAPSTS gains the reported causes and they are
raised as pending ALU causes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:97-142 @ e74d2436 -/
def executeFloatCompare (c : WaveConfig) (name : String) (m : CmpMirror) (bits : Nat)
    (mods : BitVec 64) (a b : Opnd) (commit : BitVec 64 → Rd (List Write)) : Body := do
  let mode ← liftRd (getCell .mode)
  let flags := floatCompareFlags c.arithmeticFlags mode bits
  let skip := cmpConstant m && !gfx950ConstantCompareReadsInputs c.arithmeticFlags (mode.getLsbD 8)
  let exec ← liftRd (execMaskP c)
  let (va, vb, ws) ← liftRd (compareInputsP c exec a b bits bits mods skip)
  if failed ws then return { writes := ws }
  let out? ← callMirror name (cmpMirror m)
    (kernelFrame flags mods exec [("a", va), ("b", vb), ("trapsts", .ofWord (0 : BitVec 32))])
  match out? with
  | none => return { writes := ws ++ [.error .unsupportedOperandValue] }
  | some out =>
    let cw ← liftRd (commit (outMask out "d"))
    let causes := outStatus out "trapsts"
    return { writes := ws ++ cw ++ (if causes == 0 then [] else [.bits .trapsts causes causes]),
             causes }

end RjIsa.Glue
