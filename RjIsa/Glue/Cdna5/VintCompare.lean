-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Cdna5.VintCore
import RjArith.Api.CompareInt
import RjArith.Api.CompareFp

/-!
# Compare glue on cdna5 (unit p8-vint)

Ports of `execute_compare` and `execute_float_compare` (`rj_arith_compare_exec.h`) with the Wave32
entries the gfx1250 compare bodies call, over the sources with their DPP read delegates
(`RjIsa.Exec.Cdna5.Src`), and the mask commits of those bodies:

* `MaskCommit`: `set_vcc_mask` (VOPC CMP), `set_exec` (VOPC and VOP3 CMPX),
  `write_wave_mask_scalar(sdst)` (VOP3 CMP). In Wave32 `set_vcc_mask` and `set_exec` replace the
  lane bits and keep VCC_HI / EXEC_HI (`setVccW`, `setExecW`); the scalar destination is one SGPR.
* `executeCompare`: the sources on EXEC (none for a constant predicate or an empty EXEC).
* `executeFloatCompare`: the gfx1250 floating compares pass `observe_full_exec = true`, so their
  sources are read on the full EXEC while the entry runs with the caller's EXEC argument (the
  DPP16 bodies narrow it by `row_bank_mask & source_write_mask`); the flags gain
  FLUSH_INPUT_DENORMALS and IEEE_MODE from MODE; TRAPSTS gains the reported causes.
-/

namespace RjIsa.Exec.Cdna5.Vint

/-- Where a compare or carry mask goes on cdna5. -/
inductive MaskCommit where
  /-- `wf.set_vcc_mask(result)`. -/
  | vcc
  /-- `wf.set_exec(result)` (CMPX). -/
  | exec
  /-- `write_wave_mask_scalar(sdst, wf, result)`. -/
  | sdst
  deriving DecidableEq, Repr

end RjIsa.Exec.Cdna5.Vint

namespace RjIsa.Glue.Cdna5

open RjIsa.Operand (Rd Write failed execMaskP getCell setVccW setExecW)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Hand.Cdna5 RjArith
open RjIsa.Exec.Cdna5.Vint (MaskCommit)

/-- The writes of a mask commit: `set_vcc_mask` and `set_exec` keep the non-lane bits of a Wave32
wave; `write_wave_mask_scalar` writes one SGPR in Wave32.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:586-589,635-648 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:91-115 @ e74d2436 -/
def runMaskCommit (c : WaveConfig) (sd : Opnd) : MaskCommit → BitVec 64 → Rd (List Write)
  | .vcc, r => pure (setVccW c r)
  | .exec, r => pure (setExecW c r)
  | .sdst, r => writeWaveMaskScalarP c sd r

/-- An all-zero compare operand of `bits` (a VGPR pair for 64 bits): the inputs of a call that
reads no source (`nullptr` upstream; the entry does not read them).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:30-32 @ e74d2436 -/
def zeroInput (bits : Nat) : RjArith.Operand := zeros32 (if bits == 64 then 2 else 1)

/-- One compare source on the lanes of `exec`: `VectorInput64` for 64 bits, `VectorInput32`
otherwise, a 16-bit source keeping the half `high` selects (bytes `0xC`, else `0x3`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:33-49 @ e74d2436 -/
def compareInputP (c : WaveConfig) (s : Src) (exec : BitVec 64) (bits : Nat) (high : Bool) :
    Rd (RjArith.Operand × List Write) :=
  if bits == 64 then do
    let (v, ws) ← srcInput64P c s exec
    pure (pair32 v, ws)
  else do
    let (v, ws) ← srcInput32BytesP c s exec
      (if bits == 16 then (if high then 0xC else 0x3) else 0xF)
    pure (lanes32 v, ws)

/-- `with_compare_inputs<Bits, SecondBits>`: a constant predicate or an empty mask reads nothing;
otherwise A then B on the lanes of `exec`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:23-50 @ e74d2436 -/
def compareInputsP (c : WaveConfig) (exec : BitVec 64) (a b : Src) (bitsA bitsB : Nat)
    (mods : BitVec 64) (skip : Bool) : Rd (RjArith.Operand × RjArith.Operand × List Write) :=
  if skip || exec == 0 then pure (zeroInput bitsA, zeroInput bitsB, [])
  else do
    let (va, wa) ← compareInputP c a exec bitsA (mods &&& aluHighA != 0)
    let (vb, wb) ← compareInputP c b exec bitsB (mods &&& aluHighB != 0)
    pure (va, vb, wa ++ wb)

/-- `execute_compare<Bits, SecondBits>` with a Wave32 entry: the sources on EXEC (none for a
constant predicate or an empty EXEC); nothing more after a failed read; an error code reports
`UnsupportedOperandValue`; otherwise the commit receives the entry's mask `d`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:52-81 @ e74d2436 -/
def executeCompare (c : WaveConfig) (name : String) (m : Mirror) (bitsA bitsB : Nat)
    (mods : BitVec 64) (a b : Src) (constant : Bool) (commit : BitVec 64 → Rd (List Write)) :
    Body := do
  let exec ← liftRd (execMaskP c)
  let (va, vb, ws) ← liftRd (compareInputsP c exec a b bitsA bitsB mods constant)
  if failed ws then return { writes := ws }
  let out? ← callMirror name m (frame32 c.arithmeticFlags mods exec [("a", va), ("b", vb)])
  match out? with
  | none => return { writes := ws ++ [.error .unsupportedOperandValue] }
  | some out =>
    let cw ← liftRd (commit (outMask out "d"))
    return { writes := ws ++ cw }

/-- The floating compare flags of `execute_float_compare`: the CU flags, FLUSH_INPUT_DENORMALS
when the FP32 (or FP16/FP64) input-denormal bit of MODE is clear, and IEEE_MODE from MODE.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:107-113 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:684,713-714 @ e74d2436 -/
def floatCompareFlags (flags : BitVec 64) (mode : BitVec 32) (bits : Nat) : BitVec 64 :=
  let denormIn := if bits == 32 then mode.getLsbD 4 else mode.getLsbD 6
  let flags := if denormIn then flags else flags ||| fpFlushInputDenormals
  if mode.getLsbD 9 then flags ||| fpIeeeMode else flags

/-- `execute_float_compare<Bits>` with a Wave32 entry and `observe_full_exec = true`: the sources
on the full EXEC (none for a constant predicate or an empty EXEC); the entry runs with the
caller's EXEC argument `narrow exec` (`exec_mask &= exec()`); nothing more after a failed read;
an error code reports `UnsupportedOperandValue`; otherwise the commit receives the mask `d`,
TRAPSTS gains the reported causes and they are raised as pending ALU causes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_compare_exec.h:97-142 @ e74d2436 -/
def executeFloatCompare (c : WaveConfig) (name : String) (m : Mirror) (bits : Nat)
    (mods : BitVec 64) (a b : Src) (constant : Bool) (narrow : BitVec 64 → BitVec 64)
    (commit : BitVec 64 → Rd (List Write)) : Body := do
  let mode ← liftRd (getCell .mode)
  let flags := floatCompareFlags c.arithmeticFlags mode bits
  let exec ← liftRd (execMaskP c)
  let (va, vb, ws) ← liftRd (compareInputsP c exec a b bits bits mods constant)
  if failed ws then return { writes := ws }
  let out? ← callMirror name m
    (frame32 flags mods (narrow exec &&& exec) [("a", va), ("b", vb), ("trapsts", .ofWord (0 : BitVec 32))])
  match out? with
  | none => return { writes := ws ++ [.error .unsupportedOperandValue] }
  | some out =>
    let cw ← liftRd (commit (outMask out "d"))
    let causes := outStatus out "trapsts"
    return { writes := ws ++ cw ++ (if causes == 0 then [] else [.bits .trapsts causes causes]),
             causes }

end RjIsa.Glue.Cdna5
