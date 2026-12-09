-- SPDX-License-Identifier: MIT
import RjIsa.Glue.VfpCore
import RjIsa.Perf.Vfp
import RjArith.Api.Register
import RjArith.Api.Fp64

/-!
# VALU floating-point glue: the helper shapes (U-VFP)

Ports of the shared rj-arith helpers the VFP class bodies call, without their SDWA and DPP
branches (the generated bodies take a model gap before any modifier path,
`RjIsa.Exec.Hand.Cdna4.Vfp.modifierGap`). Each helper reads its sources, builds one `Call` and
runs it with `runCall` (`RjIsa.Glue.VfpCore`): the publication, the FP status and the NaN
freedom are shared.

The entry an instruction calls is passed in (`Entry`, the Wave64 mirror); helpers that pick a
fixed entry themselves (`execute_fmac64`, `execute_pair_move`) name it here.
-/

namespace RjIsa.Glue.Vfp

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Vfp RjArith

/-- `execute_float_conversion` without SDWA: an empty EXEC does nothing; the source is read on
EXEC (64-bit pairs from a double, otherwise the selected bytes); the result is a VGPR pair for a
double, otherwise a 32-bit word published with the destination byte mask (direct only for whole
words); TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:330-372 @ e74d2436 -/
def floatConversion (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst src : Opnd)
    (fromDouble toDouble : Bool) (srcBytes dstBytes : BitVec 4 := 0xF) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let (a, ra) ← if fromDouble then do
      let r ← liftRd (vin64 c src exec)
      pure (pairOf r.1, r.2)
    else do
      let r ← liftRd (vin32 c src exec srcBytes)
      pure (v1 r.1, r.2)
  Diag.addEvents (if fromDouble then vin64Ub c [src] exec else []) <| runCall c ra
    { entry := e, flags, mods, inputs := [("a", a)],
      dst := if toDouble then .w64 dst true else .w32 dst (dstBytes == 0xF) dstBytes false,
      mask := exec &&& wm }

/-- `execute_unary32`: an empty EXEC does nothing; the source's selected bytes are read on EXEC;
`write_vector32_result` publishes on EXEC with the destination byte mask (direct only for whole
words). The entries report no FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1031-1050 @ e74d2436 -/
def unary32 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst src : Opnd)
    (srcBytes dstBytes : BitVec 4 := 0xF) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (a, ra) ← liftRd (vin32 c src exec srcBytes)
  runCall c ra
    { entry := e, flags, mods, inputs := [("a", v1 a)],
      dst := .w32 dst (dstBytes == 0xF) dstBytes false, mask := exec, causes := false }

/-- `select_packed_halves` on a 32-bit word with one operand's selectors and sign bits.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:721-729 @ e74d2436 -/
def selectPackedHalves (v : BitVec 32) (low high : Bool) (signs : BitVec 32) : BitVec 32 :=
  let lo := (v >>> (if low then 16 else 0)) &&& 0xFFFF
  let hi := (v >>> (if high then 16 else 0)) <<< 16
  (lo ||| hi) ^^^ ((signs &&& 0x00010001) <<< 15)

/-- `packed_integer_negations`: the NEG/NEG_HI fields on RDNA3+ and CDNA5, 0 elsewhere (gfx950).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:149-156 @ e74d2436 -/
def packedIntegerNegations (f : IsaFamily) (neg negHi : Nat) : BitVec 32 :=
  if f == .rdna3 || f == .rdna3_5 || f == .rdna4 || f == .cdna5 then
    BitVec.ofNat 32 (neg ||| (negHi <<< 16))
  else 0

/-- `VectorInput32::apply_packed_integer_signs`: materialise a signed source and drop its half
selectors from the modifiers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:193-210 @ e74d2436 -/
def applyPackedSigns (v : Nat → BitVec 32) (index : Nat) (negations : BitVec 32)
    (mods : BitVec 64) : (Nat → BitVec 32) × BitVec 64 :=
  let signs := (negations >>> index) &&& 0x00010001
  if signs == 0 then (v, mods)
  else
    let lowHigh := pkLoAHigh <<< index
    let highLow := pkHiALow <<< index
    (fun l => selectPackedHalves (v l) (mods &&& lowHigh != 0) (mods &&& highLow == 0) signs,
     mods &&& ~~~(lowHigh ||| highLow))

/-- `execute_binary32`: an empty EXEC does nothing; A (selected bytes) and B are read on EXEC,
with packed integer signs applied; `write_vector32_result` publishes on EXEC (direct for whole
words or a preserving API). No FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1003-1029 @ e74d2436 -/
def binary32 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b : Opnd)
    (dstBytes : BitVec 4 := 0xF) (negations : BitVec 32 := 0) (aBytes : BitVec 4 := 0xF)
    (preserve : Bool := false) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, ra) ← liftRd (vin32 c a exec aBytes)
  let (vb, rb) ← liftRd (vin32 c b exec)
  let (va, mods) := if negations != 0 then applyPackedSigns va 0 negations mods else (va, mods)
  let (vb, mods) := if negations != 0 then applyPackedSigns vb 1 negations mods else (vb, mods)
  runCall c (ra ++ rb)
    { entry := e, flags, mods, inputs := [("a", v1 va), ("b", v1 vb)],
      dst := .w32 dst (dstBytes == 0xF || preserve) dstBytes preserve, mask := exec,
      causes := false }

/-- `execute_ternary32`: the sources are read on `source_exec_mask & EXEC` (nothing to do when
empty), with byte masks for A and B, packed integer signs and C's count byte; the result is
published on `EXEC & vgpr_write_mask`. No FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1176-1207 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:212-221 @ e74d2436 -/
def ternary32 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b cc : Opnd)
    (aBytes bBytes : BitVec 4 := 0xF) (srcExec : BitVec 64 := BitVec.allOnes 64)
    (negations : BitVec 32 := 0) (countByte : Nat := 0) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let se := srcExec &&& exec
  if se == 0 then return { writes := [] }
  let (va, ra) ← liftRd (vin32 c a se aBytes)
  let (vb, rb) ← liftRd (vin32 c b se bBytes)
  let (vc, rc) ← liftRd (vin32 c cc se)
  let (va, mods) := if negations != 0 then applyPackedSigns va 0 negations mods else (va, mods)
  let (vb, mods) := if negations != 0 then applyPackedSigns vb 1 negations mods else (vb, mods)
  let (vc, mods) := if negations != 0 then applyPackedSigns vc 2 negations mods else (vc, mods)
  let vc := if countByte == 0 then vc else fun l => vc l >>> (8 * countByte)
  runCall c (ra ++ rb ++ rc)
    { entry := e, flags, mods,
      inputs := [("a", v1 va), ("b", v1 vb), ("c", v1 vc)],
      dst := .w32 dst true 0xF false, mask := exec &&& wm, causes := false }

/-- `execute_float_unary32` (`execute_float_unary32_with_writer` and its default writer): an
empty EXEC does nothing; the guest FP32 controls are added (rounding only with
`guest_rounding`); the source is read on EXEC; the call's mask is `EXEC & vgpr_write_mask`, or
all of EXEC for the Compatibility all-EXEC status forms (then the direct store needs a full
write mask); TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:370-421 @ e74d2436 -/
def floatUnary32 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst src : Opnd)
    (rdna3 : Bool) (guestRounding : Bool := false) (compatAllExec : Bool := false) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let allExec := compatAllExec && (flags &&& semanticsMask) == semCompatibility
  let mask := if allExec then exec else exec &&& wm
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float32Flags mode flags rdna3
  let flags := if !guestRounding then flags &&& ~~~fpRoundMask else flags
  let (a, ra) ← liftRd (vin32 c src exec)
  runCall c ra
    { entry := e, flags, mods, inputs := [("a", v1 a)],
      dst := .w32 dst ((mask &&& ~~~wm) == 0) 0xF false, mask }

/-- `execute_cdna_integral_unary<Half, OldCdna>` without SDWA: an empty EXEC does nothing; FP16
or FP32 guest controls; the source (its selected half for `Half`) is read on EXEC; the result is
published on `EXEC & vgpr_write_mask` (staged for `Half`, with the high half preserved for
HIGH_D and the low half zero-extended on old CDNA). The helper does not commit the reported FP
status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_cdna_unary_exec.h:18-71 @ e74d2436 -/
def cdnaIntegralUnary (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst src : Opnd)
    (half oldCdna : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := if half then float16Flags mode flags oldCdna else float32Flags mode flags oldCdna
  let (a, ra) ← liftRd (vin32 c src exec
    (if half then (if mods &&& aluHighA != 0 then 0xC else 0x3) else 0xF))
  let bm : BitVec 4 := if !half then 0xF else if mods &&& aluHighD != 0 then 0xC
    else if oldCdna then 0xF else 0x3
  runCall c ra
    { entry := e, flags, mods, inputs := [("a", v1 a)],
      dst := .w32 dst (!half) bm false, mask := exec &&& wm, causes := false }

/-- `execute_float_unary64`: an empty EXEC does nothing; FP16/FP64 guest controls (no rounding or
DX10 switch for an integer result); the source pair is read on EXEC; the result is a pair, or
one word for an integer result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:452-485 @ e74d2436 -/
def floatUnary64 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst src : Opnd)
    (rdna3 : Bool) (integerResult : Bool := false) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float16F64Flags mode flags rdna3
  let flags := if integerResult then flags &&& ~~~(fpRoundMask ||| fpDx10ClampOff) else flags
  let (a, ra) ← liftRd (vin64 c src exec)
  Diag.addEvents (vin64Ub c [src] exec) <| runCall c ra
    { entry := e, flags, mods, inputs := [("a", pairOf a)],
      dst := if integerResult then .w32 dst true 0xF false else .w64 dst true, mask := exec &&& wm }

/-- `execute_float_binary64`: FP16/FP64 guest controls; both pairs read on EXEC; a pair result;
TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:492-519 @ e74d2436 -/
def floatBinary64 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b : Opnd)
    (rdna3 : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float16F64Flags mode flags rdna3
  let (va, ra) ← liftRd (vin64 c a exec)
  let (vb, rb) ← liftRd (vin64 c b exec)
  Diag.addEvents (vin64Ub c [a, b] exec) <| runCall c (ra ++ rb)
    { entry := e, flags, mods, inputs := [("a", pairOf va), ("b", pairOf vb)],
      dst := .w64 dst true, mask := exec &&& wm }

/-- `execute_float64_word`: an FP64 pair and an integer word; rounding and the DX10 switch are
dropped unless LDEXP or `preop_rounding`; a pair result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:521-554 @ e74d2436 -/
def float64Word (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b : Opnd)
    (rdna3 ldexp : Bool) (preopRounding : Bool := false) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float16F64Flags mode flags rdna3
  let flags := if !ldexp && !preopRounding then flags &&& ~~~(fpRoundMask ||| fpDx10ClampOff)
    else flags
  let (va, ra) ← liftRd (vin64 c a exec)
  let (vb, rb) ← liftRd (vin32 c b exec)
  Diag.addEvents (vin64Ub c [a] exec) <| runCall c (ra ++ rb)
    { entry := e, flags, mods, inputs := [("a", pairOf va), ("b", v1 vb)],
      dst := .w64 dst true, mask := exec &&& wm }

/-- `execute_float_pack`: no guest controls; the sources' selected halves (`half_sources`) or
words are read on EXEC; a whole-word result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:556-584 @ e74d2436 -/
def floatPack (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b : Opnd)
    (halfSources : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let aBytes : BitVec 4 := if halfSources then (if mods &&& aluHighA != 0 then 0xC else 0x3) else 0xF
  let bBytes : BitVec 4 := if halfSources then (if mods &&& aluHighB != 0 then 0xC else 0x3) else 0xF
  let (va, ra) ← liftRd (vin32 c a exec aBytes)
  let (vb, rb) ← liftRd (vin32 c b exec bBytes)
  runCall c (ra ++ rb)
    { entry := e, flags, mods, inputs := [("a", v1 va), ("b", v1 vb)],
      dst := .w32 dst true 0xF false, mask := exec &&& wm }

/-- The low 32 lanes of a Wave64 VGPR (the Wave32 arrays of `mul_f32_compatibility_staged`).

Upstream: emulation/rocjitsu/lib/arith/src/fp/binary.cpp:1052-1075 @ e74d2436 -/
def low32 (v : Vgpr 64) : Vgpr 32 := Vector.ofFn fun i => v[i.val]'(by have := i.isLt; omega)

/-- `rocjitsu::arith::mul_f32_compatibility_staged`: the Compatibility FP32 MUL of VM-routed
operands with separate participating (`exec`) and written (`writeMask`) lanes: gfx1250 runs
`binary_policy<Mul, false, true>`, otherwise `binary_policy<Mul, rdna3>`, on 32 or 64 lanes
(`binaryPolicy`, `binaryPolicyWave64`) with `writeMask` as the allowed writes, so the range and
status classification observes every lane of `exec` and the result and the gfx12 INVALID
classifier only the written lanes. The modifiers are the call's low 32 bits (no DPP control:
the sources are already routed). The causes are added to `trapsts` as the entries do. As a
`Mirror` it ignores the frame's EXEC (the store mask the publication hands it).

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/internal/compatibility.h:12-21 @ e74d2436
Upstream: emulation/rocjitsu/lib/arith/src/fp/binary.cpp:1052-1075 @ e74d2436 -/
def mulF32CompatibilityStaged (exec writeMask : BitVec 64) (lanes : Nat) (rdna3 gfx1250 : Bool) :
    Mirror := fun f => do
  let status ← f.word "trapsts" 32
  let mods := (← f.instructionFlags) &&& 0xFFFFFFFF
  let t : Amdgpu.Fp32Target := if gfx1250 then .gfx1250 else ⟨rdna3, false⟩
  let d ← f.vgpr "d" 64
  let a ← f.vgpr "a" 64
  let b ← f.vgpr "b" 64
  if lanes == 32 then
    let r ← Amdgpu.Fp.binaryPolicy .mul t f.flags (exec.setWidth 32) mods (low32 d) (low32 a)
      (low32 b) (writeMask.setWidth 32)
    return Api.fpBinaryOut f.flags "trapsts" status r
  else
    let r ← Amdgpu.Fp.binaryPolicyWave64 .mul t f.flags exec mods d a b writeMask
    return Api.fpBinaryOut f.flags "trapsts" status r

/-- `execute_float_binary32` (`execute_float_binary32_with_writer` and its default writer): an
empty EXEC does nothing; FP32 guest controls; both sources read on EXEC; stop after a failed
read; the Compatibility MUL whose write mask differs from EXEC (a DPP row or bank mask) runs
`mulF32CompatibilityStaged` on EXEC and the write mask and publishes its results on the write
mask (an error is `UnsupportedOperandValue`); an empty write mask only validates (a call with no
destination); otherwise the result is published on `EXEC & vgpr_write_mask`; TRAPSTS gains the
causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:630-705 @ e74d2436 -/
def floatBinary32 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b : Opnd)
    (rdna3 : Bool) (compatMul : Bool := false) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let statusUsesExec := compatMul && (flags &&& semanticsMask) == semCompatibility
  let wm ← liftRd (vgprWriteMaskP c)
  let writeMask := exec &&& wm
  let mode ← liftRd (getCell .mode)
  let flags := float32Flags mode flags rdna3
  let (va, ra) ← liftRd (vin32 c a exec)
  let (vb, rb) ← liftRd (vin32 c b exec)
  if failed (ra ++ rb) then return { writes := ra ++ rb }
  if statusUsesExec && writeMask != exec then
    let staged : Entry := ⟨"mul_f32_compatibility_staged",
      mulF32CompatibilityStaged exec writeMask c.lanes rdna3 (c.family == .cdna5)⟩
    runCall c (ra ++ rb)
      { entry := staged, flags, mods, inputs := [("a", v1 va), ("b", v1 vb)],
        dst := .w32 dst true 0xF false, mask := writeMask }
  else
    let k : Call :=
      { entry := e, flags, mods, inputs := [("a", v1 va), ("b", v1 vb)],
        dst := if writeMask == 0 then .none else .w32 dst true 0xF false, mask := writeMask }
    runCall c (ra ++ rb) k

/-- `execute_float_fma32<Dx9>`: FP32 guest controls; A, B and the addend read on EXEC; a
whole-word result on `EXEC & vgpr_write_mask`; TRAPSTS gains the causes on success (the DX9
entries report none).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:705-745 @ e74d2436 -/
def floatFma32 (c : WaveConfig) (e : Entry) (dx9 : Bool) (flags mods : BitVec 64)
    (dst a b cc : Opnd) (rdna3 : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float32Flags mode flags rdna3
  let (va, ra) ← liftRd (vin32 c a exec)
  let (vb, rb) ← liftRd (vin32 c b exec)
  let (vc, rc) ← liftRd (vin32 c cc exec)
  runCall c (ra ++ rb ++ rc)
    { entry := e, flags, mods,
      inputs := [("a", v1 va), ("b", v1 vb), ("c", v1 vc)],
      dst := .w32 dst true 0xF false, mask := exec &&& wm, causes := !dx9 }

/-- The guest flags of `execute_mixed_fma`: the FP32 or FP16 rounding mode by output width, the
gfx908 intermediate rounding, DX10 on RDNA3, the per-format input denormal controls, the output
denormal control, IEEE and FP16_OVFL for half outputs.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:760-794 @ e74d2436 -/
def mixedFmaFlags (mode : BitVec 32) (flags : BitVec 64) (halfOutput rdna3 preserveHalfDenormals
    gfx908 : Bool) : BitVec 64 :=
  let denorm32 := if preserveHalfDenormals && halfOutput then 3 else modeDenormF32 mode
  let denorm16 := if gfx908 then denorm32 else if preserveHalfDenormals then 3
    else modeDenormF16F64 mode
  let rounding := if halfOutput then modeRoundF16F64 mode else modeRoundF32 mode
  let flags := flags ||| (rounding <<< 24)
  let flags := if gfx908 && halfOutput then flags ||| (modeRoundF32 mode <<< 28) else flags
  let flags := if rdna3 && !modeDx10Clamp mode then flags ||| fpDx10ClampOff else flags
  let flags := if ((denorm32 ^^^ denorm16) &&& 1) != 0 then
      flags ||| (if denorm16 &&& 1 != 0 then fpPreserveInputDenormalsF16 else fpFlushInputDenormalsF16)
    else flags
  let flags := if denorm32 &&& 1 == 0 then flags ||| fpFlushInputDenormals else flags
  let flags := if ((if halfOutput then denorm16 else denorm32) &&& 2) == 0 then
      flags ||| fpFlushOutputDenormals else flags
  let flags := if modeIeee mode then flags ||| fpIeeeMode else flags
  if halfOutput && modeFp16Ovfl mode then flags ||| fp16Ovfl else flags

/-- `execute_mixed_fma`: one word per source, an FP16 source (MIX_F16) reading its selected half
and a narrowed inline FP32 constant replicated; a whole FP32 word or the selected FP16 half
(staged); TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:746-821 @ e74d2436 -/
def mixedFma (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b cc : Opnd)
    (narrow : Nat) (dstBytes : BitVec 4) (rdna3 : Bool) (preserveHalfDenormals : Bool := false)
    (gfx908 : Bool := false) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let halfSources := (mods >>> 13) &&& 7
  let halfOutput := dstBytes != 0xF
  let flags := mixedFmaFlags mode flags halfOutput rdna3 preserveHalfDenormals gfx908
  let srcBytes := fun (s : Nat) =>
    if !halfSources.getLsbD s then (0xF : BitVec 4)
    else if mods &&& (aluHighA <<< s) != 0 then 0xC else 0x3
  let (va, ra) ← liftRd (packedFloatInput c a exec (narrow &&& 1 != 0) (narrow &&& 1 != 0) false
    (srcBytes 0))
  let (vb, rb) ← liftRd (packedFloatInput c b exec (narrow &&& 2 != 0) (narrow &&& 2 != 0) false
    (srcBytes 1))
  let (vc, rc) ← liftRd (packedFloatInput c cc exec (narrow &&& 4 != 0) (narrow &&& 4 != 0) false
    (srcBytes 2))
  runCall c (ra ++ rb ++ rc)
    { entry := e, flags, mods,
      inputs := [("a", v1 va), ("b", v1 vb), ("c", v1 vc)],
      dst := .w32 dst (!halfOutput) dstBytes false, mask := exec &&& wm }

/-- `execute_byte_pack`: no guest controls; the value, selector and preserved word read on EXEC;
a whole-word result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:823-854 @ e74d2436 -/
def bytePack (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b cc : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, ra) ← liftRd (vin32 c a exec)
  let (vb, rb) ← liftRd (vin32 c b exec)
  let (vc, rc) ← liftRd (vin32 c cc exec)
  runCall c (ra ++ rb ++ rc)
    { entry := e, flags, mods,
      inputs := [("a", v1 va), ("b", v1 vb), ("c", v1 vc)],
      dst := .w32 dst true 0xF false, mask := exec &&& wm }

/-- `execute_dot2_f32`: no guest controls; A and B as packed float inputs (narrowed or replicated
constants, BF16 narrowing for BF16 dots), C read on EXEC; a whole-word result; TRAPSTS gains the
causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:940-970 @ e74d2436 -/
def dot2F32 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b cc : Opnd) (bf16 : Bool)
    (narrow replicate : Nat) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, ra) ← liftRd (packedFloatInput c a exec (narrow &&& 1 != 0) (replicate &&& 1 != 0) bf16)
  let (vb, rb) ← liftRd (packedFloatInput c b exec (narrow &&& 2 != 0) (replicate &&& 2 != 0) bf16)
  let (vc, rc) ← liftRd (vin32 c cc exec)
  runCall c (ra ++ rb ++ rc)
    { entry := e, flags, mods,
      inputs := [("a", v1 va), ("b", v1 vb), ("c", v1 vc)],
      dst := .w32 dst true 0xF false, mask := exec &&& wm }

/-- `execute_float_unary16` with `HalfUnaryWriter{low_zeroes_high}` (also the non-SDWA branch of
`sdwa_half_math_writer`): FP16 guest controls (rounding only with `guest_rounding`); the
source's selected half read on EXEC; a staged result with the high half (HIGH_D), the whole
word (`zero_extend_low`, or a low half when the writer zeroes the high half) or the low half;
TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1015-1093 @ e74d2436 -/
def floatUnary16 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst src : Opnd)
    (rdna3 : Bool) (guestRounding : Bool := false) (zeroExtendLow : Bool := false)
    (lowZeroesHigh : Bool := false) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float16Flags mode flags rdna3
  let flags := if !guestRounding then flags &&& ~~~fpRoundMask else flags
  let (a, ra) ← liftRd (vin32 c src exec (if mods &&& aluHighA != 0 then 0xC else 0x3))
  let bm : BitVec 4 := if mods &&& aluHighD != 0 then 0xC else if zeroExtendLow then 0xF else 0x3
  let bm := if lowZeroesHigh && bm == 0x3 then 0xF else bm
  runCall c ra
    { entry := e, flags, mods, inputs := [("a", v1 a)],
      dst := .w32 dst false bm false, mask := exec &&& wm }

/-- `execute_float_binary16`: FP16 guest controls; both sources' selected halves read on EXEC; a
staged result with the selected byte mask; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1168-1199 @ e74d2436 -/
def floatBinary16 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b : Opnd)
    (rdna3 : Bool) (zeroExtendLow : Bool := false) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float16Flags mode flags rdna3
  let (va, ra) ← liftRd (vin32 c a exec (if mods &&& aluHighA != 0 then 0xC else 0x3))
  let (vb, rb) ← liftRd (vin32 c b exec (if mods &&& aluHighB != 0 then 0xC else 0x3))
  let bm : BitVec 4 := if mods &&& aluHighD != 0 then 0xC else if zeroExtendLow then 0xF else 0x3
  runCall c (ra ++ rb)
    { entry := e, flags, mods, inputs := [("a", v1 va), ("b", v1 vb)],
      dst := .w32 dst false bm false, mask := exec &&& wm }

/-- `execute_float_ternary64`: FP16/FP64 guest controls; three pairs read on EXEC; a pair
result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1203-1232 @ e74d2436 -/
def floatTernary64 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b cc : Opnd)
    (rdna3 : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float16F64Flags mode flags rdna3
  let (va, ra) ← liftRd (vin64 c a exec)
  let (vb, rb) ← liftRd (vin64 c b exec)
  let (vc, rc) ← liftRd (vin64 c cc exec)
  Diag.addEvents (vin64Ub c [a, b, cc] exec) <| runCall c (ra ++ rb ++ rc)
    { entry := e, flags, mods,
      inputs := [("a", pairOf va), ("b", pairOf vb), ("c", pairOf vc)],
      dst := .w64 dst true, mask := exec &&& wm }

/-- `execute_float_ternary32`: FP32 guest controls; three words read on EXEC; a whole-word
result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1234-1264 @ e74d2436 -/
def floatTernary32 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b cc : Opnd)
    (rdna3 : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float32Flags mode flags rdna3
  let (va, ra) ← liftRd (vin32 c a exec)
  let (vb, rb) ← liftRd (vin32 c b exec)
  let (vc, rc) ← liftRd (vin32 c cc exec)
  runCall c (ra ++ rb ++ rc)
    { entry := e, flags, mods,
      inputs := [("a", v1 va), ("b", v1 vb), ("c", v1 vc)],
      dst := .w32 dst true 0xF false, mask := exec &&& wm }

/-- `execute_float_ternary16`: FP16 guest controls; the three sources' selected halves read on
EXEC; a staged result with the selected byte mask; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1266-1300 @ e74d2436 -/
def floatTernary16 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b cc : Opnd)
    (rdna3 : Bool) (zeroExtendLow : Bool := false) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float16Flags mode flags rdna3
  let (va, ra) ← liftRd (vin32 c a exec (if mods &&& aluHighA != 0 then 0xC else 0x3))
  let (vb, rb) ← liftRd (vin32 c b exec (if mods &&& aluHighB != 0 then 0xC else 0x3))
  let (vc, rc) ← liftRd (vin32 c cc exec (if mods &&& aluHighC != 0 then 0xC else 0x3))
  let bm : BitVec 4 := if mods &&& aluHighD != 0 then 0xC else if zeroExtendLow then 0xF else 0x3
  runCall c (ra ++ rb ++ rc)
    { entry := e, flags, mods,
      inputs := [("a", v1 va), ("b", v1 vb), ("c", v1 vc)],
      dst := .w32 dst false bm false, mask := exec &&& wm }

/-- `execute_packed_binary16`: FP16 guest controls; both sources as packed float inputs (inline
FP32 constants narrowed); a whole-word result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1302-1330 @ e74d2436 -/
def packedBinary16 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b : Opnd)
    (rdna3 : Bool) (narrow : Nat) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float16Flags mode flags rdna3
  let (va, ra) ← liftRd (packedFloatInput c a exec (narrow &&& 1 != 0) false)
  let (vb, rb) ← liftRd (packedFloatInput c b exec (narrow &&& 2 != 0) false)
  runCall c (ra ++ rb)
    { entry := e, flags, mods, inputs := [("a", v1 va), ("b", v1 vb)],
      dst := .w32 dst true 0xF false, mask := exec &&& wm }

/-- `execute_packed_fma16<Accumulate>`: FP16 guest controls; three packed float inputs; an
accumulating entry takes C as its initial `d` (the direct store's storage is already C) and no
C operand; a whole-word result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1332-1378 @ e74d2436 -/
def packedFma16 (c : WaveConfig) (e : Entry) (accumulate : Bool) (flags mods : BitVec 64)
    (dst a b cc : Opnd) (rdna3 : Bool) (narrow replicate : Nat) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float16Flags mode flags rdna3
  let (va, ra) ← liftRd (packedFloatInput c a exec (narrow &&& 1 != 0) (replicate &&& 1 != 0))
  let (vb, rb) ← liftRd (packedFloatInput c b exec (narrow &&& 2 != 0) (replicate &&& 2 != 0))
  let (vc, rc) ← liftRd (packedFloatInput c cc exec (narrow &&& 4 != 0) (replicate &&& 4 != 0))
  let k : Call := if accumulate then
      { entry := e, flags, mods, inputs := [("a", v1 va), ("b", v1 vb)],
        dst := .w32 dst true 0xF false, mask := exec &&& wm, dInit := some fun _ l => vc l }
    else
      { entry := e, flags, mods, inputs := [("a", v1 va), ("b", v1 vb), ("c", v1 vc)],
        dst := .w32 dst true 0xF false, mask := exec &&& wm }
  runCall c (ra ++ rb ++ rc) k

/-- `execute_packed_fma32`: FP32 guest controls; three packed word pairs (`read_lane_pair32`,
`Preserve` on old CDNA, else `Replicate32`); a pair result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_packed_f32_exec.h:15-42 @ e74d2436 -/
def packedFma32 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b cc : Opnd)
    (oldCdna : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float32Flags mode flags oldCdna
  let (va, ra) ← liftRd (vinPair32 c a exec oldCdna)
  let (vb, rb) ← liftRd (vinPair32 c b exec oldCdna)
  let (vc, rc) ← liftRd (vinPair32 c cc exec oldCdna)
  let wm ← liftRd (vgprWriteMaskP c)
  Diag.addEvents (vinPair32Ub c [a, b, cc] exec oldCdna) <| runCall c (ra ++ rb ++ rc)
    { entry := e, flags, mods,
      inputs := [("a", pairOf va), ("b", pairOf vb), ("c", pairOf vc)],
      dst := .w64 dst true, mask := exec &&& wm }

/-- `execute_packed_binary32`: as `execute_packed_fma32` with two sources.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_packed_f32_exec.h:45-70 @ e74d2436 -/
def packedBinary32 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst a b : Opnd)
    (oldCdna : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float32Flags mode flags oldCdna
  let (va, ra) ← liftRd (vinPair32 c a exec oldCdna)
  let (vb, rb) ← liftRd (vinPair32 c b exec oldCdna)
  let wm ← liftRd (vgprWriteMaskP c)
  Diag.addEvents (vinPair32Ub c [a, b] exec oldCdna) <| runCall c (ra ++ rb)
    { entry := e, flags, mods, inputs := [("a", pairOf va), ("b", pairOf vb)],
      dst := .w64 dst true, mask := exec &&& wm }

/-- `execute_fmac64<OldCdna>` on gfx950: FP16/FP64 guest controls on the CU flags; A, B and the
destination pair read on EXEC; `rj_arith_v_fmac_f64_w64_gfx950` with the destination as its
initial `d` on the written lanes; a pair result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_fma64_variants_exec.h:13-59 @ e74d2436 -/
def fmac64 (c : WaveConfig) (oldCdna : Bool) (mods : BitVec 64) (dst a b : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let mode ← liftRd (getCell .mode)
  let flags := float16F64Flags mode c.arithmeticFlags oldCdna
  let (va, ra) ← liftRd (vin64 c a exec)
  let (vb, rb) ← liftRd (vin64 c b exec)
  let (vc, rc) ← liftRd (vin64 c dst exec)
  Diag.addEvents (vin64Ub c [a, b, dst] exec) <| runCall c (ra ++ rb ++ rc)
    { entry := ⟨"rj_arith_v_fmac_f64_w64_gfx950", RjArith.Api.rj_arith_v_fmac_f64_w64_gfx950⟩,
      flags, mods, inputs := [("a", pairOf va), ("b", pairOf vb)],
      dst := .w64 dst true, mask := exec &&& wm,
      dInit := some fun r l => if r == 0 then (vc l).setWidth 32 else (vc l).extractLsb' 32 32 }

/-- `execute_pair_move<Packed>`: an empty EXEC does nothing; the numeric pairs read on EXEC;
`rj_arith_v_pk_mov_b32_w64` (packed) or `rj_arith_v_mov_b64_w64` with the CU flags; a pair result
on `EXEC & vgpr_write_mask`. No FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:559-592 @ e74d2436 -/
def pairMove (c : WaveConfig) (packed : Bool) (mods : BitVec 64) (dst a : Opnd) (b : Option Opnd) :
    Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, ra) ← liftRd (vin64 c a exec)
  let (vb, rb) ← match b with
    | some b => liftRd (vin64 c b exec)
    | none => pure (fun _ => 0, [])
  let wm ← liftRd (vgprWriteMaskP c)
  let e : Entry := if packed then ⟨"rj_arith_v_pk_mov_b32_w64", RjArith.Api.rj_arith_v_pk_mov_b32_w64⟩
    else ⟨"rj_arith_v_mov_b64_w64", RjArith.Api.rj_arith_v_mov_b64_w64⟩
  Diag.addEvents (vin64Ub c (a :: b.toList) exec) <| runCall c (ra ++ rb)
    { entry := e, flags := c.arithmeticFlags, mods,
      inputs := [("a", pairOf va)] ++ (if packed then [("b", pairOf vb)] else []),
      dst := .w64 dst true, mask := exec &&& wm, causes := false }

/-- `execute_widen32_to_pair`: an empty EXEC does nothing; the source's selected bytes read on
EXEC; a pair result. No FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1158-1174 @ e74d2436 -/
def widen32ToPair (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst src : Opnd)
    (srcBytes : BitVec 4) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (a, ra) ← liftRd (vin32 c src exec srcBytes)
  runCall c ra
    { entry := e, flags, mods, inputs := [("a", v1 a)], dst := .w64 dst true,
      mask := exec, causes := false }

end RjIsa.Glue.Vfp
