-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Cdna5.VfpCore

/-!
# VALU floating-point glue on cdna5: the helper shapes (unit p8-vfp)

Ports of the shared rj-arith helpers the cdna5 VFP class bodies call, on a Wave32 wave (the
cdna4 ports are `RjIsa.Glue.VfpFloat`). Sources are `RjIsa.Exec.Cdna5.Src` (a DPP16/DPP8 body
hands the helper its staged `src0`; `RjIsa.Exec.Families.Cdna5.Dpp`), destinations cdna5
operands. Each helper reads its sources, builds one `Call` and runs it with `runCall`
(`RjIsa.Glue.Cdna5.VfpCore`). The entry is the Wave32 one the instruction passes
(`wave.wf_size() == 32 ? wave32(...) : wave64(...)`). A helper that reads FP64 pairs
(`VectorInput64`) reports each source whose 64-bit scalar selector crosses a register region in
front of the call's events (`Glue.Cdna5.vin64Ub`, as the cdna4 ports do with `vin64Ub`); the
packed FP32 helpers read `Replicate32` pairs on gfx1250 (`oldCdna = false`), which read no
scalar pair.

cdna5 has no SDWA: the helpers' SDWA branches are not reachable (`inst.sdwa_dst_sel_` does not
exist on cdna5 instructions, so `sdwa::write_lane` is `write_lane`).
-/

namespace RjIsa.Glue.Cdna5.Vfp

open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP getCell)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Cdna5.Vfp RjArith
open RjIsa.Exec.Vfp (Entry)
open RjIsa.Exec.Hand.Cdna5 (srcLane64P srcScalar32P)
open RjIsa.Glue.Vfp (float16Flags float16F64Flags modeRoundF32 modeRoundF16F64 modeFp16Ovfl
  modeDenormF16F64 applyPackedSigns mixedFmaFlags)

/-- `execute_float_conversion`: an empty EXEC does nothing; the source is read on EXEC (64-bit
pairs from a double, otherwise the selected bytes); the result is a VGPR pair for a double,
otherwise a 32-bit word published with the destination byte mask (direct only for whole words);
TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:330-367 @ e74d2436 -/
def floatConversion (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (src : Src)
    (fromDouble toDouble : Bool) (srcBytes dstBytes : BitVec 4 := 0xF) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let (a, ra) ← if fromDouble then do
      let r ← liftRd (vin64 c src exec)
      pure (pairOf32 r.1, r.2)
    else do
      let r ← liftRd (vin32 c src exec srcBytes)
      pure (w1 r.1, r.2)
  Diag.addEvents (if fromDouble then Cdna5.vin64Ub c [src] exec else []) <| runCall c ra
    { entry := e, flags, mods, inputs := [("a", a)],
      dst := if toDouble then .w64 dst true else .w32 dst (dstBytes == 0xF) dstBytes false,
      mask := exec &&& wm }

/-- `execute_unary32`: an empty EXEC does nothing; the source's selected bytes are read on EXEC;
`write_vector32_result` publishes on EXEC with the destination byte mask (direct only for whole
words). The entries report no FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1031-1050 @ e74d2436 -/
def unary32 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (src : Src)
    (srcBytes dstBytes : BitVec 4 := 0xF) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (a, ra) ← liftRd (vin32 c src exec srcBytes)
  runCall c ra
    { entry := e, flags, mods, inputs := [("a", w1 a)],
      dst := .w32 dst (dstBytes == 0xF) dstBytes false, mask := exec, causes := false }

/-- `execute_binary32`: an empty EXEC does nothing; A (selected bytes) and B are read on EXEC,
with packed integer signs applied; `write_vector32_result` publishes on EXEC (direct for whole
words or a preserving API). No FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1003-1029 @ e74d2436 -/
def binary32 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (a b : Src)
    (dstBytes : BitVec 4 := 0xF) (negations : BitVec 32 := 0) (aBytes : BitVec 4 := 0xF)
    (preserve : Bool := false) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, ra) ← liftRd (vin32 c a exec aBytes)
  let (vb, rb) ← liftRd (vin32 c b exec)
  let (va, mods) := if negations != 0 then applyPackedSigns va 0 negations mods else (va, mods)
  let (vb, mods) := if negations != 0 then applyPackedSigns vb 1 negations mods else (vb, mods)
  runCall c (ra ++ rb)
    { entry := e, flags, mods, inputs := [("a", w1 va), ("b", w1 vb)],
      dst := .w32 dst (dstBytes == 0xF || preserve) dstBytes preserve, mask := exec,
      causes := false }

/-- `execute_ternary32`: the sources are read on `source_exec_mask & EXEC` (nothing to do when
empty), with byte masks for A and B, packed integer signs and C's count byte; the result is
published on `EXEC & vgpr_write_mask`. No FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1176-1207 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:212-221 @ e74d2436 -/
def ternary32 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (a b cc : Src)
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
      inputs := [("a", w1 va), ("b", w1 vb), ("c", w1 vc)],
      dst := .w32 dst true 0xF false, mask := exec &&& wm, causes := false }

/-- `execute_float_unary32` (`execute_float_unary32_with_writer` and its default writer): an
empty EXEC does nothing; the guest FP32 controls are added (rounding only with
`guest_rounding`); the source is read on EXEC; the call's mask is `EXEC & vgpr_write_mask`, or
all of EXEC for the Compatibility all-EXEC status forms (then the direct store needs a full
write mask); TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:370-421 @ e74d2436 -/
def floatUnary32 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (src : Src)
    (rdna3 : Bool) (guestRounding : Bool := false) (compatAllExec : Bool := false) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let allExec := compatAllExec && (flags &&& semanticsMask) == semCompatibility
  let mask := if allExec then exec else exec &&& wm
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := Glue.float32Flags mode flags rdna3
  let flags := if !guestRounding then flags &&& ~~~fpRoundMask else flags
  let (a, ra) ← liftRd (vin32 c src exec)
  runCall c ra
    { entry := e, flags, mods, inputs := [("a", w1 a)],
      dst := .w32 dst ((mask &&& ~~~wm) == 0) 0xF false, mask }

/-- `execute_exponent_sdwa` on cdna5 (the `src0 == SRC_SDWA` branch of FREXP_EXP; cdna5 has no
SDWA fields, so `sdwa::write_lane` is `write_lane`): an empty EXEC does nothing; the source is
read on EXEC; after a failed read nothing more; the FP32 controls without rounding; the entry
runs on a zero result with `EXEC & vgpr_write_mask` and no modifiers; an error code reports
`UnsupportedOperandValue`; otherwise `write_lane` on those lanes. The reported status is not
committed.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1422-1452 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:902-922 @ e74d2436 -/
def exponentSdwa (c : WaveConfig) (e : Entry) (flags : BitVec 64) (dst : Opnd) (src : Src) :
    Body := do
  if c.waveSize != .w32 then gap s!"{e.name}: Wave64 on cdna5 is not modeled"
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  let (a, ra) ← liftRd (vin32 c src exec)
  if failed ra then return { writes := ra }
  let mode ← liftRd (getCell .mode)
  let flags := Glue.float32Flags mode flags true &&& ~~~fpRoundMask
  let k : Call := { entry := e, flags, mods := 0, inputs := [("a", w1 a)], dst := .none, mask }
  let out? ← invoke k [fun _ => 0] mask
  match out? with
  | none => return { writes := ra ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeLanes32P c dst mask (RjIsa.Exec.Vfp.outLaneReg out "d" 0))
    return { writes := ra ++ ws, allow := allowOf out "d" ws }

/-- `execute_cdna_integral_unary<Half, OldCdna>` without SDWA: an empty EXEC does nothing; FP16
or FP32 guest controls; the source (its selected half for `Half`) is read on EXEC; the result is
published on `EXEC & vgpr_write_mask` (staged for `Half`, with the high half preserved for
HIGH_D and the low half zero-extended on old CDNA). The helper does not commit the reported FP
status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_cdna_unary_exec.h:18-71 @ e74d2436 -/
def cdnaIntegralUnary (c : WaveConfig) (e : Entry) (half oldCdna : Bool) (flags mods : BitVec 64)
    (dst : Opnd) (src : Src) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := if half then float16Flags mode flags oldCdna
    else Glue.float32Flags mode flags oldCdna
  let (a, ra) ← liftRd (vin32 c src exec
    (if half then (if mods &&& aluHighA != 0 then 0xC else 0x3) else 0xF))
  let bm : BitVec 4 := if !half then 0xF else if mods &&& aluHighD != 0 then 0xC
    else if oldCdna then 0xF else 0x3
  runCall c ra
    { entry := e, flags, mods, inputs := [("a", w1 a)],
      dst := .w32 dst (!half) bm false, mask := exec &&& wm, causes := false }

/-- `execute_float_unary64`: an empty EXEC does nothing; FP16/FP64 guest controls (no rounding or
DX10 switch for an integer result); the source pair is read on EXEC; the result is a pair, or
one word for an integer result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:452-485 @ e74d2436 -/
def floatUnary64 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (src : Src)
    (rdna3 : Bool) (integerResult : Bool := false) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float16F64Flags mode flags rdna3
  let flags := if integerResult then flags &&& ~~~(fpRoundMask ||| fpDx10ClampOff) else flags
  let (a, ra) ← liftRd (vin64 c src exec)
  Diag.addEvents (Cdna5.vin64Ub c [src] exec) <| runCall c ra
    { entry := e, flags, mods, inputs := [("a", pairOf32 a)],
      dst := if integerResult then .w32 dst true 0xF false else .w64 dst true, mask := exec &&& wm }

/-- `execute_float_binary64`: FP16/FP64 guest controls; both pairs read on EXEC; a pair result;
TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:492-519 @ e74d2436 -/
def floatBinary64 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (a b : Src)
    (rdna3 : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float16F64Flags mode flags rdna3
  let (va, ra) ← liftRd (vin64 c a exec)
  let (vb, rb) ← liftRd (vin64 c b exec)
  Diag.addEvents (Cdna5.vin64Ub c [a, b] exec) <| runCall c (ra ++ rb)
    { entry := e, flags, mods, inputs := [("a", pairOf32 va), ("b", pairOf32 vb)],
      dst := .w64 dst true, mask := exec &&& wm }

/-- `execute_float64_word`: an FP64 pair and an integer word; rounding and the DX10 switch are
dropped unless LDEXP or `preop_rounding`; a pair result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:521-554 @ e74d2436 -/
def float64Word (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (a b : Src)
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
  Diag.addEvents (Cdna5.vin64Ub c [a] exec) <| runCall c (ra ++ rb)
    { entry := e, flags, mods, inputs := [("a", pairOf32 va), ("b", w1 vb)],
      dst := .w64 dst true, mask := exec &&& wm }

/-- `execute_float_pack`: no guest controls; the sources' selected halves (`half_sources`) or
words are read on EXEC; a whole-word result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:556-584 @ e74d2436 -/
def floatPack (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (a b : Src)
    (halfSources : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let aBytes : BitVec 4 := if halfSources then (if mods &&& aluHighA != 0 then 0xC else 0x3)
    else 0xF
  let bBytes : BitVec 4 := if halfSources then (if mods &&& aluHighB != 0 then 0xC else 0x3)
    else 0xF
  let (va, ra) ← liftRd (vin32 c a exec aBytes)
  let (vb, rb) ← liftRd (vin32 c b exec bBytes)
  runCall c (ra ++ rb)
    { entry := e, flags, mods, inputs := [("a", w1 va), ("b", w1 vb)],
      dst := .w32 dst true 0xF false, mask := exec &&& wm }

/-- `rocjitsu::arith::mul_f32_compatibility_staged` on a Wave32 gfx1250 wave: the Compatibility
FP32 MUL of VM-routed operands with separate participating (`exec`) and written (`writeMask`)
lanes, `binary_policy<Mul, false, true>` on 32 lanes with `writeMask` as the allowed writes
(`RjIsa.Glue.Vfp.mulF32CompatibilityStaged` on Wave32 frames). The modifiers are the call's low
32 bits. As a `Mirror` it ignores the frame's EXEC.

Upstream: emulation/rocjitsu/lib/arith/include/rj_arith/internal/compatibility.h:12-21 @ e74d2436
Upstream: emulation/rocjitsu/lib/arith/src/fp/binary.cpp:1052-1075 @ e74d2436 -/
def mulF32CompatibilityStaged32 (exec writeMask : BitVec 64) : Mirror := fun f => do
  let status ← f.word "trapsts" 32
  let mods := (← f.instructionFlags) &&& 0xFFFFFFFF
  let d ← f.vgpr "d" 32
  let a ← f.vgpr "a" 32
  let b ← f.vgpr "b" 32
  let r ← Amdgpu.Fp.binaryPolicy .mul .gfx1250 f.flags (exec.setWidth 32) mods d a b
    (writeMask.setWidth 32)
  return Api.fpBinaryOut f.flags "trapsts" status r

/-- `execute_float_binary32` (`execute_float_binary32_with_writer` and its default writer): an
empty EXEC does nothing; FP32 guest controls; both sources read on EXEC; stop after a failed
read; the Compatibility MUL whose write mask differs from EXEC (a DPP row or bank mask) runs
`mul_f32_compatibility_staged` on EXEC and the write mask and publishes its results on the write
mask; an empty write mask only validates (a call with no destination); otherwise the result is
published on `EXEC & vgpr_write_mask`; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:630-705 @ e74d2436 -/
def floatBinary32 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (a b : Src)
    (rdna3 : Bool) (compatMul : Bool := false) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let statusUsesExec := compatMul && (flags &&& semanticsMask) == semCompatibility
  let wm ← liftRd (vgprWriteMaskP c)
  let writeMask := exec &&& wm
  let mode ← liftRd (getCell .mode)
  let flags := Glue.float32Flags mode flags rdna3
  let (va, ra) ← liftRd (vin32 c a exec)
  let (vb, rb) ← liftRd (vin32 c b exec)
  if failed (ra ++ rb) then return { writes := ra ++ rb }
  if statusUsesExec && writeMask != exec then
    let staged : Entry := ⟨"mul_f32_compatibility_staged",
      mulF32CompatibilityStaged32 exec writeMask⟩
    runCall c (ra ++ rb)
      { entry := staged, flags, mods, inputs := [("a", w1 va), ("b", w1 vb)],
        dst := .w32 dst true 0xF false, mask := writeMask }
  else
    runCall c (ra ++ rb)
      { entry := e, flags, mods, inputs := [("a", w1 va), ("b", w1 vb)],
        dst := if writeMask == 0 then .none else .w32 dst true 0xF false, mask := writeMask }

/-- `execute_float_fma32<Dx9>`: FP32 guest controls; A, B and the addend read on EXEC; a
whole-word result on `EXEC & vgpr_write_mask`; TRAPSTS gains the causes on success (the DX9
entries report none).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:705-745 @ e74d2436 -/
def floatFma32 (c : WaveConfig) (e : Entry) (dx9 : Bool) (flags mods : BitVec 64) (dst : Opnd)
    (a b cc : Src) (rdna3 : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := Glue.float32Flags mode flags rdna3
  let (va, ra) ← liftRd (vin32 c a exec)
  let (vb, rb) ← liftRd (vin32 c b exec)
  let (vc, rc) ← liftRd (vin32 c cc exec)
  runCall c (ra ++ rb ++ rc)
    { entry := e, flags, mods,
      inputs := [("a", w1 va), ("b", w1 vb), ("c", w1 vc)],
      dst := .w32 dst true 0xF false, mask := exec &&& wm, causes := !dx9 }

/-- `execute_mixed_fma`: one word per source, an FP16 source (MIX_F16) reading its selected half
and a narrowed inline FP32 constant replicated; a whole FP32 word or the selected FP16 half
(staged); TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:746-821 @ e74d2436 -/
def mixedFma (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (a b cc : Src)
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
      inputs := [("a", w1 va), ("b", w1 vb), ("c", w1 vc)],
      dst := .w32 dst (!halfOutput) dstBytes false, mask := exec &&& wm }

/-- `execute_mixed_bf16`: an empty EXEC does nothing; the FP32 (whole-word result) or FP16/FP64
(BF16 half result) rounding mode joins the flags; each source reads its selected half when it is
a BF16 source (MIX_BF16), else its word, on EXEC; the result is published on `EXEC &
vgpr_write_mask` with the destination byte mask (direct only for whole words); TRAPSTS gains the
causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:855-891 @ e74d2436 -/
def mixedBf16 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (a b cc : Src)
    (dstBytes : BitVec 4) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let mode ← liftRd (getCell .mode)
  let flags := flags |||
    ((if dstBytes == 0xF then modeRoundF32 mode else modeRoundF16F64 mode) <<< 24)
  let srcBytes := fun (s : Nat) =>
    if mods &&& (mixBf16A <<< s) == 0 then (0xF : BitVec 4)
    else if mods &&& (aluHighA <<< s) != 0 then 0xC else 0x3
  let (va, ra) ← liftRd (vin32 c a exec (srcBytes 0))
  let (vb, rb) ← liftRd (vin32 c b exec (srcBytes 1))
  let (vc, rc) ← liftRd (vin32 c cc exec (srcBytes 2))
  runCall c (ra ++ rb ++ rc)
    { entry := e, flags, mods,
      inputs := [("a", w1 va), ("b", w1 vb), ("c", w1 vc)],
      dst := .w32 dst (dstBytes == 0xF) dstBytes false, mask := exec &&& wm }

/-- `execute_packed_bf16<Ternary>`: an empty EXEC does nothing; the sources are read on EXEC;
the CU flags with FP16_OVFL; one Wave32 block; a whole-word result on `EXEC &
vgpr_write_mask`; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:893-935 @ e74d2436 -/
def packedBf16 (c : WaveConfig) (e : Entry) (ternary : Bool) (mods : BitVec 64) (dst : Opnd)
    (a b : Src) (cc : Option Src) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, ra) ← liftRd (vin32 c a exec)
  let (vb, rb) ← liftRd (vin32 c b exec)
  let (vc, rc) ← match ternary, cc with
    | true, some s => liftRd (vin32 c s exec)
    | _, _ => pure (fun _ => 0, [])
  let mode ← liftRd (getCell .mode)
  let flags := if modeFp16Ovfl mode then c.arithmeticFlags ||| fp16Ovfl else c.arithmeticFlags
  let wm ← liftRd (vgprWriteMaskP c)
  runCall c (ra ++ rb ++ rc)
    { entry := e, flags, mods,
      inputs := [("a", w1 va), ("b", w1 vb)] ++ (if ternary then [("c", w1 vc)] else []),
      dst := .w32 dst true 0xF false, mask := exec &&& wm }

/-- `execute_float_unary16` with `HalfUnaryWriter{low_zeroes_high}` (cdna5 instructions have no
SDWA selector): FP16 guest controls (rounding only with `guest_rounding`); the source's selected
half read on EXEC; a staged result with the high half (HIGH_D), the whole word
(`zero_extend_low`, or a low half when the writer zeroes the high half) or the low half; TRAPSTS
gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1015-1093 @ e74d2436 -/
def floatUnary16 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (src : Src)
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
    { entry := e, flags, mods, inputs := [("a", w1 a)],
      dst := .w32 dst false bm false, mask := exec &&& wm }

/-- `execute_float_binary16`: FP16 guest controls; both sources' selected halves read on EXEC; a
staged result with the selected byte mask; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1168-1199 @ e74d2436 -/
def floatBinary16 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (a b : Src)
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
    { entry := e, flags, mods, inputs := [("a", w1 va), ("b", w1 vb)],
      dst := .w32 dst false bm false, mask := exec &&& wm }

/-- `execute_float_ternary64`: FP16/FP64 guest controls; three pairs read on EXEC; a pair
result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1203-1232 @ e74d2436 -/
def floatTernary64 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd)
    (a b cc : Src) (rdna3 : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float16F64Flags mode flags rdna3
  let (va, ra) ← liftRd (vin64 c a exec)
  let (vb, rb) ← liftRd (vin64 c b exec)
  let (vc, rc) ← liftRd (vin64 c cc exec)
  Diag.addEvents (Cdna5.vin64Ub c [a, b, cc] exec) <| runCall c (ra ++ rb ++ rc)
    { entry := e, flags, mods,
      inputs := [("a", pairOf32 va), ("b", pairOf32 vb), ("c", pairOf32 vc)],
      dst := .w64 dst true, mask := exec &&& wm }

/-- `execute_float_ternary32`: FP32 guest controls; three words read on EXEC; a whole-word
result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1234-1264 @ e74d2436 -/
def floatTernary32 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd)
    (a b cc : Src) (rdna3 : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := Glue.float32Flags mode flags rdna3
  let (va, ra) ← liftRd (vin32 c a exec)
  let (vb, rb) ← liftRd (vin32 c b exec)
  let (vc, rc) ← liftRd (vin32 c cc exec)
  runCall c (ra ++ rb ++ rc)
    { entry := e, flags, mods,
      inputs := [("a", w1 va), ("b", w1 vb), ("c", w1 vc)],
      dst := .w32 dst true 0xF false, mask := exec &&& wm }

/-- `execute_float_ternary16`: FP16 guest controls; the three sources' selected halves read on
EXEC; a staged result with the selected byte mask; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1266-1300 @ e74d2436 -/
def floatTernary16 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd)
    (a b cc : Src) (rdna3 : Bool) (zeroExtendLow : Bool := false) : Body := do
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
      inputs := [("a", w1 va), ("b", w1 vb), ("c", w1 vc)],
      dst := .w32 dst false bm false, mask := exec &&& wm }

/-- `execute_packed_binary16`: FP16 guest controls; both sources as packed float inputs (inline
FP32 constants narrowed); a whole-word result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1302-1330 @ e74d2436 -/
def packedBinary16 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (a b : Src)
    (rdna3 : Bool) (narrow : Nat) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float16Flags mode flags rdna3
  let (va, ra) ← liftRd (packedFloatInput c a exec (narrow &&& 1 != 0) false)
  let (vb, rb) ← liftRd (packedFloatInput c b exec (narrow &&& 2 != 0) false)
  runCall c (ra ++ rb)
    { entry := e, flags, mods, inputs := [("a", w1 va), ("b", w1 vb)],
      dst := .w32 dst true 0xF false, mask := exec &&& wm }

/-- `execute_packed_fma16<Accumulate>`: FP16 guest controls; three packed float inputs; an
accumulating entry takes C as its initial `d` (the direct store's storage is already C) and no
C operand; a whole-word result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1332-1378 @ e74d2436 -/
def packedFma16 (c : WaveConfig) (e : Entry) (accumulate : Bool) (flags mods : BitVec 64)
    (dst : Opnd) (a b cc : Src) (rdna3 : Bool) (narrow replicate : Nat) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float16Flags mode flags rdna3
  let (va, ra) ← liftRd (packedFloatInput c a exec (narrow &&& 1 != 0) (replicate &&& 1 != 0))
  let (vb, rb) ← liftRd (packedFloatInput c b exec (narrow &&& 2 != 0) (replicate &&& 2 != 0))
  let (vc, rc) ← liftRd (packedFloatInput c cc exec (narrow &&& 4 != 0) (replicate &&& 4 != 0))
  let k : Call := if accumulate then
      { entry := e, flags, mods, inputs := [("a", w1 va), ("b", w1 vb)],
        dst := .w32 dst true 0xF false, mask := exec &&& wm, dInit := some fun _ l => vc l }
    else
      { entry := e, flags, mods, inputs := [("a", w1 va), ("b", w1 vb), ("c", w1 vc)],
        dst := .w32 dst true 0xF false, mask := exec &&& wm }
  runCall c (ra ++ rb ++ rc) k

/-- `execute_packed_fma32`: FP32 guest controls; three packed word pairs (`read_lane_pair32`,
`Preserve` on old CDNA, else `Replicate32`); a pair result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_packed_f32_exec.h:15-42 @ e74d2436 -/
def packedFma32 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (a b cc : Src)
    (oldCdna : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := Glue.float32Flags mode flags oldCdna
  let (va, ra) ← liftRd (vinPair32 c a exec oldCdna)
  let (vb, rb) ← liftRd (vinPair32 c b exec oldCdna)
  let (vc, rc) ← liftRd (vinPair32 c cc exec oldCdna)
  let wm ← liftRd (vgprWriteMaskP c)
  runCall c (ra ++ rb ++ rc)
    { entry := e, flags, mods,
      inputs := [("a", pairOf32 va), ("b", pairOf32 vb), ("c", pairOf32 vc)],
      dst := .w64 dst true, mask := exec &&& wm }

/-- `execute_packed_binary32`: as `execute_packed_fma32` with two sources.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_packed_f32_exec.h:45-70 @ e74d2436 -/
def packedBinary32 (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (a b : Src)
    (oldCdna : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := Glue.float32Flags mode flags oldCdna
  let (va, ra) ← liftRd (vinPair32 c a exec oldCdna)
  let (vb, rb) ← liftRd (vinPair32 c b exec oldCdna)
  let wm ← liftRd (vgprWriteMaskP c)
  runCall c (ra ++ rb)
    { entry := e, flags, mods, inputs := [("a", pairOf32 va), ("b", pairOf32 vb)],
      dst := .w64 dst true, mask := exec &&& wm }

/-- `execute_fmac64<false>` on gfx1250: FP16/FP64 guest controls on the CU flags; A, B and the
destination pair read on EXEC; `rj_arith_v_fmac_f64_w32_gfx1250` with the destination as its
initial `d` on the written lanes; a pair result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_fma64_variants_exec.h:13-58 @ e74d2436 -/
def fmac64 (c : WaveConfig) (mods : BitVec 64) (dst : Opnd) (a b : Src) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let mode ← liftRd (getCell .mode)
  let flags := float16F64Flags mode c.arithmeticFlags false
  let (va, ra) ← liftRd (vin64 c a exec)
  let (vb, rb) ← liftRd (vin64 c b exec)
  let (vc, rc) ← liftRd (vin64 c { o := dst } exec)
  Diag.addEvents (Cdna5.vin64Ub c [a, b, { o := dst }] exec) <| runCall c (ra ++ rb ++ rc)
    { entry := ⟨"rj_arith_v_fmac_f64_w32_gfx1250", RjArith.Api.rj_arith_v_fmac_f64_w32_gfx1250⟩,
      flags, mods, inputs := [("a", pairOf32 va), ("b", pairOf32 vb)],
      dst := .w64 dst true, mask := exec &&& wm,
      dInit := some fun r l => if r == 0 then (vc l).setWidth 32 else (vc l).extractLsb' 32 32 }

/-- `execute_literal_fma64<Multiply>` on gfx1250: an empty EXEC does nothing; FP16/FP64 guest
controls on the CU flags; A and B pairs read on EXEC and the 64-bit literal once
(`read_lane64(literal, 0)`); `rj_arith_v_fmamk_f64_w32_gfx1250` (`A * K + B`) or
`rj_arith_v_fmaak_f64_w32_gfx1250` (`A * B + K`) with no modifiers; a pair result; TRAPSTS gains
the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_fma64_variants_exec.h:61-90 @ e74d2436 -/
def literalFma64 (c : WaveConfig) (multiply : Bool) (dst : Opnd) (a b literal : Src) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let mode ← liftRd (getCell .mode)
  let flags := float16F64Flags mode c.arithmeticFlags false
  let (va, ra) ← liftRd (vin64 c a exec)
  let (vb, rb) ← liftRd (vin64 c b exec)
  let (k, rk) ← liftRd (srcLane64P c literal 0)
  let e : Entry := if multiply
    then ⟨"rj_arith_v_fmamk_f64_w32_gfx1250", RjArith.Api.rj_arith_v_fmamk_f64_w32_gfx1250⟩
    else ⟨"rj_arith_v_fmaak_f64_w32_gfx1250", RjArith.Api.rj_arith_v_fmaak_f64_w32_gfx1250⟩
  Diag.addEvents (Cdna5.vin64Ub c [a, b] exec) <| runCall c (ra ++ rb ++ rk)
    { entry := e, flags, mods := 0,
      inputs := [("a", pairOf32 va), ("b", pairOf32 vb), ("literal", .ofWord k)],
      dst := .w64 dst true, mask := exec &&& wm }

/-- `execute_widen32_to_pair`: an empty EXEC does nothing; the source's selected bytes read on
EXEC; a pair result. No FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1158-1174 @ e74d2436 -/
def widen32ToPair (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (src : Src)
    (srcBytes : BitVec 4) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (a, ra) ← liftRd (vin32 c src exec srcBytes)
  runCall c ra
    { entry := e, flags, mods, inputs := [("a", w1 a)], dst := .w64 dst true,
      mask := exec, causes := false }

/-- `execute_byte_pack`: no guest controls; the value, selector and preserved word read on EXEC;
a whole-word result; TRAPSTS gains the causes on success.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:823-854 @ e74d2436 -/
def bytePack (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (a b cc : Src) :
    Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let (va, ra) ← liftRd (vin32 c a exec)
  let (vb, rb) ← liftRd (vin32 c b exec)
  let (vc, rc) ← liftRd (vin32 c cc exec)
  runCall c (ra ++ rb ++ rc)
    { entry := e, flags, mods,
      inputs := [("a", w1 va), ("b", w1 vb), ("c", w1 vc)],
      dst := .w32 dst true 0xF false, mask := exec &&& wm }

/-- `execute_pseudo_scalar`: the FP16 denormal controls and FP16_OVFL join the flags of a half
entry; the source's scalar value is read once (`read_scalar`, whatever EXEC); after a failed read
nothing more; the entry runs once; an error code reports `UnsupportedOperandValue`; otherwise the
scalar destination takes the result (`write_scalar`) and TRAPSTS gains the causes, which are also
raised as pending ALU causes.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:31-59 @ e74d2436 -/
def pseudoScalar (c : WaveConfig) (e : Entry) (flags mods : BitVec 64) (dst : Opnd) (src : Src)
    (half : Bool) : Body := do
  let mode ← liftRd (getCell .mode)
  let denorm := modeDenormF16F64 mode
  let flags := if half && !denorm.getLsbD 0 then flags ||| fpFlushInputDenormals else flags
  let flags := if half && !denorm.getLsbD 1 then flags ||| fpFlushOutputDenormals else flags
  let flags := if half && modeFp16Ovfl mode then flags ||| fp16Ovfl else flags
  let (a, ra) ← liftRd (srcScalar32P c src)
  if failed ra then return { writes := ra }
  let out? ← callMirror e.name e.mirror
    (.complete flags (some mods) none
      [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord a), ("excp_flag_user", .ofWord (0 : BitVec 32))])
  match out? with
  | none => return { writes := ra ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeScalar32P c dst (outWord out "d"))
    let causes := outStatus out "excp_flag_user"
    return { writes := ra ++ ws ++ (if causes == 0 then [] else [.bits .trapsts causes causes]),
             causes }

end RjIsa.Glue.Cdna5.Vfp
