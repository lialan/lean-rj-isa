-- SPDX-License-Identifier: MIT
import RjIsa.Glue.DppSdwa
import RjIsa.Glue.VfpFloat

/-!
# SDWA floating-point helpers (U-DPPSDWA)

The SDWA branches of the floating-point helpers the VFP classes' `execute_impl` reach on an SDWA
encoding (`RjIsa.Exec.Gen.Cdna4.DppSdwa`, generated): each reads its staged sources, calls the
rj-arith entry with a zero destination, and places every result lane with `sdwa::write_lane`
(`sdwaWriteLanesP`). Which helpers commit the reported FP status, and when, follows each one.
-/

namespace RjIsa.Exec.DppSdwa

/-- When an SDWA helper commits the reported FP status: never, always, or unless a lane write
failed. -/
inductive Commit where
  | never
  | always
  | unlessFailed
  deriving DecidableEq, Repr

end RjIsa.Exec.DppSdwa

namespace RjIsa.Glue.DppSdwa

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Vfp RjIsa.Glue.Vfp RjArith

/-- The staged SDWA publication after the source reads `reads` (nothing more after a failed
read): the entry `k` on `k.mask` with destination words `d` (zero unless given); an error code
reports `UnsupportedOperandValue`; otherwise `sdwa::write_lane` on the mask, then the FP status
per `cm` (TRAPSTS and the pending ALU causes); the NaN allowances of the placed results
(`sdwaAllowP`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:223-260 @ e74d2436 -/
def sdwaRun (c : WaveConfig) (w : Decode.Sdwa) (dst : Opnd) (reads : List Write) (k : Call)
    (cm : Exec.DppSdwa.Commit) (d : Nat → BitVec 32 := fun _ => 0) : Body := do
  if failed reads then return { writes := reads }
  let out? ← invoke k [d] k.mask
  match out? with
  | none => return { writes := reads ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ww ← liftRd (sdwaWriteLanesP c w dst k.mask (outLaneReg out "d" 0))
    let cz : BitVec 32 := match cm with
      | .never => 0
      | .always => outCauses out
      | .unlessFailed => if failed ww then 0 else outCauses out
    let allow ← liftRd (Exec.DppSdwa.sdwaAllowP out w (outLaneReg out "d" 0) ww)
    return { writes := reads ++ ww ++ (if cz == 0 then [] else [.bits .trapsts cz cz]),
             causes := cz, allow }

/-- A one-input entry call: `wave64(flags, exec_mask, mode, &d, &a.data, &causes)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:241-245 @ e74d2436 -/
def call1 (e : Entry) (flags mods : BitVec 64) (a : Nat → BitVec 32) (mask : BitVec 64) : Call :=
  { entry := e, flags, mods, inputs := [("a", v1 a)], dst := .none, mask }

/-- A two-input entry call (`&a.data, &b.data`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:241-245 @ e74d2436 -/
def call2 (e : Entry) (flags mods : BitVec 64) (a b : Nat → BitVec 32) (mask : BitVec 64) :
    Call :=
  { entry := e, flags, mods, inputs := [("a", v1 a), ("b", v1 b)], dst := .none, mask }

/-- `execute_conversion32_sdwa<Format>`: nothing for an empty EXEC; the source on EXEC; the entry
on `EXEC & vgpr_write_mask` with the SDWA OMOD/CLAMP (none for an integer result format `NONE`);
the FP status always.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:258-300 @ e74d2436 -/
def sdwaConversion32 (w : Decode.Sdwa) (c : WaveConfig) (e : Entry) (flags : BitVec 64)
    (dst src : Opnd) (fmtNone : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (a, ra) ← liftRd (vin32 c src exec)
  let wm ← liftRd (vgprWriteMaskP c)
  let mods := if fmtNone then 0 else sdwaFloatMods w
  sdwaRun c w dst ra (call1 e flags mods a (exec &&& wm)) .always

/-- `execute_conversion16_sdwa<Format>`: as `sdwaConversion32`, the mode `CVT_SDWA` with the
SDWA OMOD/CLAMP (none for `NONE`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:220-256 @ e74d2436 -/
def sdwaConversion16 (w : Decode.Sdwa) (c : WaveConfig) (e : Entry) (flags : BitVec 64)
    (dst src : Opnd) (fmtNone : Bool) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (a, ra) ← liftRd (vin32 c src exec)
  let wm ← liftRd (vgprWriteMaskP c)
  let mods := if fmtNone then 0 else cvtSdwa ||| sdwaFloatMods w
  sdwaRun c w dst ra (call1 e flags mods a (exec &&& wm)) .always

/-- `execute_byte_conversion_sdwa`: nothing for an empty EXEC; the source on EXEC; the entry on
`EXEC & vgpr_write_mask` with the SDWA OMOD/CLAMP; no FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:107-137 @ e74d2436 -/
def sdwaByteConversion (w : Decode.Sdwa) (c : WaveConfig) (e : Entry) (flags : BitVec 64)
    (dst src : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let (a, ra) ← liftRd (vin32 c src exec)
  sdwaRun c w dst ra (call1 e flags (sdwaFloatMods w) a (exec &&& wm)) .never

/-- The SDWA branch of `execute_cdna_integral_unary<Half, true>`: nothing for an empty EXEC; the
FP16 or FP32 guest controls; the source (its selected half for `Half`) on EXEC; the entry on
`EXEC & vgpr_write_mask` with `SDWA` and the SDWA OMOD/CLAMP added; no FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_cdna_unary_exec.h:18-61 @ e74d2436 -/
def sdwaCdnaIntegralUnary (w : Decode.Sdwa) (c : WaveConfig) (e : Entry) (flags mods : BitVec 64)
    (dst src : Opnd) (half oldCdna : Bool) : Body := do
  if !oldCdna then gap "execute_cdna_integral_unary<_, false> on SDWA is not modeled"
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := if half then float16Flags mode flags oldCdna else float32Flags mode flags oldCdna
  let (a, ra) ← liftRd (vin32 c src exec
    (if half then (if mods &&& aluHighA != 0 then 0xC else 0x3) else 0xF))
  let mods := mods ||| aluSdwa ||| sdwaFloatMods w
  sdwaRun c w dst ra (call1 e flags mods a (exec &&& wm)) .never

/-- The SDWA branch of `execute_cdna_float_unary` (`Floating`, through
`execute_float_unary32_with_writer`): `SDWA` and the SDWA OMOD/CLAMP added; the call's mask is
`EXEC & vgpr_write_mask` (all of EXEC for the Compatibility all-EXEC forms); nothing for an empty
EXEC; the FP32 guest controls with guest rounding; the source on EXEC; nothing more after a failed
read; the lanes of the mask and the write mask placed; the FP status unless a write failed.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_cdna_unary_exec.h:71-104 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:370-403 @ e74d2436 -/
def sdwaCdnaFloatUnary (w : Decode.Sdwa) (c : WaveConfig) (e : Entry) (flags mods : BitVec 64)
    (dst src : Opnd) (rdna3 : Bool) (guestRounding : Bool := false)
    (compatAllExec : Bool := false) : Body := do
  let _ := guestRounding
  let mods := mods ||| aluSdwa ||| sdwaFloatMods w
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let allExec := compatAllExec && (flags &&& semanticsMask) == semCompatibility
  let mask := if allExec then exec else exec &&& wm
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float32Flags mode flags rdna3
  let (a, ra) ← liftRd (vin32 c src exec)
  if failed ra then return { writes := ra }
  let out? ← invoke (call1 e flags mods a mask) [fun _ => 0] mask
  match out? with
  | none => return { writes := ra ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ww ← liftRd (sdwaWriteLanesP c w dst (mask &&& wm) (outLaneReg out "d" 0))
    let cz := if failed ww then 0 else outCauses out
    let allow ← liftRd (Exec.DppSdwa.sdwaAllowP out w (outLaneReg out "d" 0) ww)
    return { writes := ra ++ ww ++ (if cz == 0 then [] else [.bits .trapsts cz cz]),
             causes := cz, allow }

/-- `execute_exponent_sdwa`: nothing for an empty EXEC; the source on EXEC; the FP32 guest
controls without rounding; the entry on `EXEC & vgpr_write_mask` without modifiers; no FP
status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1421-1451 @ e74d2436 -/
def sdwaExponent (w : Decode.Sdwa) (c : WaveConfig) (e : Entry) (flags : BitVec 64)
    (dst src : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let (a, ra) ← liftRd (vin32 c src exec)
  let mode ← liftRd (getCell .mode)
  let flags := float32Flags mode flags true &&& ~~~fpRoundMask
  sdwaRun c w dst ra (call1 e flags 0 a (exec &&& wm)) .never

/-- `execute_half_exponent_sdwa`: nothing for an empty EXEC; the FP16/FP64 guest controls
without rounding; the source's low half on EXEC; the entry on `EXEC & vgpr_write_mask` without
modifiers; no FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1093-1124 @ e74d2436 -/
def sdwaHalfExponent (w : Decode.Sdwa) (c : WaveConfig) (e : Entry) (flags : BitVec 64)
    (dst src : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float16F64Flags mode flags true &&& ~~~fpRoundMask
  let (a, ra) ← liftRd (vin32 c src exec 0x3)
  sdwaRun c w dst ra (call1 e flags 0 a (exec &&& wm)) .never

/-- `execute_normalized_sdwa`: nothing for an empty EXEC; the source on EXEC; the entry on
`EXEC & vgpr_write_mask` without modifiers; no FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:300-330 @ e74d2436 -/
def sdwaNormalized (w : Decode.Sdwa) (c : WaveConfig) (e : Entry) (flags : BitVec 64)
    (dst src : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let (a, ra) ← liftRd (vin32 c src exec)
  let wm ← liftRd (vgprWriteMaskP c)
  sdwaRun c w dst ra (call1 e flags 0 a (exec &&& wm)) .never

/-- `execute_fp8_widen_sdwa`: nothing for an empty `EXEC & vgpr_write_mask`; the source's low
byte on EXEC; the entry on that mask with the CU flags and no modifiers; no FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:76-105 @ e74d2436 -/
def sdwaFp8Widen (w : Decode.Sdwa) (c : WaveConfig) (e : Entry) (dst src : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  if mask == 0 then return { writes := [] }
  let (a, ra) ← liftRd (vin32 c src exec 0x1)
  sdwaRun c w dst ra (call1 e c.arithmeticFlags 0 a mask) .never

/-- `execute_bf16_widen_sdwa`: nothing for an empty `EXEC & vgpr_write_mask`; the source's low
half on EXEC; the entry on that mask with `CVT_SDWA` and the SDWA OMOD/CLAMP when either is set;
no FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:158-188 @ e74d2436 -/
def sdwaBf16Widen (w : Decode.Sdwa) (c : WaveConfig) (e : Entry) (flags : BitVec 64)
    (dst src : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  if mask == 0 then return { writes := [] }
  let (a, ra) ← liftRd (vin32 c src exec 0x3)
  let m := sdwaFloatMods w
  sdwaRun c w dst ra (call1 e flags (if m != 0 then cvtSdwa ||| m else 0) a mask) .never

/-- The SDWA branch of `execute_sdwa_binary32` (`execute_float_binary32_with_writer`): nothing for
an empty EXEC; the FP32 guest controls; both sources on EXEC; nothing more after a failed read;
the Compatibility MUL status staging (a write mask other than EXEC) is a model gap, as in
`RjIsa.Glue.Vfp.floatBinary32`; an empty `EXEC & vgpr_write_mask` only validates; otherwise the
entry with `SDWA` and the SDWA OMOD/CLAMP on that mask, placed lane by lane; the FP status unless
a write failed.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_sdwa_binary_exec.h:14-41 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:630-690 @ e74d2436 -/
def sdwaBinary32 (w : Decode.Sdwa) (c : WaveConfig) (e : Entry) (flags mods : BitVec 64)
    (dst a b : Opnd) (rdna3 : Bool) (compatMul : Bool := false) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let statusUsesExec := compatMul && (flags &&& semanticsMask) == semCompatibility
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  let mode ← liftRd (getCell .mode)
  let flags := float32Flags mode flags rdna3
  let (va, ra) ← liftRd (vin32 c a exec)
  let (vb, rb) ← liftRd (vin32 c b exec)
  let rs := ra ++ rb
  if failed rs then return { writes := rs }
  if statusUsesExec && mask != exec then
    gap "mul_f32_compatibility_staged (P7) is not modeled"
  let mods := mods ||| aluSdwa ||| sdwaFloatMods w
  let k := call2 e flags mods va vb mask
  if mask == 0 then
    let out? ← invoke k [fun _ => 0] 0
    match out? with
    | none => return { writes := rs ++ [.error .unsupportedOperandValue] }
    | some out =>
      let cz := outCauses out
      return { writes := rs ++ (if cz == 0 then [] else [.bits .trapsts cz cz]), causes := cz }
  sdwaRun c w dst rs k .unlessFailed

/-- The SDWA branch of `execute_sdwa_selection<Bits>`: nothing for an empty EXEC; both sources
(their low halves for 16 bits) on EXEC; nothing more after a failed read; the FP16 or FP32 guest
controls; the entry with `SDWA` and the SDWA OMOD/CLAMP on `EXEC & vgpr_write_mask`; the FP
status always.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_sdwa_selection_exec.h:14-57 @ e74d2436 -/
def sdwaSelection (w : Decode.Sdwa) (c : WaveConfig) (e : Entry) (flags mods : BitVec 64)
    (dst a b : Opnd) (rdna3 : Bool) (zeroExtendLow : Bool := false) (bits : Nat) : Body := do
  let _ := zeroExtendLow
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let bm : BitVec 4 := if bits == 16 then 0x3 else 0xF
  let (va, ra) ← liftRd (vin32 c a exec bm)
  let (vb, rb) ← liftRd (vin32 c b exec bm)
  let wm ← liftRd (vgprWriteMaskP c)
  let mode ← liftRd (getCell .mode)
  let flags := if bits == 16 then float16Flags mode flags rdna3 else float32Flags mode flags rdna3
  let mods := mods ||| aluSdwa ||| sdwaFloatMods w
  sdwaRun c w dst (ra ++ rb) (call2 e flags mods va vb (exec &&& wm)) .always

/-- `execute_float_binary16_sdwa`: nothing for an empty EXEC; the FP16 guest controls; the SDWA
OMOD/CLAMP (and `SDWA` for the CDNA binaries); both sources on EXEC; the entry on
`EXEC & vgpr_write_mask`; the FP status always.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1126-1162 @ e74d2436 -/
def sdwaFloatBinary16 (w : Decode.Sdwa) (c : WaveConfig) (e : Entry) (flags : BitVec 64)
    (dst a b : Opnd) (cdnaBinary : Bool := false) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  let wm ← liftRd (vgprWriteMaskP c)
  let mode ← liftRd (getCell .mode)
  let flags := float16Flags mode flags true
  let mods := sdwaFloatMods w ||| (if cdnaBinary then aluSdwa else 0)
  let (va, ra) ← liftRd (vin32 c a exec)
  let (vb, rb) ← liftRd (vin32 c b exec)
  sdwaRun c w dst (ra ++ rb) (call2 e flags mods va vb (exec &&& wm)) .always

/-- `execute_packed_fmac_sdwa`: nothing for an empty EXEC; the FP16 guest controls; `SDWA` and
the SDWA CLAMP; both sources and the destination (the accumulator) on EXEC; the entry on
`EXEC & vgpr_write_mask` with the destination words as `d`; the FP status unless a write failed.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1379-1418 @ e74d2436 -/
def sdwaPackedFmac (w : Decode.Sdwa) (c : WaveConfig) (e : Entry) (flags mods : BitVec 64)
    (dst a b : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float16Flags mode flags true
  let mods := mods ||| aluSdwa ||| (sdwaFloatMods w &&& aluClamp)
  let (va, ra) ← liftRd (vin32 c a exec)
  let (vb, rb) ← liftRd (vin32 c b exec)
  let (vc, rc) ← liftRd (vin32 c dst exec)
  sdwaRun c w dst (ra ++ rb ++ rc) (call2 e flags mods va vb (exec &&& wm)) .unlessFailed vc

/-- `execute_float_unary16` with `sdwa_half_math_writer` on SDWA: nothing for an empty EXEC; the
FP16 guest controls (rounding only with `guest_rounding`); the source's selected half on EXEC;
nothing more after a failed read; the entry on `EXEC & vgpr_write_mask`, placed lane by lane; the
FP status unless a write failed.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_float_exec.h:1029-1090 @ e74d2436 -/
def sdwaFloatUnary16 (w : Decode.Sdwa) (c : WaveConfig) (e : Entry) (flags mods : BitVec 64)
    (dst src : Opnd) (rdna3 : Bool) (guestRounding : Bool := false)
    (zeroExtendLow : Bool := false) : Body := do
  let _ := zeroExtendLow
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  if exec == 0 then return { writes := [] }
  let mode ← liftRd (getCell .mode)
  let flags := float16Flags mode flags rdna3
  let flags := if !guestRounding then flags &&& ~~~fpRoundMask else flags
  let (a, ra) ← liftRd (vin32 c src exec (if mods &&& aluHighA != 0 then 0xC else 0x3))
  sdwaRun c w dst ra (call1 e flags mods a (exec &&& wm)) .unlessFailed

end RjIsa.Glue.DppSdwa
