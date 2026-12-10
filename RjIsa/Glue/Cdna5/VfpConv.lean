-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Cdna5.VfpFloat

/-!
# VALU floating-point glue on cdna5: wide scaled conversions, division, static diagnostics

Ports of `rj_arith_wide_conversion_exec.h` (`execute_wide_scaled_widen<true>` with its E8M0 byte
scale selection, `execute_wide_scaled_narrow<Ternary, true, OutputWords>`) and
`rj_arith_division_exec.h` (`execute_division` with the Wave32 condition) on a Wave32 gfx1250
wave, the static ISA diagnostics the cdna5 VFP constructors arm
(`report_static_isa_diagnostics`), and the gfx1251 packed FP64/U64 helpers (model gaps).

The data types (`ScaleSel`, `Disp`) live in `RjIsa.Exec.Cdna5.Vfp`: the declarations Lean
generates for a structure or inductive under `RjIsa.Glue` carry no provenance (issue P66).
-/

namespace RjIsa.Exec.Cdna5.Vfp

/-- `amdgpu::CvtScaleSelection`: the E8M0 scale lane base and the bytes of the two data
half-waves.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:290-294 @ e74d2436 -/
structure ScaleSel where
  laneBase : Nat
  firstByte : Nat
  byteStep : Nat
  deriving DecidableEq, Repr

/-- How `execute_impl` reaches `execute_modifier_impl`: never, on `src0 = SRC_DPP`
(`modifier_dispatch_dpp`), or on `SRC_DPP` and the DPP8 selectors
(`modifier_dispatch_dpp_dpp8`). -/
inductive Disp where
  | none
  | dpp16
  | dual
  deriving DecidableEq, Repr

/-- `CvtScaleSelection::f4_f6`: bit 0 selects the scale half-wave; bit 2 selects Block16, where
bit 1 chooses bytes 0/2 or 1/3; in Block32 bit 1 chooses bytes 0/1 or 2/3.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:296-305 @ e74d2436 -/
def ScaleSel.f4f6 (opsel : Nat) : ScaleSel :=
  let base := (opsel % 2) * 16
  let pair := opsel &&& 2
  if opsel &&& 4 != 0 then ⟨base, pair / 2, 2⟩ else ⟨base, pair, 1⟩

/-- `CvtScaleSelection::f8`: bit 3 selects Block16 (bit 1 chooses byte pair 0/1 or 2/3); in
Block32 bits 1 and 2 give the byte shared by both data halves; bit 0 selects the scale half-wave.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:307-318 @ e74d2436 -/
def ScaleSel.f8 (opsel : Nat) : ScaleSel :=
  let base := (opsel % 2) * 16
  let pair := opsel &&& 2
  if opsel &&& 8 != 0 then ⟨base, pair, 1⟩ else ⟨base, pair ||| ((opsel >>> 2) &&& 1), 0⟩

/-- `CvtScaleSelection::lane`: the scale lane of a data lane.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:320 @ e74d2436 -/
def ScaleSel.lane (s : ScaleSel) (l : Nat) : Nat := (l - (l &&& 16)) ||| s.laneBase

/-- `CvtScaleSelection::byte`: the scale byte of a data lane.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:321-323 @ e74d2436 -/
def ScaleSel.byte (s : ScaleSel) (l : Nat) : Nat :=
  s.firstByte + (if l &&& 16 != 0 then s.byteStep else 0)

end RjIsa.Exec.Cdna5.Vfp

namespace RjIsa.Glue.Cdna5.Vfp

open RjIsa.Operand (Rd Write failed execMaskP vgprWriteMaskP getCell ownsVgpr
  validOperandVgprRange vccRawP)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Cdna5.Vfp RjArith
open RjIsa.Exec.Vfp (Entry DivOp outLaneReg outWordN)
open RjIsa.Glue.Vfp (float16F64Flags)

/-! ## Wide scaled conversions -/

/-- The scales one data half-wave of `execute_wide_scaled_widen<true>` reads: the half's lanes of
`mask`, moved to the selected scale half-wave, read through the one-byte view of the scale
operand; each data lane of the half takes the selected byte of its scale lane (0 elsewhere).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_wide_conversion_exec.h:103-118 @ e74d2436 -/
def halfScalesP (c : WaveConfig) (scale : Src) (sel : ScaleSel) (mask : BitVec 64) (half : Nat) :
    Rd ((Nat → BitVec 32) × List Write) := do
  let hm := mask &&& (0xFFFF#64 <<< (16 * half))
  if hm == 0 then return (fun _ => 0, [])
  let byte := sel.byte (16 * half)
  let readMask := (hm >>> (16 * half)) <<< sel.laneBase
  let (v, ws) ← vin32 c scale readMask (BitVec.ofNat 4 (1 <<< byte))
  return (fun l => if hm.getLsbD l then (v (sel.lane l) >>> (8 * byte)) &&& 0xFF else 0, ws)

/-- `execute_wide_scaled_widen<true>` (gfx1250 PK8/PK16 with E8M0 byte scales): nothing on an
empty `EXEC & vgpr_write_mask` or an unowned source or destination range; each data half-wave
reads its scale bytes (`halfScalesP`); after a failed read nothing more; the `input_words`
source registers are read as stored on every lane (no special-scale exclusion); the entry gets
`mode` as its instruction flags; the `output_words` destination registers are written on the
mask. No FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_wide_conversion_exec.h:84-180 @ e74d2436 -/
def wideScaledWidenByte (c : WaveConfig) (e : Entry) (flags : BitVec 64) (dst src : Nat)
    (scale : Src) (outputWords : Nat) (mode : BitVec 64 := 0) (inputWords : Nat := 3)
    (sel : ScaleSel) : Body := do
  if c.waveSize != .w32 then gap s!"{e.name}: Wave64 on cdna5 is not modeled"
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm &&& 0xFFFFFFFF
  if mask == 0 || !ownsVgpr c src inputWords || !ownsVgpr c dst outputWords then
    return { writes := [] }
  let (s0, r0) ← liftRd (halfScalesP c scale sel mask 0)
  let (s1, r1) ← liftRd (halfScalesP c scale sel mask 1)
  let rs := r0 ++ r1
  if failed rs then return { writes := rs }
  let a ← liftRd (regs32 c src inputWords)
  runCall c rs
    { entry := e, flags, mods := mode,
      inputs := [("a", vgprs32 a), ("b", w1 fun l => if l < 16 then s0 l else s1 l)],
      dst := .wide dst outputWords, mask, causes := false }

/-- `execute_wide_scaled_narrow<Ternary, true, OutputWords>` (gfx1250): nothing on an empty
`EXEC & vgpr_write_mask` or an unowned range; the scale is read on that mask; after a failed read
nothing more; A (`input_words` registers) and, interleaved, B (16 registers) are read as stored;
otherwise a seed operand is read on every lane of the mask (gfx1250 does not exclude
special-scale lanes); the `OutputWords` destination registers are written on the mask. No FP
status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_wide_conversion_exec.h:181-276 @ e74d2436 -/
def wideScaledNarrow (c : WaveConfig) (e : Entry) (ternary : Bool) (flags : BitVec 64)
    (dst srcA srcB : Nat) (inputWords : Nat) (interleaved : Bool) (seed : Option Src)
    (scale : Src) (outputWords : Nat := 3) : Body := do
  if c.waveSize != .w32 then gap s!"{e.name}: Wave64 on cdna5 is not modeled"
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm &&& 0xFFFFFFFF
  if mask == 0 || !ownsVgpr c srcA inputWords || (interleaved && !ownsVgpr c srcB 16) ||
      !ownsVgpr c dst outputWords then
    return { writes := [] }
  let (vs, rs) ← liftRd (vin32 c scale mask)
  if failed rs then return { writes := rs }
  let a ← liftRd (regs32 c srcA inputWords)
  let (b, rb) ← if interleaved then do
      let r ← liftRd (regs32 c srcB 16)
      pure (r, [])
    else match seed with
      | some s => do
        let r ← liftRd (vin32 c s mask)
        pure ([r.1], r.2)
      | none => pure ([], [])
  if failed rb then return { writes := rs ++ rb }
  runCall c (rs ++ rb)
    { entry := e, flags, mods := 0,
      inputs := if ternary then [("a", vgprs32 a), ("b", vgprs32 b), ("c", w1 vs)]
        else [("a", vgprs32 a), ("b", w1 vs)],
      dst := .wide dst outputWords, mask, causes := false }

/-! ## Division -/

/-- The publication of already-computed division results on `lanes` (`write_vector32_result` /
`write_vector64_result` with the copying callback): the destination storage (direct) or the write
view (staged).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_division_exec.h:96-115 @ e74d2436 -/
def publishWords (c : WaveConfig) (dst : Opnd) (regs : Nat) (lanes : BitVec 64)
    (val : Nat → Nat → BitVec 32) : Rd (List Write) := do
  let direct ← bulkWritableP c dst regs
  let base ← simdVgprBaseP c dst true
  if direct then
    let wm ← vgprWriteMaskP c
    pure (regWords32 c (base.getD 0) (lanes &&& wm) val regs)
  else if regs == 2 then writeLanes64P c dst lanes (fun l => val 1 l ++ val 0 l)
  else writeLanesBytesP c dst lanes (val 0) 0xF

/-- `dpp_source_suppressed_result`: the scalar side result keeps its old bits on the active lanes
whose DPP16 source write BOUND_CTRL suppressed (`old_exec & ~source_write_mask`); outside a
DPP16 body nothing is preserved.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:525-532 @ e74d2436 -/
def suppressedMask (x : Dpp.Ctx) : BitVec 64 :=
  if x.dpp16 then x.oldExec &&& ~~~x.sw else 0

/-- `execute_division<Width, Op>` on a Wave32 gfx1250 wave:

* an empty EXEC: DIV_SCALE validates the semantics (a call with no lanes) and commits the
  condition (the old VCC when inactive lanes are preserved); the others do nothing;
* the sources are read on EXEC (pairs for FP64, each reporting a crossing 64-bit scalar
  selector, `Glue.Cdna5.vin64Ub`);
* a write mask narrower than EXEC stages the call on all of EXEC (a failed read also reports
  `UnsupportedOperandValue`) and publishes the result on the write mask; otherwise the call
  publishes directly;
* on success DIV_SCALE commits its 32-bit condition (with the old VCC of inactive lanes when
  preserved) to `sdst` with `write_wave_mask_scalar` (in a DPP16 body of a class whose commit
  applies `dpp_source_suppressed_result`, `x`, the suppressed lanes keep the old `sdst` bits read
  before the call); DIV_FMAS (which reads the low word of the old VCC) and DIV_FIXUP commit
  their FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_division_exec.h:26-136 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3_exec_alu.cpp:6563-6600 @ e74d2436 -/
def division (c : WaveConfig) (e : Entry) (width : Nat) (op : DivOp) (flags mods : BitVec 64)
    (dst : Opnd) (a b cc : Src) (rdna3 : Bool) (sdst : Option Opnd := none)
    (preserveInactive : Bool := false) (x : Dpp.Ctx := Dpp.Ctx.plain) : Body := do
  if c.waveSize != .w32 then gap s!"{e.name}: Wave64 on cdna5 is not modeled"
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let writeMask := exec &&& wm
  let oldCond ← liftRd (vccRawP c)
  let mode ← liftRd (getCell .mode)
  let flags := if width == 64 then float16F64Flags mode flags rdna3
    else Glue.float32Flags mode flags rdna3
  let regs := width / 32
  let zeros : List (Nat → BitVec 32) := (List.range regs).map fun _ => fun _ => 0
  let pm := suppressedMask x
  let (oldSdst, ro) ← match sdst with
    | some s => if pm != 0 then liftRd (readWaveMaskScalarP c s) else pure (0, [])
    | none => pure (0, [])
  let commit (cond : BitVec 64) : Rd (List Write) := match sdst with
    | some s => writeWaveMaskScalarP c s ((cond &&& ~~~pm) ||| (oldSdst &&& pm))
    | none => pure []
  let frameOf (d : List (Nat → BitVec 32)) (ins : List (String × RjArith.Operand))
      (m : BitVec 64) : Frame :=
    .complete flags (some mods) (some m.toNat)
      ([("d", vgprs32 d)] ++ ins ++
        [("condition", .ofWord (if op == .fmas then (oldCond.setWidth 32) else 0))] ++
        statusWords)
  if exec == 0 then
    if op == .scale then
      let out? ← callMirror e.name e.mirror
        (frameOf zeros [("a", vgprs32 zeros), ("b", vgprs32 zeros), ("c", vgprs32 zeros)] 0)
      match out? with
      | none => return { writes := ro ++ [.error .unsupportedOperandValue] }
      | some out =>
        let ws ← liftRd (commit (if preserveInactive then oldCond else outWordN out "condition"))
        return { writes := ro ++ ws }
    else return { writes := ro }
  -- The FP64 sources report a crossing 64-bit scalar selector (`Cdna5.vin64Ub`).
  Diag.addEvents (if width == 64 then Cdna5.vin64Ub c [a, b, cc] exec else []) <| do
    let rd (s : Src) : Rd (RjArith.Operand × List Write) :=
      if width == 64 then (fun r => (pairOf32 r.1, r.2)) <$> vin64 c s exec
      else (fun r => (w1 r.1, r.2)) <$> vin32 c s exec
    let (va, ra) ← liftRd (rd a)
    let (vb, rb) ← liftRd (rd b)
    let (vc, rc) ← liftRd (rd cc)
    let reads := ro ++ ra ++ rb ++ rc
    let ins := [("a", va), ("b", vb), ("c", vc)]
    let finish (out : MirrorOut) (ws : List Write) (al : List Allow) : BodyM Result := do
      if failed ws then return { writes := reads ++ ws, allow := al }
      if op == .scale then
        let cond := outWordN out "condition" |||
          (if preserveInactive then oldCond &&& ~~~exec else 0)
        let cw ← liftRd (commit cond)
        return { writes := reads ++ ws ++ cw, allow := al }
      else
        let causes := outCauses32 out
        return { writes := reads ++ ws ++
                   (if causes == 0 then [] else [.bits .trapsts causes causes]),
                 causes, allow := al }
    if writeMask != exec then
      if failed reads then
        return { writes := reads ++ [.error .unsupportedOperandValue] }
      let out? ← callMirror e.name e.mirror (frameOf zeros ins exec)
      match out? with
      | none => return { writes := reads ++ [.error .unsupportedOperandValue] }
      | some out =>
        if writeMask == 0 then finish out [] []
        else
          let ws ← liftRd (publishWords c dst regs writeMask (outLaneReg out "d"))
          let base ← liftRd (simdVgprBaseP c dst true)
          finish out ws (allowOf out "d" ws (base.getD 0))
    else
      if failed reads then return { writes := reads }
      let direct ← liftRd (bulkWritableP c dst regs)
      let base ← liftRd (simdVgprBaseP c dst true)
      let (d0, m) ← if direct then do
          let old ← liftRd (regs32 c (base.getD 0) regs)
          pure (old, writeMask &&& wm)
        else pure (zeros, writeMask)
      let out? ← callMirror e.name e.mirror (frameOf d0 ins m)
      match out? with
      | none => return { writes := reads ++ [.error .unsupportedOperandValue] }
      | some out =>
        let ws ← if direct then pure (regWords32 c (base.getD 0) m (outLaneReg out "d") regs)
          else liftRd (if regs == 2 then
              writeLanes64P c dst m (fun l => outLaneReg out "d" 1 l ++ outLaneReg out "d" 0 l)
            else writeLanesBytesP c dst m (outLaneReg out "d" 0) 0xF)
        finish out ws (allowOf out "d" ws (base.getD 0))

/-! ## gfx1251 packed FP64 / U64

The generated calls name every argument, so the gap helpers keep the helper's parameter names. -/

section
set_option linter.unusedVariables false

/-- `execute_packed_f64<Fma>` (gfx1251 `V_PK_*_F64`): not modeled. gfx1250 cannot record these
classes (no corpus records); the helper's four-register tuple sources with scalar replication
and its window-crossing destination stay a model gap.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_packed_f64_exec.h:37-94 @ e74d2436 -/
def packedF64 (c : WaveConfig) (e : Entry) (fma : Bool) (mods : BitVec 64) (dst : Opnd)
    (a b : Src) (cc : Option Src := none) : Body :=
  gap s!"{e.name}: gfx1251 packed FP64 (execute_packed_f64) is not modeled"

/-- `execute_packed_u64<ShiftAdd>` (gfx1251 `V_PK_*_U64`): not modeled, as `packedF64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_packed_u64_exec.h:66-127 @ e74d2436 -/
def packedU64 (c : WaveConfig) (e : Entry) (shiftAdd : Bool) (mods : BitVec 64) (dst : Opnd)
    (a b : Src) (cc : Option Src := none) : Body :=
  gap s!"{e.name}: gfx1251 packed U64 (execute_packed_u64) is not modeled"

end

/-! ## Static ISA diagnostics -/

/-- `RegisterAccess::destination_register` of a VGPR destination: its VGPR range (`simd_vgpr_base_mut`,
`max(1, size / 32)` words) when the range is a valid operand range.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1090-1116 @ e74d2436 -/
def dstVgprRangeP (c : WaveConfig) (o : Opnd) : Rd (Option (Nat × Nat)) := do
  let w := max 1 (o.size / 32)
  if o.fieldless || !o.type.isVgprType then return none
  match ← simdVgprBaseP c o true with
  | some b => pure (if validOperandVgprRange c b w then some (b, w) else none)
  | none => pure none

/-- `RegisterAccess::source_register` of a VGPR source: a value-reading operand of a VGPR-capable
kind whose base (`simd_vgpr_base`, `max(1, size / 32)` words) the wave owns; no other source is a
VGPR.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/memory_wait_scoreboard.cpp:79-110 @ e74d2436 -/
def srcVgprRangeP (c : WaveConfig) (o : Opnd) : Rd (Option (Nat × Nat)) := do
  if !o.readsValue || o.size == 0 || !o.isVgpr then return none
  let w := max 1 (o.size / 32)
  match ← simdVgprBaseP c o false with
  | some b => pure (if ownsVgpr c b w then some (b, w) else none)
  | none => pure none

/-- Whether a source VGPR range overlaps the destination range (the first overlap stops the
scan; the reason is reported once).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2071-2081 @ e74d2436 -/
def anyOverlapP (c : WaveConfig) (d : Nat × Nat) : List Opnd → Rd Bool
  | [] => pure false
  | o :: os => do
    match ← srcVgprRangeP c o with
    | some (b, w) => if b < d.1 + d.2 && d.1 < b + w then pure true else anyOverlapP c d os
    | none => anyOverlapP c d os

/-- The static ISA diagnostics of a cdna5 VFP class, in `report_static_isa_diagnostics` order,
each on a non-empty EXEC: `INVALID_IU_MODIFIERS` (`iu`), `RESERVED_CVT_SCALE_SELECTOR`
(`reserved`), and `CHECK_CVT_SCALE_OVERLAP` (`overlap`: the first destination's VGPR range
against every source VGPR range). The flags are the constructor's (`flags_ |=`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2050-2083 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3_cvt.cpp:3011-3014 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p.cpp:1096-1098 @ e74d2436 -/
def staticUbP (c : WaveConfig) (i : Inst) (iu reserved overlap : Bool) : Rd (List Event) := do
  let exec ← execMaskP c
  if exec == 0 then return []
  let e1 := if iu then Diag.ub "undefined IU DOT/WMMA modifiers" else []
  let e2 := if reserved then Diag.ub "reserved FP8/BF8 packed scale selector" else []
  let e3 ← if !overlap then pure [] else do
    match ← dstVgprRangeP c (opnd i.dsts 0) with
    | none => pure []
    | some d =>
      if ← anyOverlapP c d i.srcs then pure (Diag.ub "packed scale destination overlaps a source VGPR")
      else pure []
  return e1 ++ e2 ++ e3

/-- A body after the static ISA diagnostics of its class (`staticUbP`): the events come first.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2050-2083 @ e74d2436 -/
def withStaticUb (c : WaveConfig) (i : Inst) (iu reserved overlap : Bool) (b : Body) : Body := do
  let ev ← liftRd (staticUbP c i iu reserved overlap)
  let r ← b
  return { r with events := ev ++ r.events }

/-! ## Class bodies -/

/-- A cdna5 VFP class body: the static ISA diagnostics its constructor arms (`iu` and
`reserved` on the encoding fields, `overlap`), then `execute_impl`: the modifier dispatch
(`disp`) runs `execute_modifier_impl` (`Dpp.modifierBody`: the staging `spec`, then `tail` on the
staged sources in the DPP16/DPP8 context), otherwise `tail` on the decoded sources outside any
modifier path (`Dpp.Ctx.plain`). The generated bodies (`RjIsa.Exec.Gen.Cdna5.Vfp`) are the tails.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.cpp:2050-2083 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop2_exec.cpp:111-115 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3_exec_alu.cpp:6546-6550 @ e74d2436 -/
def kernelOf (c : WaveConfig) (i : Inst) (name : String) (disp : Disp) (spec : Dpp.Spec)
    (tail : WaveConfig → Inst → Dpp.Ctx → List Src → Body)
    (iu reserved : Decode.Cdna5.DecodedInst → Bool := fun _ => false) (overlap : Bool := false) :
    Body :=
  let d : Decode.Cdna5.DecodedInst := { cls := i.cls, words := i.words }
  let run : Body := match disp with
    | .none => tail c i Dpp.Ctx.plain (Src.ofList i.srcs)
    | .dpp16 =>
      if d.get "src0" == 250 then Hand.Cdna5.Dpp.modifierBody name spec c d i.srcs (tail c i)
      else tail c i Dpp.Ctx.plain (Src.ofList i.srcs)
    | .dual => Hand.Cdna5.Dpp.body name spec c d i.srcs (tail c i)
  let ub := iu d
  let rs := reserved d
  if ub || rs || overlap then withStaticUb c i ub rs overlap run else run

end RjIsa.Glue.Cdna5.Vfp
