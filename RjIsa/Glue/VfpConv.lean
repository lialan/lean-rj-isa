-- SPDX-License-Identifier: MIT
import RjIsa.Glue.VfpFloat

/-!
# VALU floating-point glue: scaled conversions and division (U-VFP)

Ports of `rj_arith_wide_conversion_exec.h` (`execute_scaled_conversion`,
`execute_wide_scaled_widen`, `execute_wide_scaled_narrow`) and `rj_arith_division_exec.h`
(`execute_division`), on top of `RjIsa.Glue.VfpCore`.
-/

namespace RjIsa.Exec.Vfp

/-- The three operations of `execute_division`. -/
inductive DivOp where
  | scale | fmas | fixup
  deriving DecidableEq, Repr

end RjIsa.Exec.Vfp

namespace RjIsa.Glue.Vfp

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Vfp RjArith

/-- The lanes of `mask` whose scale word does not have exponent 255 (`(scale >> 23) & 255`):
the `data_mask` / `seed_mask` loops of the scaled conversions.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_wide_conversion_exec.h:31-36 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_wide_conversion_exec.h:121-126 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_wide_conversion_exec.h:199-204 @ e74d2436 -/
def finiteScaleLanes (mask : BitVec 64) (scale : Nat → BitVec 32) : BitVec 64 :=
  (List.range 64).foldl (fun m l =>
    if mask.getLsbD l && ((scale l >>> 23) &&& 255) == 255 then m &&& ~~~(BitVec.twoPow 64 l)
    else m) mask

/-- `execute_scaled_conversion<Narrow, Ternary, PairA, PairD, SignedSpecialScale, SeedB>`: nothing
on an empty `EXEC & vgpr_write_mask`; the scale is read first; lanes with an exponent-255 scale
do not read A (unless the special scale is signed) or B (unless also not a seed); A is a numeric
pair (`PairA`) or the selected bytes of one word; the result is a pair (`PairD`) or one word
published with the destination byte mask (direct for whole words or narrowing, which preserves
the other bytes). No FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_wide_conversion_exec.h:15-80 @ e74d2436 -/
def scaledConversion (c : WaveConfig) (e : Entry) (narrow ternary pairA pairD signedSpecialScale
    seedB : Bool) (flags mods : BitVec 64) (dst srcA : Opnd) (srcB : Option Opnd) (scale : Opnd)
    (srcBytes dstBytes : BitVec 4) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  if mask == 0 then return { writes := [] }
  let (vs, rs) ← liftRd (vin32 c scale mask)
  let dataMask := finiteScaleLanes mask vs
  let aMask := if signedSpecialScale then mask else dataMask
  let bMask := if signedSpecialScale && !seedB then mask else dataMask
  let (a, ra) ← if pairA then do
      let r ← liftRd (vin64 c srcA aMask)
      pure (pairOf r.1, r.2)
    else do
      let r ← liftRd (vin32 c srcA aMask srcBytes)
      pure (v1 r.1, r.2)
  let (vb, rb) ← match ternary, srcB with
    | true, some b => liftRd (vin32 c b bMask)
    | _, _ => pure (fun _ => 0, [])
  Diag.addEvents (if pairA then vin64Ub c [srcA] aMask else []) <| runCall c (rs ++ ra ++ rb)
    { entry := e, flags, mods,
      inputs := if ternary then [("a", a), ("b", v1 vb), ("c", v1 vs)]
        else [("a", a), ("b", v1 vs)],
      dst := if pairD then .w64 dst true
        else .w32 dst (dstBytes == 0xF || narrow) dstBytes narrow,
      mask, causes := false }

/-- `execute_wide_scaled_widen` (no byte scale): nothing on an empty `EXEC & vgpr_write_mask` or
an unowned source or destination range; the scale is read on that mask; when some lane has a
finite scale the source registers are read as stored, else zeros; the entry gets `mode` as its
instruction flags; the `output_words` destination registers are written on the mask. No FP
status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_wide_conversion_exec.h:84-180 @ e74d2436 -/
def wideScaledWiden (c : WaveConfig) (e : Entry) (flags : BitVec 64) (dst src : Nat)
    (scale : Opnd) (outputWords : Nat) (mode : BitVec 64 := 0) (inputWords : Nat := 6) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  if mask == 0 || !ownsVgpr c src inputWords || !ownsVgpr c dst outputWords then
    return { writes := [] }
  let (vs, rs) ← liftRd (vin32 c scale mask)
  let dataMask := finiteScaleLanes mask vs
  if failed rs then return { writes := rs }
  let a ← if dataMask != 0 then liftRd (readRegsP src inputWords)
    else pure ((List.range inputWords).map fun _ => fun _ => 0)
  runCall c rs
    { entry := e, flags, mods := mode, inputs := [("a", vgprsOf a), ("b", v1 vs)],
      dst := .wide dst outputWords, mask, causes := false }

/-- `execute_wide_scaled_narrow<Ternary>` on gfx950 (six output registers): nothing on an empty
`EXEC & vgpr_write_mask` or an unowned range; the scale is read on that mask; seeds are not read
on exponent-255 lanes; A (`input_words` registers) and, interleaved, B (16 registers) are read
as stored; a seed operand is read on the finite-scale lanes; the six destination registers are
written on the mask. No FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_wide_conversion_exec.h:181-276 @ e74d2436 -/
def wideScaledNarrow (c : WaveConfig) (e : Entry) (ternary : Bool) (flags : BitVec 64)
    (dst srcA srcB : Nat) (inputWords : Nat) (interleaved : Bool) (seed : Option Opnd)
    (scale : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let mask := exec &&& wm
  if mask == 0 || !ownsVgpr c srcA inputWords || (interleaved && !ownsVgpr c srcB 16) ||
      !ownsVgpr c dst 6 then
    return { writes := [] }
  let (vs, rs) ← liftRd (vin32 c scale mask)
  let seedMask := finiteScaleLanes mask vs
  if failed rs then return { writes := rs }
  let a ← liftRd (readRegsP srcA inputWords)
  let (b, rb) ← if interleaved then do
      let r ← liftRd (readRegsP srcB 16)
      pure (r, [])
    else match seed with
      | some s => do
        let r ← liftRd (vin32 c s seedMask)
        pure ([r.1], r.2)
      | none => pure ([], [])
  if failed rb then return { writes := rs ++ rb }
  runCall c (rs ++ rb)
    { entry := e, flags, mods := 0,
      inputs := if ternary then [("a", vgprsOf a), ("b", vgprsOf b), ("c", v1 vs)]
        else [("a", vgprsOf a), ("b", v1 vs)],
      dst := .wide dst 6, mask, causes := false }

/-- The publication of already-computed division results (`publish` copying the staged result):
the destination storage takes the words on the lanes of `lanes` (direct), or the write view
does (staged).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_division_exec.h:96-115 @ e74d2436 -/
def publishWords (c : WaveConfig) (dst : Opnd) (regs : Nat) (lanes : BitVec 64)
    (val : Nat → Nat → BitVec 32) : Rd (List Write) := do
  let direct ← directBaseP c dst regs
  match direct with
  | some b =>
    let wm ← vgprWriteMaskP c
    pure (regWords b (lanes &&& wm) val regs)
  | none =>
    if regs == 2 then lanesW lanes (fun l => stageLane64P c dst l (val 1 l ++ val 0 l)) (List.range 64)
    else lanesW lanes (fun l => stageLane32P c dst 0xF l (val 0 l)) (List.range 64)

/-- `execute_division<Width, Op>` with gfx950 entries:

* an empty EXEC: DIV_SCALE validates the semantics (a call with no lanes) and commits the
  condition (the old VCC when inactive lanes are preserved); the others do nothing;
* the sources are read on EXEC (pairs for FP64);
* a write mask narrower than EXEC stages the call on all of EXEC (a failed read also reports
  `UnsupportedOperandValue`) and publishes the result on the write mask; otherwise the call
  publishes directly;
* on success DIV_SCALE writes its condition (with the old VCC of inactive lanes when preserved)
  to `sdst`; DIV_FMAS (which reads the old VCC) and DIV_FIXUP commit their FP status.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_division_exec.h:26-136 @ e74d2436 -/
def divisionCore (c : WaveConfig) (e : Entry) (width : Nat) (op : DivOp) (flags mods : BitVec 64)
    (dst a b cc : Opnd) (rdna3 : Bool) (sdst : Option Opnd := none) (preserveInactive : Bool := false) :
    Body := do
  let exec ← liftRd (execMaskP c)
  let wm ← liftRd (vgprWriteMaskP c)
  let writeMask := exec &&& wm
  let oldCond ← liftRd (vccRawP c)
  let mode ← liftRd (getCell .mode)
  let flags := if width == 64 then float16F64Flags mode flags rdna3 else float32Flags mode flags rdna3
  let regs := width / 32
  let zeros : List (Nat → BitVec 32) := (List.range regs).map fun _ => fun _ => 0
  let commit (cond : BitVec 64) : Rd (List Write) := match sdst with
    | some s => writeWaveMaskScalarP c s cond
    | none => pure []
  let frameOf (d : List (Nat → BitVec 32)) (ins : List (String × Operand)) (m : BitVec 64) :
      Frame :=
    .complete flags (some mods) (some m.toNat)
      ([("d", vgprsOf d)] ++ ins ++
        [("condition", .ofWord (if op == .fmas then oldCond else 0)),
         ("trapsts", .ofWord (0 : BitVec 32))])
  if exec == 0 then
    if op == .scale then
      let out? ← callMirror e.name e.mirror
        (frameOf zeros [("a", vgprsOf zeros), ("b", vgprsOf zeros), ("c", vgprsOf zeros)] 0)
      match out? with
      | none => return { writes := [.error .unsupportedOperandValue] }
      | some out =>
        let ws ← liftRd (commit (if preserveInactive then oldCond else outWordN out "condition"))
        return { writes := ws }
    else return { writes := [] }
  let rd (o : Opnd) : Rd (Operand × List Write) :=
    if width == 64 then (fun r => (pairOf r.1, r.2)) <$> vin64 c o exec
    else (fun r => (v1 r.1, r.2)) <$> vin32 c o exec
  let (va, ra) ← liftRd (rd a)
  let (vb, rb) ← liftRd (rd b)
  let (vc, rc) ← liftRd (rd cc)
  let reads := ra ++ rb ++ rc
  let ins := [("a", va), ("b", vb), ("c", vc)]
  let finish (out : MirrorOut) (ws : List Write) (al : List Allow) : BodyM Result := do
    if failed ws then return { writes := reads ++ ws, allow := al }
    if op == .scale then
      let cond := outWordN out "condition" |||
        (if preserveInactive then oldCond &&& ~~~exec else 0)
      let cw ← liftRd (commit cond)
      return { writes := reads ++ ws ++ cw, allow := al }
    else
      let causes := outCauses out
      return { writes := reads ++ ws ++ (if causes == 0 then [] else [.bits .trapsts causes causes]),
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
    let direct ← liftRd (directBaseP c dst regs)
    let (d0, m) ← match direct with
      | some bse => do
        let old ← liftRd (readRegsP bse regs)
        pure (old, writeMask &&& wm)
      | none => pure (zeros, writeMask)
    let out? ← callMirror e.name e.mirror (frameOf d0 ins m)
    match out? with
    | none => return { writes := reads ++ [.error .unsupportedOperandValue] }
    | some out =>
      let ws ← match direct with
        | some bse => pure (regWords bse m (outLaneReg out "d") regs)
        | none => liftRd (if regs == 2 then
            lanesW m (fun l => stageLane64P c dst l (outLaneReg out "d" 1 l ++ outLaneReg out "d" 0 l))
              (List.range 64)
          else lanesW m (fun l => stageLane32P c dst 0xF l (outLaneReg out "d" 0 l)) (List.range 64))
      let base ← liftRd (simdVgprBaseP c dst true)
      finish out ws (allowOf out "d" ws (base.getD 0))

/-- `divisionCore` with its diagnostics: the FP64 sources on EXEC (`vin64Ub`), and DIV_SCALE's
condition commit to `sdst` (`write_wave_mask_scalar`), which runs exactly on the path without an
execution error (a crossing destination writes nothing).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_division_exec.h:26-136 @ e74d2436 -/
def division (c : WaveConfig) (e : Entry) (width : Nat) (op : DivOp) (flags mods : BitVec 64)
    (dst a b cc : Opnd) (rdna3 : Bool) (sdst : Option Opnd := none) (preserveInactive : Bool := false) :
    Body :=
  Diag.withEvents
    (do
      let exec ← execMaskP c
      pure (if width == 64 then vin64Ub c [a, b, cc] exec else []))
    (fun _ => match op, sdst with
      | .scale, some s => Diag.maskDstP c s
      | _, _ => pure [])
    (divisionCore c e width op flags mods dst a b cc rdna3 sdst preserveInactive)

end RjIsa.Glue.Vfp
