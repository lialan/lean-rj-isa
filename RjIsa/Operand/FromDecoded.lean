-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Access
import RjIsa.Decode.Core

/-!
# Decoded operands

Maps the decoder's operand objects (`RjIsa.Decode.Opnd`) to this layer's `Opnd`, so the sources
and destinations of a `DecodedInst` can be read and written with `readScalar32P`/`readLane32P`/
`writeLane32P`/... and projected to an operand slice.

The decoder records each operand's type, `size_bits`, `encoding_value`, fieldless flag and
literal widening, and the construction-time setters the generated constructors apply after the
literal/DPP/SDWA fix-ups:

* `set_vgpr_msb_role` (the GPR-index role), assigned by operand name, not by list position
  (`v_fmamk_f32` gives `vsrc1`, source 2, the role `Src2`; read-modify-write forms list `vdst` as
  a source with role `Dst`);
* `set_lane_inline_float_format` (`F32`/`BF16` for 221 operands);
* `set_register_byte_mask` (sub-dword store data, op_sel/op_sel_hi halves) and
  `set_preserve_unwritten_bytes` (op_sel destinations).

There are two paths:

* `Opnd.ofDecodedMeta`, `srcOperandsMeta`, `dstOperandsMeta`: everything comes from the decoder;
* `Opnd.ofDecoded o setters`, `srcOperands i set`, `dstOperands i set`: the caller supplies the
  setters. `ofDecodedMeta_eq` and `srcOperandsMeta_eq` (`RjIsa.Verify.OperandFromDecoded`) show
  the two agree when the caller supplies the decoder's (`Setters.ofDecoded`, `decodedSetters`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:264,273-275,280,350 @ e74d2436
-/

namespace RjIsa.Operand

/-- The decoder's operand type (`OPR_*` constructors) as this layer's. -/
def OprType.ofDecode : Decode.OprType → OprType
  | .OPR_ACCVGPR => .accvgpr | .OPR_DSMEM => .dsmem | .OPR_FLAT_SCRATCH => .flatScratch
  | .OPR_GPUMEM => .gpumem | .OPR_HWREG => .hwreg | .OPR_LABEL => .label | .OPR_PC => .pc
  | .OPR_SDST => .sdst | .OPR_SDST_EXEC => .sdstExec | .OPR_SDST_M0 => .sdstM0
  | .OPR_SENDMSG => .sendmsg | .OPR_SIMM16 => .simm16 | .OPR_SIMM32 => .simm32
  | .OPR_SIMM4 => .simm4 | .OPR_SIMM8 => .simm8 | .OPR_SMEM_OFFSET => .smemOffset
  | .OPR_SRC => .src | .OPR_SRC_ACCVGPR => .srcAccvgpr | .OPR_SRC_NOLDS => .srcNolds
  | .OPR_SRC_NOLIT => .srcNolit | .OPR_SRC_SIMPLE => .srcSimple | .OPR_SRC_VGPR => .srcVgpr
  | .OPR_SRC_VGPR_OR_ACCVGPR => .srcVgprOrAccvgpr
  | .OPR_SRC_VGPR_OR_ACCVGPR_OR_CONST => .srcVgprOrAccvgprOrConst
  | .OPR_SREG => .sreg | .OPR_SREG_NOVCC => .sregNovcc | .OPR_SSRC => .ssrc
  | .OPR_SSRC_LANESEL => .ssrcLanesel | .OPR_SSRC_NOLIT => .ssrcNolit
  | .OPR_SSRC_SPECIAL_SCC => .ssrcSpecialScc | .OPR_VCC => .vcc | .OPR_VGPR => .vgpr
  | .OPR_VGPR_OR_ACCVGPR => .vgprOrAccvgpr | .OPR_VGPR_OR_LDS => .vgprOrLds
  | .OPR_WAITCNT => .waitcnt

/-- The mapping keeps the enumerator name. -/
theorem OprType.name_ofDecode (t : Decode.OprType) : (OprType.ofDecode t).name = t.cname := by
  cases t <;> rfl

/-- The decoder's literal widening. -/
def Literal32Widening.ofDecode : Decode.Widen → Literal32Widening
  | .zext => .zeroExtend | .sext => .signExtend | .rep32 => .replicate32 | .f64hi => .f64HighBits

/-- The decoder's GPR-index role (`amdgpu::VgprMsbRole`, same enumerators). -/
def VgprMsbRole.ofDecode : Decode.Role → VgprMsbRole
  | .none => .none | .src0 => .src0 | .src1 => .src1 | .src2 => .src2 | .dst => .dst

/-- The decoder's lane inline-float format (`Operand::LaneInlineFloatFormat`). -/
def LaneFloatFormat.ofDecode : Decode.LaneFmt → LaneFloatFormat
  | .f16 => .f16 | .f32 => .f32 | .bf16 => .bf16

/-- `encoding_value_` from the decoder's C++ `int`: selectors are non-negative; an immediate keeps
its unsigned 32-bit pattern (a literal `val` is the signed reading of the literal word). -/
def evOfInt (v : Int) : Nat := (v % 2 ^ 32).toNat

/-- Construction-time setters supplied by the caller (the `ofDecoded` path).

* `role`: `set_vgpr_msb_role`;
* `laneFloat`: `set_lane_inline_float_format`;
* `preserve`: `set_preserve_unwritten_bytes` with this `register_byte_mask`;
* `byteMask`: `set_register_byte_mask` without byte preservation (`preserve` takes precedence). -/
structure Setters where
  role : VgprMsbRole := .none
  laneFloat : LaneFloatFormat := .f16
  /-- `set_preserve_unwritten_bytes` with this `register_byte_mask`. -/
  preserve : Option (BitVec 4) := none
  /-- `set_register_byte_mask` alone. -/
  byteMask : Option (BitVec 4) := none
  deriving DecidableEq, Repr

/-- The setters the decoder recorded for an operand. -/
def Setters.ofDecoded (o : Decode.Opnd) : Setters :=
  { role := VgprMsbRole.ofDecode o.role, laneFloat := LaneFloatFormat.ofDecode o.laneFmt,
    preserve := if o.preserve then some (BitVec.ofNat 4 o.bmask) else none,
    byteMask := some (BitVec.ofNat 4 o.bmask) }

/-- The operand of a decoder operand object with caller-supplied setters. A fieldless operand
is inert (every cdna4 decoder applies `apply_fieldless_caps(false, false, false)`); otherwise the
capability flags follow the type, as in the operand constructor.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.cpp:27-30,252-253,270-274 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:316-329 @ e74d2436 -/
def Opnd.ofDecoded (o : Decode.Opnd) (x : Setters := {}) : Opnd :=
  let type := OprType.ofDecode o.ty
  let size := o.size.toNat
  let ev := evOfInt o.val
  if o.fieldless then Opnd.inert type size ev
  else
    { type, size, ev, widening := o.widen.map Literal32Widening.ofDecode, role := x.role,
      laneFloat := x.laneFloat, preserveBytes := x.preserve.isSome,
      byteMask := x.preserve.getD (x.byteMask.getD 0xF) }

/-- The operand of a decoder operand object, with the setters the decoder recorded: role, lane
inline-float format, register byte mask (`uint8_t`; cdna4 masks fit in four bits) and byte
preservation. A fieldless operand is inert (the decoder's emitter checks that no setter targets
one).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.cpp:27-30,252-253,270-274 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:262-280,316-329,350 @ e74d2436 -/
def Opnd.ofDecodedMeta (o : Decode.Opnd) : Opnd :=
  let type := OprType.ofDecode o.ty
  let size := o.size.toNat
  let ev := evOfInt o.val
  if o.fieldless then Opnd.inert type size ev
  else
    { type, size, ev, widening := o.widen.map Literal32Widening.ofDecode,
      role := VgprMsbRole.ofDecode o.role, laneFloat := LaneFloatFormat.ofDecode o.laneFmt,
      preserveBytes := o.preserve, byteMask := BitVec.ofNat 4 o.bmask }

/-- The source operands of a decoded instruction, in rocjitsu order; `set j` gives source `j`'s
setters. -/
def srcOperands (i : Decode.DecodedInst) (set : Nat → Setters := fun _ => {}) : List Opnd :=
  i.srcs.mapIdx fun j o => Opnd.ofDecoded o (set j)

/-- The destination operands of a decoded instruction, in rocjitsu order. -/
def dstOperands (i : Decode.DecodedInst) (set : Nat → Setters := fun _ => {}) : List Opnd :=
  i.dsts.mapIdx fun j o => Opnd.ofDecoded o (set j)

/-- The source operands of a decoded instruction, in rocjitsu order, with the decoder's setters.
A read-modify-write destination listed as a source is the same operand object, so it carries
the destination's role. -/
def srcOperandsMeta (i : Decode.DecodedInst) : List Opnd := i.srcs.map Opnd.ofDecodedMeta

/-- The destination operands of a decoded instruction, with the decoder's setters. -/
def dstOperandsMeta (i : Decode.DecodedInst) : List Opnd := i.dsts.map Opnd.ofDecodedMeta

/-- The decoder's setters for position `j` of an operand list (the `set` argument of
`srcOperands`/`dstOperands` that reproduces the decoder). -/
def decodedSetters (l : List Decode.Opnd) (j : Nat) : Setters := Setters.ofDecoded (l.getD j default)

/-! ## Reading a decoded instruction's sources -/

/-- One operand for one lane at its width: a 64-bit operand through `read_lane64`, any other
through `read_lane` (zero-extended). -/
def readLaneAnyP (c : WaveConfig) (o : Opnd) (lane : Nat) : Rd (BitVec 64 × List Write) :=
  if o.size == 64 then readLane64P c o lane
  else (fun r => (r.1.setWidth 64, r.2)) <$> readLane32P c o lane

/-- One operand as a scalar at its width: `read_scalar64` or `read_scalar` (zero-extended). -/
def readScalarAnyP (c : WaveConfig) (o : Opnd) : Rd (BitVec 64 × List Write) :=
  if o.size == 64 then readScalar64P c o
  else (fun r => (r.1.setWidth 64, r.2)) <$> readScalar32P c o

/-- Read operands in order with `rd`; the writes are the reads' error reports, in order. -/
def readAllP (rd : Opnd → Rd (BitVec 64 × List Write)) :
    List Opnd → Rd (List (BitVec 64) × List Write)
  | [] => pure ([], [])
  | o :: os => do
    let (v, w) ← rd o
    let (vs, ws) ← readAllP rd os
    pure (v :: vs, w ++ ws)

/-- The reads of a decoded instruction's sources for one lane. -/
def srcLaneReadsP (c : WaveConfig) (i : Decode.DecodedInst) (lane : Nat)
    (set : Nat → Setters := fun _ => {}) : Rd (List (BitVec 64) × List Write) :=
  readAllP (readLaneAnyP c · lane) (srcOperands i set)

/-- The slice a decoded instruction's source reads for one lane depend on. -/
def srcLaneSlice {c : WaveConfig} (s : WaveState c) (i : Decode.DecodedInst) (lane : Nat)
    (set : Nat → Setters := fun _ => {}) : Slice :=
  project s (srcLaneReadsP c i lane set)

/-- The reads of a decoded instruction's sources for one lane, with the decoder's setters. -/
def srcLaneReadsMetaP (c : WaveConfig) (i : Decode.DecodedInst) (lane : Nat) :
    Rd (List (BitVec 64) × List Write) :=
  readAllP (readLaneAnyP c · lane) (srcOperandsMeta i)

/-- The slice `srcLaneReadsMetaP` depends on. -/
def srcLaneSliceMeta {c : WaveConfig} (s : WaveState c) (i : Decode.DecodedInst) (lane : Nat) :
    Slice :=
  project s (srcLaneReadsMetaP c i lane)

end RjIsa.Operand
