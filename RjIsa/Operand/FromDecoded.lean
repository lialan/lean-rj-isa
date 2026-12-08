-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Access
import RjIsa.Decode.Core

/-!
# Decoded operands

Maps the decoder's operand objects (`RjIsa.Decode.Opnd`: type, `size_bits`, `encoding_value`,
fieldless flag, literal widening) to this layer's `Opnd`, so the sources and destinations of a
`DecodedInst` can be read and written with `readScalar32P`/`readLane32P`/`writeLane32P`/... and
projected to an operand slice.

The decoder does not record the construction-time setters that follow the operand constructors,
so the caller supplies them:

* `set_vgpr_msb_role` (the GPR-index role): cdna4 VALU constructors assign it by operand name,
  not by list position (`v_fmamk_f32` gives `vsrc1`, source 2, the role `Src2`; read-modify-write
  forms list `vdst` as a source with role `Dst`);
* `set_lane_inline_float_format` (`F32`/`BF16` for 221 operands);
* `set_preserve_unwritten_bytes` / `set_register_byte_mask` (SDWA and op_sel destinations).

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

/-- `encoding_value_` from the decoder's C++ `int`: selectors are non-negative; an immediate keeps
its unsigned 32-bit pattern (a literal `val` is the signed reading of the literal word). -/
def evOfInt (v : Int) : Nat := (v % 2 ^ 32).toNat

/-- The construction-time setters the decoder does not record. -/
structure Setters where
  role : VgprMsbRole := .none
  laneFloat : LaneFloatFormat := .f16
  /-- `set_preserve_unwritten_bytes` with this `register_byte_mask`. -/
  preserve : Option (BitVec 4) := none
  deriving DecidableEq, Repr

/-- The operand of a decoder operand object. A fieldless operand is inert (every cdna4 decoder
applies `apply_fieldless_caps(false, false, false)`); otherwise the capability flags follow the
type, as in the operand constructor.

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
      byteMask := x.preserve.getD 0xF }

/-- The source operands of a decoded instruction, in rocjitsu order; `set j` gives source `j`'s
setters. -/
def srcOperands (i : Decode.DecodedInst) (set : Nat → Setters := fun _ => {}) : List Opnd :=
  i.srcs.mapIdx fun j o => Opnd.ofDecoded o (set j)

/-- The destination operands of a decoded instruction, in rocjitsu order. -/
def dstOperands (i : Decode.DecodedInst) (set : Nat → Setters := fun _ => {}) : List Opnd :=
  i.dsts.mapIdx fun j o => Opnd.ofDecoded o (set j)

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

end RjIsa.Operand
