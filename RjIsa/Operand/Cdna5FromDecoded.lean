-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Cdna5
import RjIsa.Operand.FromDecoded
import RjIsa.Decode.Cdna5.Core

/-!
# Decoded cdna5 operands

Maps the cdna5 decoder's operands (`RjIsa.Decode.Cdna5.Opnd`) to the cdna5 operand layer's
`Opnd`, so the sources and destinations of a `Decode.Cdna5.DecodedInst` can be read and written
with `readScalar32P`, `readLane32P`, `writeLane32P`, ... Everything comes from the decoder, which
applies the generated constructors' setters: the type, `size_bits`, the encoding value (as the
unsigned 32-bit pattern; a 64-bit literal's low word), the 32-bit literal widening, the 64-bit
literal when `has_literal64_`, the VGPR-MSB role, the lane inline-float format, the packed 16-bit
source/destination flags, and the byte window. A fieldless operand is inert (reads 0, writes
nothing).

The decoder's wave-mask flag (`wave_mask_`, set on VOPD's `v_dual_cndmask_b32` mask source) is
not carried: a body that reads a wave mask calls `readWaveMaskScalarP`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.h:19-151 @ e74d2436
-/

namespace RjIsa.Operand.Cdna5

/-- The decoder's operand type (`OPR_*` constructors) as this layer's. -/
def OprType.ofDecode : Decode.Cdna5.OprType → OprType
  | .OPR_CLAUSE => .clause | .OPR_DELAY => .delay | .OPR_DSMEM => .dsmem | .OPR_EXEC => .exec
  | .OPR_GPUMEM => .gpumem | .OPR_HWREG => .hwreg | .OPR_LABEL => .label | .OPR_PC => .pc
  | .OPR_SDST => .sdst | .OPR_SDST_EXEC => .sdstExec | .OPR_SDST_M0 => .sdstM0
  | .OPR_SENDMSG => .sendmsg | .OPR_SENDMSG_RTN => .sendmsgRtn
  | .OPR_SET_VGPR_MSB => .setVgprMsb | .OPR_SGPR => .sgpr | .OPR_SIMM16 => .simm16
  | .OPR_SIMM24 => .simm24 | .OPR_SIMM32 => .simm32 | .OPR_SIMM5 => .simm5
  | .OPR_SIMM64 => .simm64 | .OPR_SIMM8 => .simm8 | .OPR_SLEEP => .sleep
  | .OPR_SMEM_OFFSET => .smemOffset | .OPR_SMEM_OFFSET_NOK => .smemOffsetNok | .OPR_SRC => .src
  | .OPR_SRC_NOINLINE => .srcNoinline | .OPR_SRC_SIMPLE => .srcSimple
  | .OPR_SRC_VGPR => .srcVgpr | .OPR_SRC_VGPR_OR_INLINE => .srcVgprOrInline | .OPR_SREG => .sreg
  | .OPR_SREG_M0 => .sregM0 | .OPR_SSRC => .ssrc | .OPR_SSRC_BARRIER_ID => .ssrcBarrierId
  | .OPR_SSRC_LANESEL => .ssrcLanesel | .OPR_SSRC_SPECIAL_SCC => .ssrcSpecialScc
  | .OPR_VCC => .vcc | .OPR_VERSION => .version | .OPR_VGPR => .vgpr
  | .OPR_WAIT_ALU => .waitAlu | .OPR_WAIT_MEM_DS => .waitMemDs

/-- The mapping keeps the enumerator name. -/
theorem OprType.name_ofDecode (t : Decode.Cdna5.OprType) : (OprType.ofDecode t).name = t.cname := by
  cases t <;> rfl

/-- A decoded cdna5 operand as this layer's (see the module comment). -/
def Opnd.ofDecoded (o : Decode.Cdna5.Opnd) : Opnd :=
  let type := OprType.ofDecode o.ty
  let size := o.size.toNat
  let ev := evOfInt o.val
  if o.fieldless then { type, size, ev, readsValue := false, writable := false, fieldless := true }
  else
    { type, size, ev, widening := o.widen.map Literal32Widening.ofDecode,
      lit64 := if o.has64 then o.lit64.map (BitVec.ofNat 64 ·) else none,
      laneFloat := LaneFloatFormat.ofDecode o.laneFmt, role := VgprMsbRole.ofDecode o.role,
      packedSrc16 := o.src16, packedDst16 := o.dst16, preserveBytes := o.preserve,
      byteMask := BitVec.ofNat 4 o.bmask }

/-- The source operands of a decoded cdna5 instruction, in rocjitsu order. -/
def srcOperands (i : Decode.Cdna5.DecodedInst) : List Opnd := i.srcs.map Opnd.ofDecoded

/-- The destination operands of a decoded cdna5 instruction, in rocjitsu order. -/
def dstOperands (i : Decode.Cdna5.DecodedInst) : List Opnd := i.dsts.map Opnd.ofDecoded

end RjIsa.Operand.Cdna5
