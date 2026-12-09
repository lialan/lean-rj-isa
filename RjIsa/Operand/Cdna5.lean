-- SPDX-License-Identifier: MIT
import RjIsa.Operand.Guard
import RjIsa.State.Cdna5

/-!
# Operands on gfx1250 (rocjitsu `cdna5`)

The cdna5 operand backend (`generated/cdna5/operand_exec.cpp`) under rocjitsu's typed
`RegisterAccess` overloads, as read programs over `Loc` like the cdna4 layer
(`RjIsa.Operand.Access`), which stays as it is. What gfx1250 changes:

* **VGPR-MSB banks.** A VGPR selector names physical VGPR `field + 256 * bank`, where `bank` is the
  two-bit MODE[19:12] selector of the operand's decoded role (`vgprMsbForRoleP`; role `None`
  selects bank 0). Every access resolves it, reads and writes alike: writes use the decoded role
  for the bank and `writeRole` (`None` taken as `Dst`) only for GPR indexing, which is off on
  gfx1250 (`applyGprIdxP` is the identity, `Verify.OperandCdna5`).
* **Wave32.** 32 lanes of 1,024 VGPRs; the lane loops run over `c.lanes`, the lane masks are the
  low EXEC/VCC words (`execMaskP`), and the upper words are scalar scratch.
* **Packed 16-bit halves.** A packed 16-bit source or destination (`OPR_VGPR` selectors 0-255,
  `OPR_SRC` 256-511; 0-127 the low half, 128-255 the high half of register `sel - 128`) reads the
  full word and extracts the half, or merges the half into the word (byte mask 0x3 or 0xC).
* **Literals.** 32-bit literals are `OPR_SIMM32` (with a widening for 64-bit sources) as on cdna4;
  64-bit literals (`OPR_SIMM64`, `has_literal64_`) read their low word in 32-bit reads and the full
  value in 64-bit reads. M0 is selector 125 (`kM0EncodingValue`), NULL 124. Inline constants are
  the shared ones (`RjIsa.Operand.Scalar`): a BF16 lane read of a floating inline selector is the
  high half of the F32 pattern, an F16 read the F16 pattern.
* **VOPD.** `Vopd` builds its own operands from the words (`vopdOperands`): both slots read
  pre-instruction storage, so a body reads all four sources before either destination is written.

Not modelled here: DPP/DPP8 read delegates (the modifier paths are model gaps), the SIMD bulk
paths (`read_lane_chunk`, `write_operand` views; the lane-wise accessors are the specification,
as on cdna4), and observer notifications.
-/

namespace RjIsa.Operand.Cdna5

open WaveState RjIsa.Operand

/-! ## Operand types -/

/-- The cdna5 operand type tag (`cdna5::OperandType`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_types.h:13-54 @ e74d2436 -/
inductive OprType where
  | clause | delay | dsmem | exec | gpumem | hwreg | label | pc | sdst | sdstExec | sdstM0
  | sendmsg | sendmsgRtn | setVgprMsb | sgpr | simm16 | simm24 | simm32 | simm5 | simm64 | simm8
  | sleep | smemOffset | smemOffsetNok | src | srcNoinline | srcSimple | srcVgpr | srcVgprOrInline
  | sreg | sregM0 | ssrc | ssrcBarrierId | ssrcLanesel | ssrcSpecialScc | vcc | version | vgpr
  | waitAlu | waitMemDs | dsmemDsmem | execExec
  deriving DecidableEq, Repr, Inhabited

namespace OprType

/-- The upstream enumerator name (`OPR_...`). -/
def name : OprType → String
  | clause => "OPR_CLAUSE" | delay => "OPR_DELAY" | dsmem => "OPR_DSMEM" | exec => "OPR_EXEC"
  | gpumem => "OPR_GPUMEM" | hwreg => "OPR_HWREG" | label => "OPR_LABEL" | pc => "OPR_PC"
  | sdst => "OPR_SDST" | sdstExec => "OPR_SDST_EXEC" | sdstM0 => "OPR_SDST_M0"
  | sendmsg => "OPR_SENDMSG" | sendmsgRtn => "OPR_SENDMSG_RTN" | setVgprMsb => "OPR_SET_VGPR_MSB"
  | sgpr => "OPR_SGPR" | simm16 => "OPR_SIMM16" | simm24 => "OPR_SIMM24"
  | simm32 => "OPR_SIMM32" | simm5 => "OPR_SIMM5" | simm64 => "OPR_SIMM64" | simm8 => "OPR_SIMM8"
  | sleep => "OPR_SLEEP" | smemOffset => "OPR_SMEM_OFFSET" | smemOffsetNok => "OPR_SMEM_OFFSET_NOK"
  | src => "OPR_SRC" | srcNoinline => "OPR_SRC_NOINLINE" | srcSimple => "OPR_SRC_SIMPLE"
  | srcVgpr => "OPR_SRC_VGPR" | srcVgprOrInline => "OPR_SRC_VGPR_OR_INLINE" | sreg => "OPR_SREG"
  | sregM0 => "OPR_SREG_M0" | ssrc => "OPR_SSRC" | ssrcBarrierId => "OPR_SSRC_BARRIER_ID"
  | ssrcLanesel => "OPR_SSRC_LANESEL" | ssrcSpecialScc => "OPR_SSRC_SPECIAL_SCC"
  | vcc => "OPR_VCC" | version => "OPR_VERSION" | vgpr => "OPR_VGPR" | waitAlu => "OPR_WAIT_ALU"
  | waitMemDs => "OPR_WAIT_MEM_DS" | dsmemDsmem => "OPR_DSMEM_DSMEM" | execExec => "OPR_EXEC_EXEC"

/-- Every operand type, in enumerator order. -/
def all : List OprType :=
  [clause, delay, dsmem, exec, gpumem, hwreg, label, pc, sdst, sdstExec, sdstM0, sendmsg,
   sendmsgRtn, setVgprMsb, sgpr, simm16, simm24, simm32, simm5, simm64, simm8, sleep, smemOffset,
   smemOffsetNok, src, srcNoinline, srcSimple, srcVgpr, srcVgprOrInline, sreg, sregM0, ssrc,
   ssrcBarrierId, ssrcLanesel, ssrcSpecialScc, vcc, version, vgpr, waitAlu, waitMemDs, dsmemDsmem,
   execExec]

/-- Parse an upstream enumerator name (the decoder's `OprType` maps by name). -/
def ofName? (n : String) : Option OprType := all.find? (·.name == n)

/-- `is_immediate_type`: the value is the encoding value itself (`OPR_SIMM5`/`OPR_SIMM24` are
not immediates).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_types.h:471-482 @ e74d2436 -/
def isImmediate : OprType → Bool
  | simm8 | simm16 | simm32 | simm64 | label => true
  | _ => false

/-- `is_vgpr_operand_type`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_types.h:457-469 @ e74d2436 -/
def isVgprType : OprType → Bool
  | src | srcNoinline | srcSimple | srcVgpr | srcVgprOrInline | vgpr => true
  | _ => false

/-- `is_vgpr_only_type`: the encoding value always names a VGPR.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:71-73 @ e74d2436 -/
def isVgprOnly : OprType → Bool
  | vgpr | srcVgpr => true
  | _ => false

end OprType

/-- `kM0EncodingValue`: M0 is scalar selector 125 on gfx1250 (124 is NULL).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:69 @ e74d2436 -/
def m0Ev : Nat := Sel.modernM0

/-! ## Operand descriptor -/

/-- An operand after decode (`cdna5::Operand`): the type tag, width, encoding value (a selector,
or an immediate's unsigned 32-bit pattern; a 64-bit literal's low word), the 32-bit literal
widening, the 64-bit literal (`has_literal64_` / `literal64_value_`), the lane inline-float
format, the VGPR-MSB role, the capability flags, the packed 16-bit flags
(`packed_16bit_source_`, `packed_16bit_dst_`) and the byte window.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.h:19-151 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:509-560 @ e74d2436 -/
structure Opnd where
  type : OprType
  size : Nat
  ev : Nat
  widening : Option Literal32Widening := none
  lit64 : Option (BitVec 64) := none
  laneFloat : LaneFloatFormat := .f16
  role : VgprMsbRole := .none
  readsValue : Bool := true
  writable : Bool := true
  fieldless : Bool := false
  packedSrc16 : Bool := false
  packedDst16 : Bool := false
  preserveBytes : Bool := false
  byteMask : BitVec 4 := 0xF
  deriving DecidableEq, Repr

namespace Opnd

/-- A field-bearing operand. -/
def reg (type : OprType) (size ev : Nat) (role : VgprMsbRole := .none)
    (laneFloat : LaneFloatFormat := .f16) : Opnd :=
  { type, size, ev, role, laneFloat }

/-- An immediate (or a 32-bit literal, `OPR_SIMM32`). -/
def imm (type : OprType) (size : Nat) (v : BitVec 32) : Opnd := { type, size, ev := v.toNat }

/-- `Operand(size, OPR_SIMM64, literal64, true)`: the encoding value is the low word.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.cpp:807-813 @ e74d2436 -/
def literal64 (size : Nat) (v : BitVec 64) : Opnd :=
  { type := .simm64, size, ev := (lo32 v).toNat, lit64 := some v }

/-- `simd_vgpr_base_mut`'s role: `None` is taken as `Dst` (GPR indexing only).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:388-395 @ e74d2436 -/
def writeRole (o : Opnd) : VgprMsbRole := if o.role == .none then .dst else o.role

/-- `register_byte_mask` of a write: the byte window when unwritten bytes are preserved. -/
def writeByteMask (o : Opnd) : BitVec 4 := if o.preserveBytes then o.byteMask else 0xF

/-- `is_vgpr()`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.cpp:248,812 @ e74d2436 -/
def isVgpr (o : Opnd) : Bool := !o.fieldless && o.type.isVgprType

end Opnd

/-! ## VGPR selectors and the MSB banks -/

/-- `vgpr_index`: `OPR_VGPR` selectors are the field, other VGPR-only types subtract 256 (in
`uint32_t`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:75-80 @ e74d2436 -/
def vgprIndex (t : OprType) (ev : Nat) : Nat :=
  if t == .vgpr then ev else (BitVec.ofNat 32 ev - 256#32).toNat

/-- `Isa::resolved_vgpr_offset(type, ev)`: the VGPR field an encoding value names, before the
bank and GPR indexing; none for immediates and scalar selectors.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:93-104 @ e74d2436 -/
def staticVgprOffset (t : OprType) (ev : Nat) : Option Nat :=
  if t.isVgprOnly then some (vgprIndex t ev)
  else if t.isImmediate then none
  else if 256 ≤ ev && ev ≤ 511 then some (ev - 256)
  else none

/-- `Wavefront::vgpr_msb_for_role` as a read of MODE.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.h:293-301 @ e74d2436 -/
def vgprMsbForRoleP (role : VgprMsbRole) : Rd Nat := do
  let mode ← getCell .mode
  pure (vgprMsbBank (vgprMsbOfMode mode) role)

/-- `Isa::resolved_vgpr_offset(wf, type, ev, role)`: the field plus `256 * bank`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:106-113 @ e74d2436 -/
def resolvedVgprOffsetP (t : OprType) (ev : Nat) (role : VgprMsbRole) : Rd (Option Nat) :=
  match staticVgprOffset t ev with
  | none => pure none
  | some off => do
    let b ← vgprMsbForRoleP role
    pure (some (off + 256 * b))

/-- `packed_16bit_vgpr_source`: the register field and half shift of a packed 16-bit source.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:28-49 @ e74d2436 -/
def packedSrc (o : Opnd) : Option (Nat × Nat) :=
  if !o.packedSrc16 || o.size != 16 then none
  else
    let base? : Option Nat :=
      if o.type == .vgpr then some 0 else if o.type == .src then some 256 else none
    match base? with
    | none => none
    | some b =>
      if b ≤ o.ev && o.ev - b ≤ 127 then some (o.ev - b, 0)
      else if b ≤ o.ev && o.ev - b ≤ 255 then some (o.ev - b - 128, 16)
      else none

/-- `packed_16bit_vgpr_dst`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:51-63 @ e74d2436 -/
def packedDst (o : Opnd) : Option (Nat × Nat) :=
  if !o.packedDst16 || o.size != 16 || o.type != .vgpr then none
  else if o.ev ≤ 127 then some (o.ev, 0)
  else if o.ev ≤ 255 then some (o.ev - 128, 16)
  else none

/-- `resolved_vgpr_offset_exec`: none for a non-reading operand; a packed source or destination
half's register plus its bank; otherwise `resolvedVgprOffsetP`. (Its fast path for an MSB mode of
0 and a non-16-bit operand returns the same offsets with bank 0.)

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:558-579 @ e74d2436 -/
def resolvedVgprOffsetExecP (o : Opnd) : Rd (Option Nat) :=
  if !o.readsValue then pure none
  else match (packedSrc o).orElse fun _ => packedDst o with
    | some (reg, _) => do
      let b ← vgprMsbForRoleP o.role
      pure (some (reg + 256 * b))
    | none => resolvedVgprOffsetP o.type o.ev o.role

/-- `simd_vgpr_base_exec` (reads, decoded role) and `simd_vgpr_base_mut_exec` (writes, `None`
indexed as `Dst`): the operand's physical VGPR, none for non-VGPR operands.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:381-395 @ e74d2436 -/
def simdVgprBaseP (c : WaveConfig) (o : Opnd) (write : Bool) : Rd (Option Nat) := do
  match ← resolvedVgprOffsetExecP o with
  | none => pure none
  | some off => some <$> applyGprIdxP c off (if write then o.writeRole else o.role)

/-- `RegisterAccess::write_vgpr` with a byte mask: the selected bytes merge into the word
(`set_lane` of a masked region); narrowed by `vgpr_write_mask()`, nothing outside the block.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1950-1953 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:885-897 @ e74d2436 -/
def writeVgprMaskedP (c : WaveConfig) (reg lane : Nat) (v : BitVec 32) (bm : BitVec 4) :
    Rd (List Write) := do
  let wm ← vgprWriteMaskP c
  pure (if wm.getLsbD lane && ownsVgpr c reg 1 then [.bits (.vgpr reg lane) (byteBitMask bm) v]
    else [])

/-! ## Operand backend (`operand_exec.cpp`) -/

/-- `read_immediate64`: `OPR_SIMM32` zero-extends, other immediates sign-extend.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:82-87 @ e74d2436 -/
def readImmediate64 (t : OprType) (ev : Nat) : BitVec 64 :=
  if t == .simm32 then (BitVec.ofNat 32 ev).setWidth 64 else (BitVec.ofNat 32 ev).signExtend 64

/-- `Operand::read_scalar_exec`: inert operands read 0, a 64-bit literal its low word, immediates
their value, everything else (VGPR-typed operands included) the scalar selector (M0 = 125).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:206-224 @ e74d2436 -/
def readScalarExecP (c : WaveConfig) (o : Opnd) : Rd (BitVec 32 × List Write) :=
  if !o.readsValue then pure (0, [])
  else match o.lit64 with
    | some v => pure (lo32 v, [])
    | none =>
      if o.type.isImmediate then pure (BitVec.ofNat 32 o.ev, [])
      else resolveSrcScalarP c o.ev m0Ev

/-- `Operand::read_lane_exec`: a packed half reads the full word of its banked register and
extracts the half; a VGPR reads its banked register; immediates their value (a 64-bit literal its
low word); 16-bit sources resolve inline floats in the lane format.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:226-258 @ e74d2436 -/
def readLaneExecP (c : WaveConfig) (o : Opnd) (lane : Nat) : Rd (BitVec 32 × List Write) :=
  if !o.readsValue then pure (0, [])
  else match packedSrc o with
    | some (reg, shift) => noW do
      let b ← vgprMsbForRoleP o.role
      let voff ← applyGprIdxP c (reg + 256 * b) o.role
      let raw ← readVgprP c voff lane
      pure ((raw >>> shift) &&& 0xFFFF#32)
    | none => do
      match ← resolvedVgprOffsetP o.type o.ev o.role with
      | some off => noW do
        let voff ← applyGprIdxP c off o.role
        readVgprP c voff lane
      | none =>
        if o.type.isImmediate then pure (BitVec.ofNat 32 o.ev, [])
        else if o.size == 16 then resolveSrcScalar16P c o.ev o.laneFloat m0Ev
        else resolveSrcScalarP c o.ev m0Ev

/-- `Operand::write_lane_exec`: a packed half merges `(v & 0xFFFF) << shift` into its banked
register (byte mask 0x3 or 0xC); a VGPR writes its banked register (bank of the decoded role,
GPR indexing with `writeRole`); anything else reports `UnsupportedOperandValue`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:271-300 @ e74d2436 -/
def writeLaneExecP (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 32) : Rd (List Write) :=
  if !o.writable then pure []
  else match packedDst o with
    | some (reg, shift) => do
      let b ← vgprMsbForRoleP o.role
      let voff ← applyGprIdxP c (reg + 256 * b) o.writeRole
      writeVgprMaskedP c voff lane ((v &&& 0xFFFF#32) <<< shift)
        (if shift == 0 then 0x3 else 0xC)
    | none => do
      match ← resolvedVgprOffsetP o.type o.ev o.role with
      | some off => do
        let voff ← applyGprIdxP c off o.writeRole
        writeVgprP c voff lane v
      | none => pure [.error .unsupportedOperandValue]

/-- `Operand::read_lane64_exec`: a VGPR pair from the banked register (pairs continue across a
bank boundary); a widened 32-bit literal, the 64-bit literal, an immediate, or a scalar pair.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:302-329 @ e74d2436 -/
def readLane64ExecP (c : WaveConfig) (o : Opnd) (lane : Nat) : Rd (BitVec 64 × List Write) :=
  if !o.readsValue then pure (0, [])
  else do
    match ← resolvedVgprOffsetP o.type o.ev o.role with
    | some off => noW do
      let voff ← applyGprIdxP c off o.role
      readVgpr64P c voff lane
    | none =>
      match o.widening, o.lit64 with
      | some w, _ => pure (w.widen (BitVec.ofNat 32 o.ev), [])
      | none, some v => pure (v, [])
      | none, none =>
        if o.type.isImmediate then pure (readImmediate64 o.type o.ev, [])
        else resolveSrcScalar64P c o.ev m0Ev

/-- `Operand::write_lane64_exec`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:331-348 @ e74d2436 -/
def writeLane64ExecP (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 64) : Rd (List Write) :=
  if !o.writable then pure []
  else do
    match ← resolvedVgprOffsetP o.type o.ev o.role with
    | some off => do
      let voff ← applyGprIdxP c off o.writeRole
      writeVgpr64P c voff lane v
    | none => pure [.error .unsupportedOperandValue]

/-- `Operand::read_scalar64_exec` (no VGPR path: a VGPR-typed operand resolves as a scalar
selector).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:350-368 @ e74d2436 -/
def readScalar64ExecP (c : WaveConfig) (o : Opnd) : Rd (BitVec 64 × List Write) :=
  if !o.readsValue then pure (0, [])
  else match o.widening, o.lit64 with
    | some w, _ => pure (w.widen (BitVec.ofNat 32 o.ev), [])
    | none, some v => pure (v, [])
    | none, none =>
      if o.type.isImmediate then pure (readImmediate64 o.type o.ev, [])
      else resolveSrcScalar64P c o.ev m0Ev

/-- `Operand::write_scalar_exec`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:260-269 @ e74d2436 -/
def writeScalarExecP (c : WaveConfig) (o : Opnd) (v : BitVec 32) : Rd (List Write) :=
  if !o.writable then pure [] else resolveDstWriteP c o.ev v m0Ev

/-- `Operand::write_scalar64_exec`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand_exec.cpp:370-379 @ e74d2436 -/
def writeScalar64ExecP (c : WaveConfig) (o : Opnd) (v : BitVec 64) : Rd (List Write) :=
  if !o.writable then pure [] else resolveDstWrite64P c o.ev v

/-! ## `RegisterAccess` operand accessors (typed overloads)

`remapped_valu_source` is CDNA1/3/4 and RDNA3.5 only and `read_unowned_word` is 0 outside
RDNA1/2, so on gfx1250 a VGPR operand outside the 1,024-register block reads 0 and its writes are
dropped. -/

/-- `RegisterAccess::read_scalar`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1235-1254 @ e74d2436 -/
def readScalar32P (c : WaveConfig) (o : Opnd) : Rd (BitVec 32 × List Write) :=
  if o.isVgpr then do
    match ← simdVgprBaseP c o false with
    | some b =>
      if !validOperandVgprRange c b 1 then noW (readUnownedWordP c b 0)
      else readScalarExecP c o
    | none => readScalarExecP c o
  else readScalarExecP c o

/-- `RegisterAccess::read_scalar64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1255-1266 @ e74d2436 -/
def readScalar64P (c : WaveConfig) (o : Opnd) : Rd (BitVec 64 × List Write) := do
  match ← simdVgprBaseP c o false with
  | some b =>
    if !validOperandVgprRange c b 2 then noW do
      let l ← readUnownedWordP c b 0
      let h ← readUnownedWordP c (b + 1) 0
      pure (pack h l)
    else readScalar64ExecP c o
  | none => readScalar64ExecP c o

/-- `RegisterAccess::read_lane`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1267-1293 @ e74d2436 -/
def readLane32P (c : WaveConfig) (o : Opnd) (lane : Nat) : Rd (BitVec 32 × List Write) := do
  match ← simdVgprBaseP c o false with
  | some b =>
    if !validOperandVgprRange c b 1 then noW (readUnownedWordP c b lane)
    else readLaneExecP c o lane
  | none => readLaneExecP c o lane

/-- `RegisterAccess::read_lane64`: a pair leaving the block reads 0 in both words.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1329-1341 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2143-2150 @ e74d2436 -/
def readLane64P (c : WaveConfig) (o : Opnd) (lane : Nat) : Rd (BitVec 64 × List Write) := do
  match ← simdVgprBaseP c o false with
  | some b =>
    if !validOperandVgprRange c b 2 then noW do
      let l ← readUnownedWordP c b lane
      let h ← readUnownedWordP c (b + 1) lane
      pure (pack h l)
    else readLane64ExecP c o lane
  | none => readLane64ExecP c o lane

/-- `RegisterAccess::write_scalar`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1385-1399 @ e74d2436 -/
def writeScalar32P (c : WaveConfig) (o : Opnd) (v : BitVec 32) : Rd (List Write) :=
  if o.isVgpr then do
    match ← simdVgprBaseP c o true with
    | some b => if !validOperandVgprRange c b 1 then pure [] else writeScalarExecP c o v
    | none => writeScalarExecP c o v
  else writeScalarExecP c o v

/-- `RegisterAccess::write_scalar64`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1400-1407 @ e74d2436 -/
def writeScalar64P (c : WaveConfig) (o : Opnd) (v : BitVec 64) : Rd (List Write) := do
  match ← simdVgprBaseP c o true with
  | some b => if !validOperandVgprRange c b 2 then pure [] else writeScalar64ExecP c o v
  | none => writeScalar64ExecP c o v

/-- `RegisterAccess::write_lane_masked`: the value is placed as given (no half shift) under the
byte mask.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1469-1485 @ e74d2436 -/
def writeLaneMaskedP (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 32) (bm : BitVec 4) :
    Rd (List Write) := do
  match ← simdVgprBaseP c o true with
  | none => pure []
  | some b =>
    if !validOperandVgprRange c b 1 then pure [] else writeVgprMaskedP c b lane v bm

/-- `RegisterAccess::write_lane`: byte-window destinations go to `write_lane_masked`; a VGPR
destination outside the block or outside `vgpr_write_mask()` is dropped; otherwise the backend.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1425-1442 @ e74d2436 -/
def writeLane32P (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 32) : Rd (List Write) :=
  let bm := o.writeByteMask
  if bm != 0xF then writeLaneMaskedP c o lane v bm
  else do
    match ← simdVgprBaseP c o true with
    | some b =>
      if !validOperandVgprRange c b 1 then pure []
      else do
        let wm ← vgprWriteMaskP c
        if !wm.getLsbD lane then pure [] else writeLaneExecP c o lane v
    | none => writeLaneExecP c o lane v

/-- `RegisterAccess::write_lane64`: a pair leaving the block is dropped entirely.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:1487-1497 @ e74d2436 -/
def writeLane64P (c : WaveConfig) (o : Opnd) (lane : Nat) (v : BitVec 64) : Rd (List Write) := do
  match ← simdVgprBaseP c o true with
  | some b =>
    if !validOperandVgprRange c b 2 then pure []
    else do
      let wm ← vgprWriteMaskP c
      if !wm.getLsbD lane then pure [] else writeLane64ExecP c o lane v
  | none => writeLane64ExecP c o lane v

/-! ## Wave32 lane loops -/

/-- `write_lane` for every lane `< c.lanes` set in `lanes`, in lane order. -/
def writeLanesAux (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 32) :
    List Nat → Rd (List Write)
  | [] => pure []
  | l :: ls => do
    let w ← if lanes.getLsbD l then writeLane32P c o l (vals l) else pure []
    let ws ← writeLanesAux c o lanes vals ls
    pure (w ++ ws)

/-- The publication loop of `write_vector32_result` (`lane < wf_size()`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:365-410 @ e74d2436 -/
def writeLanes32P (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) (vals : Nat → BitVec 32) :
    Rd (List Write) :=
  writeLanesAux c o lanes vals (List.range c.lanes)

/-- `read_lane` for every lane of `ls` in `lanes`; every other lane reads as 0. -/
def readLanesAux (c : WaveConfig) (o : Opnd) (lanes : BitVec 64) :
    List Nat → Rd ((Nat → BitVec 32) × List Write)
  | [] => pure (fun _ => 0, [])
  | l :: ls => do
    let r ← if lanes.getLsbD l then readLane32P c o l else pure (0, [])
    let rs ← readLanesAux c o lanes ls
    pure (fun k => if k = l then r.1 else rs.1 k, r.2 ++ rs.2)

/-- `VectorInput32` on a wave of `c.lanes` lanes: an empty mask reads nothing; otherwise every
lane of the mask reads the operand with `read_lane`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:131-191 @ e74d2436 -/
def vectorInput32P (c : WaveConfig) (o : Opnd) (exec : BitVec 64) :
    Rd ((Nat → BitVec 32) × List Write) :=
  if exec == 0 then pure (fun _ => 0, []) else readLanesAux c o exec (List.range c.lanes)

/-- `read_wave_mask_scalar`: wave32 reads one SGPR, wave64 a pair.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:117-122 @ e74d2436 -/
def readWaveMaskScalarP (c : WaveConfig) (o : Opnd) : Rd (BitVec 64 × List Write) :=
  match c.waveSize with
  | .w32 => (fun r => (r.1.setWidth 64, r.2)) <$> readScalar32P c o
  | .w64 => readScalar64P c o

/-- `write_explicit_lane_mask`: wave32 writes one SGPR, wave64 a pair.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/simd_glue.h:90-97,112-115 @ e74d2436 -/
def writeWaveMaskScalarP (c : WaveConfig) (o : Opnd) (mask : BitVec 64) : Rd (List Write) :=
  match c.waveSize with
  | .w32 => writeScalar32P c o (lo32 mask)
  | .w64 => writeScalar64P c o mask

/-! ## Instruction guards -/

/-- The TTMP SCC guard of `execute_instruction_locked` on cdna5 operands: a SALU instruction
whose first destination is a TTMP selector (108-123) of a scalar type keeps SCC when the shader
may not write TTMPs. (`discards_valu_result` is false on gfx1250.)

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/compute_unit.h:1692-1701 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/wavefront.cpp:197-213 @ e74d2436 -/
def preserveSccP (isSalu : Bool) (dsts : List Opnd) : Rd Bool :=
  match dsts with
  | [] => pure false
  | d :: _ =>
    if !isSalu then pure false
    else do
      let canWrite ← shaderCanWriteTtmpP
      pure (!canWrite && Sel.ttmpFirst ≤ d.ev && d.ev ≤ Sel.ttmpLast && !d.fieldless &&
        !d.type.isVgprOnly && !d.type.isImmediate)

/-! ## VOPD operands -/

/-- The VOPDXY fields (`Vopd::Vopd`, `Format::VopdXy`): the two opcodes, the four source fields,
the two destinations (`vdsty` takes the complement of `vdstx`'s low bit) and the literal flag.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:298-316 @ e74d2436 -/
structure VopdXy where
  opx : Nat
  opy : Nat
  srcx0 : Nat
  vsrcx1 : Nat
  srcy0 : Nat
  vsrcy1 : Nat
  vdstx : Nat
  vdsty : Nat
  literal : Option (BitVec 32)
  deriving DecidableEq, Repr

/-- `kVopdFmaakF32`, `kVopdFmamkF32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd_exec.cpp:24-25 @ e74d2436 -/
def vopdFmaak : Nat := 1
def vopdFmamk : Nat := 2

/-- Decode the VOPDXY fields of words 0-2 (the VOPD3 format, `w0[31:24] = 0xCF`, is not
handled here).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:298-316 @ e74d2436 -/
def VopdXy.ofWords (w0 w1 w2 : BitVec 32) : VopdXy :=
  let f (w : BitVec 32) (sh bits : Nat) : Nat := (w.toNat >>> sh) % 2 ^ bits
  let opx := f w0 22 4
  let opy := f w0 17 5
  let srcx0 := f w0 0 9
  let srcy0 := f w1 0 9
  let vdstx := f w1 24 8
  let lit := srcx0 == 255 || srcy0 == 255 || opx == vopdFmaak || opx == vopdFmamk ||
    opy == vopdFmaak || opy == vopdFmamk
  { opx, opy, srcx0, vsrcx1 := f w0 9 8, srcy0, vsrcy1 := f w1 9 8, vdstx,
    vdsty := f w1 17 7 * 2 + (1 - vdstx % 2), literal := if lit then some w2 else none }

/-- `make_src0` (VOPDXY): the literal when the selector is 255 and the instruction has one,
otherwise an `OPR_SRC` selector.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:55-60 @ e74d2436 -/
def vopdSrc0 (lit : Option (BitVec 32)) (sel : Nat) (role : VgprMsbRole) : Opnd :=
  match lit with
  | some l => if sel == 255 then { Opnd.imm .simm32 32 l with role } else Opnd.reg .src 32 sel role
  | none => Opnd.reg .src 32 sel role

/-- The operands of a 32-bit VOPDXY slot pair: `(dst, src0, src1)` of X and of Y with their
VGPR-MSB roles (destinations `Dst`, `src0` `Src0`, `vsrc1` `Src1`, or `Src2` for FMAMK).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:317-337 @ e74d2436 -/
def VopdXy.operands (v : VopdXy) : (Opnd × Opnd × Opnd) × (Opnd × Opnd × Opnd) :=
  let src1Role (op : Nat) : VgprMsbRole := if op == vopdFmamk then .src2 else .src1
  ((Opnd.reg .vgpr 32 v.vdstx .dst, vopdSrc0 v.literal v.srcx0 .src0,
      Opnd.reg .vgpr 32 v.vsrcx1 (src1Role v.opx)),
   (Opnd.reg .vgpr 32 v.vdsty .dst, vopdSrc0 v.literal v.srcy0 .src0,
      Opnd.reg .vgpr 32 v.vsrcy1 (src1Role v.opy)))

/-! ## Full-state accessors -/

section Full

variable {c : WaveConfig}

/-- `RegisterAccess(wf).read_scalar(op)`. -/
def readScalar32 (s : WaveState c) (o : Opnd) : BitVec 32 × WaveState c :=
  runRead s (readScalar32P c o)

/-- `RegisterAccess(wf).read_lane(op, lane)`. -/
def readLane32 (s : WaveState c) (o : Opnd) (lane : Nat) : BitVec 32 × WaveState c :=
  runRead s (readLane32P c o lane)

/-- `RegisterAccess(wf).read_lane64(op, lane)`. -/
def readLane64 (s : WaveState c) (o : Opnd) (lane : Nat) : BitVec 64 × WaveState c :=
  runRead s (readLane64P c o lane)

/-- `RegisterAccess(wf).write_lane(op, lane, v)`. -/
def writeLane32 (s : WaveState c) (o : Opnd) (lane : Nat) (v : BitVec 32) : WaveState c :=
  exec (writeLane32P c o lane v) s

/-- `RegisterAccess(wf).write_lane64(op, lane, v)`. -/
def writeLane64 (s : WaveState c) (o : Opnd) (lane : Nat) (v : BitVec 64) : WaveState c :=
  exec (writeLane64P c o lane v) s

/-- `RegisterAccess(wf).write_scalar(op, v)`. -/
def writeScalar32 (s : WaveState c) (o : Opnd) (v : BitVec 32) : WaveState c :=
  exec (writeScalar32P c o v) s

end Full

end RjIsa.Operand.Cdna5
