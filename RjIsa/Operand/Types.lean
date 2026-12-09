-- SPDX-License-Identifier: MIT
import RjIsa.State.Access

/-!
# Operand descriptors (gfx950, rocjitsu `cdna4`)

An instruction operand as rocjitsu's cdna4 `Operand` holds it once decoding has finished: the
operand type tag of the amdisa operand table, the width, the encoding value (the raw selector
field with the decoder's AccVGPR offset added, or the literal payload), the decoder-assigned
lane inline-float format, GPR-index role and byte window, and the construction-time capability
flags. This layer works over raw selector values: a decoder hands in the field values and the
literal word, and the constructors below apply exactly the adjustments the generated cdna4
decoder applies (`acc` offsets, literal substitution and widening).

An operand may carry a read delegate (`Opnd.delegate`): the staged lane values a DPP/SDWA
modifier path binds for its sources (unit U-DPPSDWA, `RjIsa.Glue.DppSdwa`). Not modelled here:
the analysis-only `literal16_display` text, and gfx12.5 64-bit literals (cdna4 has none).
-/

namespace RjIsa.Operand

/-- The cdna4 operand type tag (`cdna4::OperandType`); `forms.jsonl` lists it per operand.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_types.h:13-49 @ e74d2436 -/
inductive OprType where
  | accvgpr | dsmem | flatScratch | gpumem | hwreg | label | pc | sdst | sdstExec | sdstM0
  | sendmsg | simm16 | simm32 | simm4 | simm8 | smemOffset | src | srcAccvgpr | srcNolds
  | srcNolit | srcSimple | srcVgpr | srcVgprOrAccvgpr | srcVgprOrAccvgprOrConst | sreg
  | sregNovcc | ssrc | ssrcLanesel | ssrcNolit | ssrcSpecialScc | vcc | vgpr | vgprOrAccvgpr
  | vgprOrLds | waitcnt
  deriving DecidableEq, Repr, Inhabited

namespace OprType

/-- The upstream enumerator name (`OPR_...`), as in `forms.jsonl`. -/
def name : OprType → String
  | accvgpr => "OPR_ACCVGPR" | dsmem => "OPR_DSMEM" | flatScratch => "OPR_FLAT_SCRATCH"
  | gpumem => "OPR_GPUMEM" | hwreg => "OPR_HWREG" | label => "OPR_LABEL" | pc => "OPR_PC"
  | sdst => "OPR_SDST" | sdstExec => "OPR_SDST_EXEC" | sdstM0 => "OPR_SDST_M0"
  | sendmsg => "OPR_SENDMSG" | simm16 => "OPR_SIMM16" | simm32 => "OPR_SIMM32"
  | simm4 => "OPR_SIMM4" | simm8 => "OPR_SIMM8" | smemOffset => "OPR_SMEM_OFFSET"
  | src => "OPR_SRC" | srcAccvgpr => "OPR_SRC_ACCVGPR" | srcNolds => "OPR_SRC_NOLDS"
  | srcNolit => "OPR_SRC_NOLIT" | srcSimple => "OPR_SRC_SIMPLE" | srcVgpr => "OPR_SRC_VGPR"
  | srcVgprOrAccvgpr => "OPR_SRC_VGPR_OR_ACCVGPR"
  | srcVgprOrAccvgprOrConst => "OPR_SRC_VGPR_OR_ACCVGPR_OR_CONST"
  | sreg => "OPR_SREG" | sregNovcc => "OPR_SREG_NOVCC" | ssrc => "OPR_SSRC"
  | ssrcLanesel => "OPR_SSRC_LANESEL" | ssrcNolit => "OPR_SSRC_NOLIT"
  | ssrcSpecialScc => "OPR_SSRC_SPECIAL_SCC" | vcc => "OPR_VCC" | vgpr => "OPR_VGPR"
  | vgprOrAccvgpr => "OPR_VGPR_OR_ACCVGPR" | vgprOrLds => "OPR_VGPR_OR_LDS" | waitcnt => "OPR_WAITCNT"

/-- Every operand type, in enumerator order. -/
def all : List OprType :=
  [accvgpr, dsmem, flatScratch, gpumem, hwreg, label, pc, sdst, sdstExec, sdstM0, sendmsg, simm16,
   simm32, simm4, simm8, smemOffset, src, srcAccvgpr, srcNolds, srcNolit, srcSimple, srcVgpr,
   srcVgprOrAccvgpr, srcVgprOrAccvgprOrConst, sreg, sregNovcc, ssrc, ssrcLanesel, ssrcNolit,
   ssrcSpecialScc, vcc, vgpr, vgprOrAccvgpr, vgprOrLds, waitcnt]

/-- Parse an upstream enumerator name. -/
def ofName? (n : String) : Option OprType := all.find? (·.name == n)

/-- `is_immediate_type`: the value is the encoding value itself.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_types.h:466-478 @ e74d2436 -/
def isImmediate : OprType → Bool
  | simm4 | simm8 | simm16 | simm32 | label | waitcnt => true
  | _ => false

/-- `is_vgpr_operand_type`: the type admits VGPR selectors (the `is_vgpr()` capability flag).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_types.h:446-464 @ e74d2436 -/
def isVgprType : OprType → Bool
  | accvgpr | src | srcAccvgpr | srcNolds | srcNolit | srcSimple | srcVgpr | srcVgprOrAccvgpr
  | srcVgprOrAccvgprOrConst | vgpr | vgprOrAccvgpr | vgprOrLds => true
  | _ => false

/-- `is_vgpr_only_type`: the encoding value always names a VGPR or AccVGPR.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:27-32 @ e74d2436 -/
def isVgprOnly : OprType → Bool
  | vgpr | vgprOrAccvgpr | vgprOrLds | srcVgpr | accvgpr | srcAccvgpr | srcVgprOrAccvgpr => true
  | _ => false

end OprType

/-! ## Selector landmarks -/

namespace Sel

/-- Scalar-selector landmarks shared by every AMDGPU ISA.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_selectors.h:18-33 @ e74d2436 -/
def sgprLast : Nat := 105
def flatScratchLo : Nat := 102
def flatScratchHi : Nat := 103
def vccLo : Nat := 106
def vccHi : Nat := 107
def ttmpFirst : Nat := 108
def ttmpLast : Nat := 123
def ttmpCount : Nat := 16
def legacyM0 : Nat := 124
def modernNull : Nat := 124
def modernM0 : Nat := 125
def gfx10Null : Nat := 125
def execLo : Nat := 126
def execHi : Nat := 127
def flatScratchBaseLo : Nat := 230
def flatScratchBaseHi : Nat := 231
/-- The literal selector; the decoder replaces such an operand by an `OPR_SIMM32` literal. -/
def literal : Nat := 255
/-- First VGPR selector of a 9-bit source field. -/
def vgprFirst : Nat := 256

/-- The M0 encoding value the cdna4 operand backend passes to the shared resolvers
(`kM0EncodingValue`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand_exec.cpp:25 @ e74d2436 -/
def cdna4M0 : Nat := 124

end Sel

/-- `scalar_selector_is_null`: the NULL scalar selector of the family (none on CDNA1-4).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_selectors.h:35-53 @ e74d2436 -/
def scalarSelectorIsNull (f : IsaFamily) (sel : Nat) : Bool :=
  match f with
  | .rdna1 | .rdna2 => sel == Sel.gfx10Null
  | .rdna3 | .rdna3_5 | .rdna4 | .cdna5 => sel == Sel.modernNull
  | _ => false

/-- `scalar_m0_selector`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_selectors.h:55-57 @ e74d2436 -/
def scalarM0Selector (f : IsaFamily) : Nat :=
  if scalarSelectorIsNull f Sel.modernNull then Sel.modernM0 else Sel.legacyM0

/-- `is_src_scalar_register_pair`: the selector names the low word of a 64-bit register pair.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/scalar_operand_selectors.h:111-116 @ e74d2436 -/
def isSrcScalarRegisterPair (ev : Nat) : Bool :=
  ev ≤ Sel.vccLo || (Sel.ttmpFirst ≤ ev && ev < Sel.ttmpLast) || ev == Sel.execLo ||
    ev == Sel.flatScratchBaseLo

/-! ## Operand descriptor -/

/-- Format of floating inline selectors in 16-bit lane reads (`LaneInlineFloatFormat`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:266 @ e74d2436 -/
inductive LaneFloatFormat where
  | f16 | f32 | bf16
  deriving DecidableEq, Repr, Inhabited

/-- How a 32-bit literal widens to a 64-bit (or 128-bit packed) source (`Literal32Widening`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.h:21 @ e74d2436 -/
inductive Literal32Widening where
  | zeroExtend | signExtend | replicate32 | f64HighBits
  deriving DecidableEq, Repr, Inhabited

/-- `widened_literal32_value`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.cpp:276-289 @ e74d2436 -/
def Literal32Widening.widen : Literal32Widening → BitVec 32 → BitVec 64
  | .zeroExtend, v => v.setWidth 64
  | .signExtend, v => v.signExtend 64
  | .replicate32, v => pack v v
  | .f64HighBits, v => pack v 0

/-- An operand after decode (`cdna4::Operand`).

* `ev` is `encoding_value_`: a selector (with the decoder's AccVGPR offset added), or for an
  immediate the value as its unsigned 32-bit pattern;
* `widening` is `literal32_widening_` (set only on 64- and 128-bit literal sources);
* `readsValue`, `writable`, `fieldless` are the construction-time capability flags; every cdna4
  fieldless operand (implicit VCC, EXEC, SCC, M0, PC, memory) is inert;
* `preserveBytes`/`byteMask` are `preserve_unwritten_bytes_`/`register_byte_mask_` (on cdna4:
  op_sel VOP3 destinations that keep the unwritten half, VOP3P mix sources and sub-dword store data;
  no SDWA operand sets them);
* `delegate` is the read delegate a DPP/SDWA modifier path binds (`ScopedOperandDelegate` to a
  `StagedOperand`): the staged value of each lane (low word in bits 31:0, high word in bits
  63:32; lanes past the array read 0). Decoded operands have none.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.h:19-140 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:509-560 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:815-851 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/dpp_sdwa_ops.h:35-116 @ e74d2436 -/
structure Opnd where
  type : OprType
  size : Nat
  ev : Nat
  widening : Option Literal32Widening := none
  laneFloat : LaneFloatFormat := .f16
  role : VgprMsbRole := .none
  readsValue : Bool := true
  writable : Bool := true
  fieldless : Bool := false
  preserveBytes : Bool := false
  byteMask : BitVec 4 := 0xF
  vopdSource : Bool := false
  delegate : Option (Array (BitVec 64)) := none
  deriving DecidableEq, Repr

namespace Opnd

/-- A field-bearing operand. -/
def reg (type : OprType) (size ev : Nat) (role : VgprMsbRole := .none)
    (laneFloat : LaneFloatFormat := .f16) : Opnd :=
  { type, size, ev, role, laneFloat }

/-- A fieldless operand with the inert capability triple every cdna4 decoder applies
(`apply_fieldless_caps(false, false, false)`): reads give 0, writes do nothing.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:316-329 @ e74d2436 -/
def inert (type : OprType) (size : Nat) (ev : Nat := 0) : Opnd :=
  { type, size, ev, readsValue := false, writable := false, fieldless := true }

/-- An immediate field (`OPR_SIMM*`, `OPR_LABEL`, `OPR_WAITCNT`) holding `v`. -/
def imm (type : OprType) (size : Nat) (v : BitVec 32) : Opnd := { type, size, ev := v.toNat }

/-- The role a write resolves GPR indexing with: `Dst` when the operand has none.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/isa_operand_simd_inl.h:43-46 @ e74d2436 -/
def writeRole (o : Opnd) : VgprMsbRole := if o.role == .none then .dst else o.role

/-- `operand_write_byte_mask`: the bytes a lane write stores.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/vm/amdgpu/register_access.h:2238-2241 @ e74d2436 -/
def writeByteMask (o : Opnd) : BitVec 4 := if o.preserveBytes then o.byteMask else 0xF

/-- `vgpr_count`: consecutive VGPRs the operand spans.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:383-385 @ e74d2436 -/
def vgprCount (o : Opnd) : Nat := max 1 ((o.size + 31) / 32)

end Opnd

/-! ## Decoder adjustments of raw fields -/

/-- `OPR_VGPR_OR_ACCVGPR` field with the `acc` (or `acc_cd`) bit: AccVGPR selectors start at 512.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/ds.cpp:21-25 @ e74d2436 -/
def encVgprOrAcc (field : Nat) (acc : Bool) : Nat := field + if acc then 512 else 0

/-- `OPR_ACCVGPR` destination of `V_ACCVGPR_MOV/WRITE`: always the AccVGPR range.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3.cpp:2300-2301 @ e74d2436 -/
def encAccvgpr (field : Nat) : Nat := field + 512

/-- `OPR_SRC_ACCVGPR` source of `V_ACCVGPR_MOV/READ`: a VGPR-range field moves to 768.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3.cpp:2302-2306 @ e74d2436 -/
def encSrcAccvgpr (field : Nat) : Nat := if 256 ≤ field then field + 512 else field

/-- MFMA `src0`/`src1` (`OPR_SRC_VGPR_OR_ACCVGPR`) with the per-source `acc` bit.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p.cpp:1223-1230 @ e74d2436 -/
def encSrcVgprOrAcc (field : Nat) (acc : Bool) : Nat := field + if acc then 512 else 0

/-- `mfma_src2_encoding`: a VGPR `src2` moves to the AccVGPR range under `acc_cd`; constants stay.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p.cpp:35-43 @ e74d2436 -/
def encMfmaSrc2 (field : Nat) (accCd : Bool) : Nat :=
  field + if accCd && 256 ≤ field && field ≤ 511 then 512 else 0

/-- `_SIMM32_LITERAL_WIDENING`: the widening policy of a 32-bit literal for a source of the given
width and amdisa data format (`none`: the plain `OPR_SIMM32` operand, read zero-extended).

Upstream: emulation/rocjitsu/lib/python/amdisa/codegen/_generator.py:104-134 @ e74d2436 -/
def literal32Widening (size : Nat) (fmt : String) : Option Literal32Widening :=
  if size == 64 then
    if fmt == "FMT_NUM_PK2_F32" || fmt == "FMT_NUM_PK2_U32" then some .replicate32
    else if fmt == "FMT_NUM_I64" then some .signExtend
    else if fmt == "FMT_NUM_F64" then some .f64HighBits
    else if ["FMT_NUM_B32", "FMT_NUM_B64", "FMT_NUM_BF16", "FMT_NUM_BF8", "FMT_NUM_F16",
        "FMT_NUM_F32", "FMT_NUM_FP8", "FMT_NUM_I8", "FMT_NUM_M64", "FMT_NUM_PK16_U4",
        "FMT_NUM_PK2_B32", "FMT_NUM_PK4_BF16", "FMT_NUM_PK4_F16", "FMT_NUM_PK8_BF8",
        "FMT_NUM_PK8_FP8", "FMT_NUM_PK8_I8", "FMT_NUM_U64", "FMT_WMMA_AB_16X16_BF8",
        "FMT_WMMA_AB_16X16_FP8", "FMT_WMMA_AB_16X16_IU8", "FMT_WMMA_AB_16X32_IU4",
        "FMT_WMMA_AB_16X4_F32", "FMT_WMMA_AB_IU4", "FMT_WMMA_INDEX_SET2"].contains fmt then
      some .zeroExtend
    else none
  else if size == 128 && fmt == "FMT_NUM_PK2_F64" then some .f64HighBits
  else none

/-- The operand the decoder substitutes for a source whose selector is the literal (255): an
`OPR_SIMM32` operand carrying the literal word, masked to 16 bits for a 16-bit operand (except
`S_CVT_HI_F32_F16`, which reads the high half), with the widening policy of an input operand.

Upstream: emulation/rocjitsu/lib/python/amdisa/codegen/_generator.py:1816-1891 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.cpp:270-274 @ e74d2436 -/
def Opnd.literal32 (size : Nat) (fmt : String) (lit : BitVec 32) (isInput : Bool := true)
    (readsHighHalf : Bool := false) : Opnd :=
  let payload := if size == 16 && !readsHighHalf then lit &&& 0xFFFF#32 else lit
  { type := .simm32, size, ev := payload.toNat,
    widening := if isInput then literal32Widening size fmt else none }

/-! ## Decode-time selector validity -/

/-- Whether the cdna4 operand constructor accepts the encoding value; otherwise it defers an
encoding error and decoding the instruction fails (`validate_encoding`). Types without a range
check accept every value.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.cpp:31-251 @ e74d2436 -/
def selectorValid (t : OprType) (ev : Nat) : Bool :=
  let srcRanges (lit : Bool) : Bool :=
    ev ≤ 124 || (126 ≤ ev && ev ≤ 208) || (235 ≤ ev && ev ≤ 248) || (251 ≤ ev && ev ≤ 253) ||
      (if lit then 255 ≤ ev && ev ≤ 511 else 256 ≤ ev && ev ≤ 511)
  match t with
  | .accvgpr => 512 ≤ ev && ev ≤ 767
  | .dsmem | .flatScratch | .gpumem | .pc | .vcc => ev == 0
  | .sdst => ev ≤ 124 || (126 ≤ ev && ev ≤ 127)
  | .sdstExec => 126 ≤ ev && ev ≤ 127
  | .sdstM0 => ev == 124
  | .smemOffset => ev ≤ 124
  | .src | .srcNolds => srcRanges true
  | .srcNolit | .srcSimple => srcRanges false
  | .srcVgpr => 256 ≤ ev && ev ≤ 511
  | .sreg => ev ≤ 123
  | .sregNovcc => ev ≤ 105 || (108 ≤ ev && ev ≤ 123)
  | .ssrc => ev ≤ 124 || (126 ≤ ev && ev ≤ 208) || (235 ≤ ev && ev ≤ 248) ||
      (251 ≤ ev && ev ≤ 253) || ev == 255
  | .ssrcLanesel => ev ≤ 124 || (128 ≤ ev && ev ≤ 192)
  | .ssrcNolit => ev ≤ 124 || (126 ≤ ev && ev ≤ 208) || (235 ≤ ev && ev ≤ 248) ||
      (251 ≤ ev && ev ≤ 253)
  | .ssrcSpecialScc => ev == 253
  | .vgpr => ev ≤ 255
  | .vgprOrLds => 256 ≤ ev && ev ≤ 511
  | _ => true

/-! ## Register identity -/

/-- `decoded_vgpr`: the unified VGPR (AccVGPR `n` is 256 + n) and width the decoder records for a
VGPR-valued encoding value; `none` for other values, immediates and fieldless operands.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.cpp:31-251 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:375-380,535-539 @ e74d2436 -/
def Opnd.decodedVgpr (o : Opnd) : Option (Nat × Nat) :=
  let ev := o.ev
  let idx : Option Nat :=
    match o.type with
    | .accvgpr => if 512 ≤ ev && ev ≤ 767 then some (ev - 512 + 256) else none
    | .src | .srcNolds | .srcNolit | .srcSimple | .srcVgpr | .vgprOrLds =>
      if 256 ≤ ev && ev ≤ 511 then some (ev - 256) else none
    | .srcAccvgpr => if 768 ≤ ev && ev ≤ 1023 then some (ev - 768 + 256) else none
    | .srcVgprOrAccvgpr | .srcVgprOrAccvgprOrConst =>
      if 256 ≤ ev && ev ≤ 511 then some (ev - 256)
      else if 768 ≤ ev && ev ≤ 1023 then some (ev - 768 + 256) else none
    | .vgpr => if ev ≤ 255 then some ev else none
    | .vgprOrAccvgpr =>
      if ev ≤ 255 then some ev else if 512 ≤ ev && ev ≤ 767 then some (ev - 512 + 256) else none
    | _ => none
  if o.fieldless then none else idx.map fun i => (i, max 1 (o.size / 32))

/-- Register classes of analysis references (`RegClass`, the subset cdna4 operands produce). -/
inductive RegClass where
  | sgpr | vgpr | accVgpr | ttmp | exec | vcc | scc | m0 | pc
  deriving DecidableEq, Repr

/-- An analysis register reference: class, index within the class, width in dwords. -/
structure RegRef where
  cls : RegClass
  index : Nat
  width : Nat
  deriving DecidableEq, Repr

/-- `Operand::to_register_ref` (cdna4): the register an operand denotes for liveness, from the
generated selector ranges of its type. Fieldless and zero-width operands denote none.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.cpp:1303-1709 @ e74d2436 -/
def Opnd.toRegisterRef (o : Opnd) : Option RegRef :=
  if o.size == 0 || o.fieldless then none else
  let w := if o.size > 32 then o.size / 32 else 1
  let ev := o.ev
  let sgpr (lo hi : Nat) : Option RegRef :=
    if lo ≤ ev && ev ≤ hi then some ⟨.sgpr, ev - lo, w⟩ else none
  let ttmp : Option RegRef := if 108 ≤ ev && ev ≤ 123 then some ⟨.ttmp, ev - 108, w⟩ else none
  let exec : Option RegRef :=
    if ev == 126 then some ⟨.exec, 0, w⟩ else if ev == 127 then some ⟨.exec, 1, w⟩ else none
  let vgpr (lo hi : Nat) : Option RegRef :=
    if lo ≤ ev && ev ≤ hi then some ⟨.vgpr, ev - lo, w⟩ else none
  let acc (lo hi : Nat) : Option RegRef :=
    if lo ≤ ev && ev ≤ hi then some ⟨.accVgpr, ev - lo, w⟩ else none
  match o.type with
  | .accvgpr => acc 512 767
  | .sdst | .ssrc | .ssrcNolit => sgpr 0 101 <|> ttmp <|> exec
  | .sdstExec => exec
  | .smemOffset | .sreg | .sregNovcc | .ssrcLanesel => sgpr 0 101 <|> ttmp
  | .src | .srcNolds | .srcNolit | .srcSimple => sgpr 0 101 <|> ttmp <|> exec <|> vgpr 256 511
  | .srcAccvgpr => acc 768 1023
  | .srcVgpr | .vgprOrLds => vgpr 256 511
  | .srcVgprOrAccvgpr | .srcVgprOrAccvgprOrConst => vgpr 256 511 <|> acc 768 1023
  | .vgpr => vgpr 0 255
  | .vgprOrAccvgpr => vgpr 0 255 <|> acc 512 767
  | _ => none

/-- `Operand::to_special_reg_class` (cdna4).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.cpp:1711-1727 @ e74d2436 -/
def Opnd.toSpecialRegClass (o : Opnd) : Option RegClass :=
  match o.type with
  | .pc => some .pc
  | .sdstExec => some .exec
  | .sdstM0 => some .m0
  | .ssrcSpecialScc => some .scc
  | .vcc => some .vcc
  | _ => none

end RjIsa.Operand
