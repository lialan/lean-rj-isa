-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Types
import RjIsa.Decode.Gen.Cdna5Oprs

/-!
# gfx1250 decoder data types

The generated cdna5 tables (`RjIsa/Decode/Gen/Cdna5*.lean`, written by
`tools/amdisa_lean/emit_cdna5.py`) are values of these types; `RjIsa.Decode.Cdna5.Eval`
interprets them. They follow the cdna4 types (`RjIsa.Decode`), with what rocjitsu's generated
cdna5 sources add: the `Operand` constructors for packed 16-bit VGPR halves, 64-bit literals and
16-bit literal display values; the wave-mask, target-feature and true16 byte-mask setters; DPP8;
the literal-support and source-count arguments of `validate_encoding`; the encoding-class
mnemonic decorations and GFX12 cache-policy kinds; and the two hand-ported decoders (VOPD and the
4-word WMMA-scale pair, `RjIsa/Decode/Cdna5/{Vopd,Wmma}.lean`).

The operand roles, lane formats, literal widenings, operand errors, selector validation and
layouts are the shared `RjIsa.Decode` types.
-/

namespace RjIsa.Decode.Cdna5

/-- The cdna5 encoding classes (rocjitsu `generated/cdna5/encodings.h`) and VOPD/VOPD3
(`generated/cdna5/vopd.h`). -/
inductive Fam where
  | sop1 | sopc | sopp | sopk | sop2 | smem | vop1 | vopc | vop2 | vop3p | vop3 | vds | vbuffer
  | vimage | vflat | vscratch | vglobal | vop3sdst | vopd
  deriving DecidableEq, Repr, Inhabited

/-- Integer expressions over the instruction window, as `RjIsa.Decode.E` (C++ arithmetic on
`Int`, comparisons and logical operators yield 0 or 1). -/
inductive E where
  /-- A constant. -/
  | c (v : Int)
  /-- The unsigned bit field at `off` of width `w`. -/
  | f (off w : Nat)
  | add (a b : E)
  | sub (a b : E)
  | mul (a b : E)
  /-- `%` by a positive power of two (the emitter checks the divisor); `Int.emod`. -/
  | mod (a b : E)
  | band (a b : E)
  | bor (a b : E)
  | bxor (a b : E)
  | shl (a b : E)
  | shr (a b : E)
  | eq (a b : E)
  | ne (a b : E)
  | lt (a b : E)
  | le (a b : E)
  | land (a b : E)
  | lor (a b : E)
  | not (a : E)
  | ite (c a b : E)
  /-- `static_cast<int>` of a 32-bit value. -/
  | s32 (a : E)
  /-- `static_cast<uint32_t>`. -/
  | u32 (a : E)
  /-- `static_cast<uint16_t>`. -/
  | u16 (a : E)
  /-- `static_cast<uint64_t>`. -/
  | u64 (a : E)
  /-- Membership in a union of closed intervals. -/
  | inR (a : E) (rs : List (Nat × Nat))
  /-- `amdgpu::dpp::dpp_ctrl_is_valid(a, wave, bcast, xmask)`. -/
  | dppValid (a : E) (wave bcast xmask : Bool)
  /-- `amdgpu::dpp::is_src_dpp8(a)`. -/
  | isDpp8 (a : E)
  /-- `cdna5_matrix_fmt_operand_size_bits(fmt, dim, k)` (generated `vop3p.cpp`). -/
  | matBits (fmt : E) (dim k : Nat)
  deriving Inhabited

/-- An operand type that may depend on instruction bits (`cond ? A : B`). -/
inductive TE where
  | t (ty : OprType)
  | ite (c : E) (a b : OprType)
  deriving Inhabited

/-- An operand constructor call (generated `operand.cpp`). -/
inductive OC where
  /-- `Operand(size_bits, type, encoding_value, packed_16bit_source, packed_16bit_dst)`; the
  `UnpackedVgpr`/`UnpackedSource` and three-argument overloads have both flags false. -/
  | mk (size : E) (ty : TE) (v : E) (src16 dst16 : Bool)
  /-- `Operand::make_literal32(size_bits, value, widening)`. -/
  | lit32 (size : Nat) (v : E) (w : Widen)
  /-- `Operand(size_bits, type, uint64_t literal64_value, bool is_literal64)`. -/
  | lit64 (size : E) (ty : TE) (v : E) (is64 : Bool)
  /-- `Operand(size_bits, type, encoding_value, uint16_t display, bool has_display)`. -/
  | lit16 (size : E) (ty : TE) (v : E) (disp : E) (has : Bool)
  deriving Inhabited

/-- Encoding-class members that constructors set and that disassembly and the execution glue
read: the cdna4 SDWA and DPP members plus the DPP8 lane selects. -/
inductive Meta where
  | sdwaSrc0Sel | sdwaSrc0Sext | sdwaSrc0Neg | sdwaSrc0Abs
  | sdwaSrc1Sel | sdwaSrc1Sext | sdwaSrc1Neg | sdwaSrc1Abs
  | sdwaSrc0Opnd | sdwaSrc1Opnd | sdwaSrc0Fmt | sdwaSrc1Fmt
  | sdwaDstSel | sdwaDstUnused | sdwaClamp | sdwaOmod | sdwaSdst | sdwaSd
  | dppCtrl | dppRowMask | dppBankMask | dppBoundCtrl | dppFi | dpp8LaneSel
  deriving DecidableEq, Repr, Inhabited

/-- One constructor action on operand slots (the class's `Operand` members). -/
inductive Act where
  /-- Member initialiser. -/
  | init (s : Nat) (oc : OC)
  /-- Member reassignment (a new operand object). -/
  | set (s : Nat) (oc : OC)
  /-- `dst_operands_[i] = &slot`. -/
  | dst (i s : Nat)
  /-- `src_operands_[i] = &slot`. -/
  | src (i s : Nat)
  | nsrc (k : Nat)
  | ndst (k : Nat)
  /-- `src_operands_[num_src_++] = &slot`. -/
  | pushSrc (s : Nat)
  /-- `dst_operands_[num_dst_++] = &slot`. -/
  | pushDst (s : Nat)
  /-- Remove the first `&slot` from the source list. -/
  | rmSrc (s : Nat)
  /-- `slot.apply_fieldless_caps(false, false, false)`. -/
  | fieldless (s : Nat)
  | mset (m : Meta) (v : E)
  /-- An SDWA operand pointer member set to `&slot`. -/
  | metaSlot (m : Meta) (s : Nat)
  /-- `slot.set_vgpr_msb_role(r)`. -/
  | role (s : Nat) (r : Role)
  /-- `slot.set_lane_inline_float_format(f)`. -/
  | laneFmt (s : Nat) (f : LaneFmt)
  /-- `slot.set_register_byte_mask(...)`: `v`, or `vg` when given and the operand has a decoded
  VGPR. -/
  | bmask (s : Nat) (v : E) (vg : Option E)
  /-- `slot.set_register_byte_mask(slot.is_vgpr() ? true16_source_byte_mask(sel, k) : m)`;
  `sel` is the slot's own encoding value when `none`. -/
  | bmaskT16 (s : Nat) (sel : Option E) (k m : Nat)
  /-- `slot.set_preserve_unwritten_bytes()`. -/
  | preserve (s : Nat)
  /-- `slot.set_wave_mask()`. -/
  | waveMask (s : Nat)
  /-- `required_isa_features_ |= k`. -/
  | feat (k : Nat)
  /-- `omit_repeated_destination_sources_ = true`. -/
  | omitRep
  deriving Inhabited

/-- A guarded action: the action runs when the guard is non-zero. -/
structure Stmt where
  g : E
  a : Act
  deriving Inhabited

/-- A class mnemonic, possibly selected by instruction bits. -/
inductive Mn where
  | s (x : String)
  | ite (c : E) (a b : String)
  deriving Inhabited

/-- A decode-factory check. -/
inductive Chk where
  /-- `Fam::validate_encoding(mnemonic, inst, emit_error, literal_support, num_encoded_sources)`
  with `LiteralSupport` as its bits (1 32-bit, 2 64-bit). -/
  | validate (lit nsrc : Nat)
  /-- Reject with `msg` when the guard is non-zero. -/
  | fail (g : E) (msg : String)
  deriving Inhabited

/-- One instruction class (an entry of the execution dispatch table). -/
structure Cls where
  /-- The C++ class name. -/
  name : String
  /-- The IR instruction name. -/
  ir : String
  fam : Fam
  mn : Mn
  nslots : Nat
  /-- Index into `Gen.progs`. -/
  prog : Nat
  /-- Index into `Gen.checks`. -/
  chk : Nat
  /-- Whether the class is built through a decode factory. -/
  hasFactory : Bool
  /-- The constructor's unconditional target-feature requirement (the inventory's mask). -/
  feat : Nat
  /-- 0 generated, 1 VOPD (`Vopd.lean`), 2 the WMMA-scale pair (`Wmma.lean`). -/
  special : Nat
  /-- The VOP3P per-class `build_modifiers` override: 0 none, 1 WMMA F8F6F4 formats, 2 SWMMAC
  index key and reuse, 3 F64 WMMA reuse and negation, 4 the WMMA-scale pair. -/
  mods : Nat
  deriving Inhabited

/-- Operand-name patterns of an operand type (generated `Operand::name()`). -/
inductive Pat where
  /-- A named selector. -/
  | named (v : Int) (nm : String)
  /-- Registers `lo..hi` printed as `prefix N` or `prefix[a:b]`. -/
  | reg (lo hi : Int) (pfx : String)
  | posInt (lo hi : Int)
  | negInt (lo hi : Int)
  deriving Inhabited

/-- Name patterns, selector validation and VGPR references of an operand type. -/
structure Sel where
  pats : List Pat
  valid : Option Valid
  /-- `initialize_vgpr_reference` ranges `(lo, hi, base)`. -/
  vref : List (Nat × Nat × Nat)
  /-- The packed 16-bit rule of the reference: 0 none, 1 under `packed_16bit_source`, 2 under
  `packed_16bit_source || packed_16bit_dst` (index masked to 7 bits, byte mask by bit 7). -/
  packed : Nat
  /-- `is_vgpr_operand_type`. -/
  vgpr : Bool
  /-- `name()` prints the value in hexadecimal. -/
  hex : Bool
  deriving Inhabited

/-- Encoding-class facts. -/
structure FamInfo where
  struct : String
  fields : List (String × Nat × Nat)
  /-- `sizeof(OpEncoding)`. -/
  bytes : Nat
  /-- The bytes the encoding constructor adds to `sizeof(OpEncoding)` (literal, DPP words). -/
  extra : E
  /-- `has_encoded_dpp()`, `has_encoded_dpp8()`. -/
  dpp : E
  dpp8 : E
  /-- Literal words after the encoding struct: 2 for a 64-bit literal, 1 for a 32-bit one. -/
  litWords : E
  /-- `displays_vop3_op_sel()`. -/
  opsel : E
  /-- VOP3P `build_modifiers`: the packed `op_sel_hi` default and whether it is displayed. -/
  packed : E
  showOpSelHi : E
  /-- The SDWA/DPP/DPP8 members the encoding class declares, in declaration order. -/
  mods : List Meta
  /-- `dpp_modifiers_` (absolute, negate) when declared, set under `has_encoded_dpp()`. -/
  dppMods : Option (E × E)
  /-- `validate_encoding`: default source count, source fields, the VOP3P extension-policy
  block (unconditional 64-bit literal rejection) and the DPP/literal combination rejection. -/
  vnsrc : Nat
  vsrcs : List String
  vpolicy : Bool
  vdpp : Bool
  /-- `append_mnemonic`: 0 none, 1 `_e32` replaced by `mnSuffix`, 2 `mnSuffix` appended, under
  DPP16/DPP8. -/
  mnKind : Nat
  mnSuffix : String
  /-- The memory classes' GFX12 temporal-hint kind: (atomic, store) opcode predicates. -/
  hint : Option (E × E)
  deriving Inhabited

/-- A decode-table entry. -/
inductive DEnt where
  | inv
  | cls (k : Nat)
  | sub (t : Nat)
  /-- `decodeVopd` (VOPD and VOPD3). -/
  | vopd
  /-- `decodeVWmmaScaleF32Vop3px2` (the WMMA-scale prefix opcodes). -/
  | wmma
  deriving Inhabited

/-- A sub decode table indexed by the opcode field of word 0. -/
structure SubTable where
  off : Nat
  width : Nat
  ents : Array DEnt
  deriving Inhabited

end RjIsa.Decode.Cdna5
