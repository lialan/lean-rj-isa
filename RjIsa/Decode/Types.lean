-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Gen.Cdna4Oprs

/-!
# Decoder data types

The generated cdna4 tables (`RjIsa/Decode/Gen/Cdna4*.lean`, written by
`tools/amdisa_lean/emit.py`) are values of these types; `RjIsa.Decode.Eval` interprets them.

An instruction is decoded from a window of four 32-bit words (rocjitsu's
`kMaxInstructionWords`), read as one little-endian 128-bit natural number. Expressions (`E`)
read bit fields of that window and compute with C++ `int` arithmetic on `Int`; constructor
programs (`Stmt`) are rocjitsu's per-class constructors with their `if`/`else` structure
flattened into guards, which only read instruction bits.
-/

namespace RjIsa.Decode

/-- The cdna4 encoding classes (rocjitsu `generated/cdna4/encodings.h`). -/
inductive Fam where
  | sop1 | sopc | sopp | sopk | sop2 | smem | vop1 | vopc | vop2 | vop3p | vop3 | ds | mubuf
  | mtbuf | flat | vop3sdst | vop3pMfma
  deriving DecidableEq, Repr, Inhabited

/-- Integer expressions over the instruction window. Comparisons and logical operators yield
0 or 1, as in C++. -/
inductive E where
  /-- A constant. -/
  | c (v : Int)
  /-- The unsigned bit field at `off` of width `w`. -/
  | f (off w : Nat)
  | add (a b : E)
  | sub (a b : E)
  | mul (a b : E)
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
  /-- Membership in a union of closed intervals (a generated `switch` or opcode range test). -/
  | inR (a : E) (rs : List (Nat × Nat))
  /-- `amdgpu::dpp::dpp_ctrl_is_valid(a, wave, bcast, xmask)`. -/
  | dppValid (a : E) (wave bcast xmask : Bool)
  /-- `amdgpu::dpp::is_src_dpp8(a)`. -/
  | isDpp8 (a : E)
  /-- `mfma_src2_encoding(v, acc_cd)` (generated `vop3p.cpp`). -/
  | mfmaSrc2 (v acc : E)
  /-- `cdna4_matrix_fmt_operand_size_bits(fmt, dim, k)` (generated `vop3p.cpp`). -/
  | matBits (fmt : E) (dim k : Nat)
  deriving Inhabited

/-- An operand type that may depend on instruction bits (`cond ? A : B`). -/
inductive TE where
  | t (ty : OprType)
  | ite (c : E) (a b : OprType)
  deriving Inhabited

/-- `Operand::Literal32Widening`. -/
inductive Widen where
  | zext | sext | rep32 | f64hi
  deriving DecidableEq, Repr, Inhabited

/-- An operand constructor call. -/
inductive OC where
  /-- `Operand(size_bits, type, encoding_value)`. -/
  | mk (size : E) (ty : TE) (v : E)
  /-- `Operand::make_literal32(size_bits, value, widening)`. -/
  | lit32 (size : Nat) (v : E) (w : Widen)
  /-- `make_smem_offset(inst)` (generated `smem.cpp`). -/
  | smemOff
  deriving Inhabited

/-- Encoding-class members that constructors set and that disassembly and the execution glue
read (the SDWA and DPP controls of VOP1, VOP2 and VOPC). -/
inductive Meta where
  | sdwaSrc0Sel | sdwaSrc0Sext | sdwaSrc0Neg | sdwaSrc0Abs
  | sdwaSrc1Sel | sdwaSrc1Sext | sdwaSrc1Neg | sdwaSrc1Abs
  | sdwaSrc0Opnd | sdwaSrc1Opnd | sdwaSrc0Fmt | sdwaSrc1Fmt
  | sdwaDstSel | sdwaDstUnused | sdwaClamp | sdwaOmod | sdwaSdst | sdwaSd
  | dppCtrl | dppRowMask | dppBankMask | dppBoundCtrl | dppFi
  deriving DecidableEq, Repr, Inhabited

/-- `amdgpu::VgprMsbRole`, the operand role GPR indexing (and the GFX12 VGPR high bank) selects
by.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/vgpr_msb.h:20-26 @ e74d2436 -/
inductive Role where
  | none | src0 | src1 | src2 | dst
  deriving DecidableEq, Repr, Inhabited

/-- `Operand::LaneInlineFloatFormat`: the format of floating inline selectors in 16-bit lane
reads.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:266 @ e74d2436 -/
inductive LaneFmt where
  | f16 | f32 | bf16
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
  /-- Remove the first `&slot` from the source list (FLAT scratch addressing). -/
  | rmSrc (s : Nat)
  /-- `slot.apply_fieldless_caps(...)`. -/
  | fieldless (s : Nat)
  | mset (m : Meta) (v : E)
  /-- An SDWA operand pointer member set to `&slot`. -/
  | metaSlot (m : Meta) (s : Nat)
  /-- `slot.set_vgpr_msb_role(r)`. -/
  | role (s : Nat) (r : Role)
  /-- `slot.set_lane_inline_float_format(f)`. -/
  | laneFmt (s : Nat) (f : LaneFmt)
  /-- `slot.set_register_byte_mask(...)`: the value `v`, or `vg` when given and the operand has
  a decoded VGPR (`slot.decoded_vgpr()` in the C++ expression). -/
  | bmask (s : Nat) (v : E) (vg : Option E)
  /-- `slot.set_preserve_unwritten_bytes()`. -/
  | preserve (s : Nat)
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
  /-- `Fam::validate_encoding(mnemonic, ...)` of the encoding class. -/
  | validate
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
  /-- Word offset of the encoding struct (`inst_`) in the window. -/
  instOff : Nat
  nslots : Nat
  /-- Index into `Gen.Cdna4.progs`. -/
  prog : Nat
  /-- Index into `Gen.Cdna4.checks`. -/
  chk : Nat
  /-- Whether the class is built through a decode factory. -/
  hasFactory : Bool
  /-- The constructor's unconditional `size_` override in bytes (the VOP3PX2 pair). -/
  sizeOv : Option Nat
  deriving Inhabited

/-- Operand-name patterns of an operand type (generated `Operand::name()`). -/
inductive Pat where
  /-- Registers `lo..hi` printed as `prefix N` or `prefix[a:b]`. -/
  | reg (lo hi : Nat) (pfx : String)
  /-- A named selector; `alt` is its spelling at 64 bits. -/
  | named (v : Nat) (nm alt : String)
  | posInt (lo hi : Nat)
  | negInt (lo hi : Nat)
  deriving Inhabited

/-- `Operand::EncodingError`. -/
inductive Err where
  | invalidSelector | invalidScalarRegister | invalidLane | invalidExec | invalidVgprSource
  | invalidScalarSource
  deriving DecidableEq, Repr, Inhabited

/-- Valid selector intervals and the deferred error otherwise. -/
structure Valid where
  iv : List (Nat × Nat)
  err : Err
  deriving Inhabited

/-- Name patterns, selector validation and VGPR references of an operand type. -/
structure Sel where
  pats : List Pat
  valid : Option Valid
  /-- `initialize_vgpr_reference` ranges `(lo, hi, base)`: a selector `v` in `lo..hi` decodes
  the VGPR `v - lo + base` (AccVGPRs from 256). -/
  vref : List (Nat × Nat × Nat)
  /-- `is_vgpr_operand_type`. -/
  vgpr : Bool
  deriving Inhabited

/-- Encoding-class facts. -/
structure FamInfo where
  struct : String
  fields : List (String × Nat × Nat)
  /-- `sizeof(OpEncoding)`. -/
  bytes : Nat
  /-- The condition adding one literal/DPP/SDWA word to the size. -/
  extra : E
  dpp : E
  sdwa : E
  /-- `has_encoded_literal32() || hasImpliedLiteral()`: word 1 is a 32-bit literal. -/
  lit : E
  opsel : E
  split : E
  omitMods : E
  packed : E
  ldsOk : E
  segMasks : Array Nat
  /-- The SDWA/DPP members the encoding class declares, in declaration order. -/
  mods : List Meta
  /-- `dpp_modifiers_` (absolute, negate) when the class declares it; the encoding constructor
  sets it from these expressions when `has_encoded_dpp()` holds, and it stays zero otherwise. -/
  dppMods : Option (E × E)
  deriving Inhabited

/-- An IR encoding layout. -/
structure Layout where
  name : String
  bits : Nat
  fields : List (String × Nat × Nat)
  deriving Inhabited

/-- A decode-table entry. -/
inductive DEnt where
  | inv
  | cls (k : Nat)
  | sub (t : Nat)
  /-- FLAT LDS loads split by segment: global class, scratch class. -/
  | seg (c2 c1 : Nat)
  /-- The VOP3PX2 prefix opcode on its own. -/
  | x2prefix
  /-- The dense F8F6F4 MFMA opcodes. -/
  | f8suffix
  deriving Inhabited

/-- A sub decode table indexed by the opcode field. -/
structure SubTable where
  off : Nat
  width : Nat
  ents : Array DEnt
  deriving Inhabited

end RjIsa.Decode
