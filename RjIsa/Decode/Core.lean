-- SPDX-License-Identifier: MIT
import RjIsa.Arch
import RjIsa.Decode.Eval

/-!
# gfx950 (rocjitsu `cdna4`) decoder

`decodeWindow` is rocjitsu's length-aware `Decoder::decode_window` for the cdna4 target and
`decode` its success view. Decoding

1. selects the class from word 0 (`classify`; the VOP3PX2 MFMA-scale pair and the dense
   F8F6F4 MFMA opcodes also read the following words, all inside their own encoding);
2. computes the size from the class and word 0 (`clsWords`);
3. runs the class's decode-factory checks, its constructor and the operand selector
   validation on the window restricted to the instruction's own words (later words read as
   zero, as in rocjitsu's zero-padded tail window);
4. rejects a window shorter than the instruction.

Step 3 assumes, as rocjitsu's generated constructors do, that a class reads no word past its
own size; the O0 oracle checks this on random trailing words.

A `DecodedInst` is the class id and the consumed words; every other observation (operands,
fields, mnemonic, disassembly) is a function of it.
-/

namespace RjIsa.Decode

open Gen.Cdna4

/-- The target this decoder models (rocjitsu's `cdna4` family). -/
def target : RjIsa.Arch := .gfx950

/-- rocjitsu's `kMaxInstructionWords` for cdna4.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/decoder.h:24 @ e74d2436 -/
def maxWords : Nat := 4

/-- Little-endian value of a word list. -/
def ofWords : List (BitVec 32) → Nat
  | [] => 0
  | w :: ws => w.toNat + 2 ^ 32 * ofWords ws

/-- Word `k` of an input, zero past its end. -/
def wordAt (ws : Array (BitVec 32)) (k : Nat) : Nat := (ws.getD k 0).toNat

/-- `invalid_instruction_opcode`: `std::format("{:X}", word0)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/decoder.cpp:16-18 @ e74d2436 -/
def invalidOpcode (w0 : Nat) : String :=
  "Invalid instruction opcode: " ++ (hexLower w0).toUpper

/-- `isMfmaScaleF8f6f4Vop3px2`: word 0 is the VOP3P prefix opcode 44 and word 2 a dense
F8F6F4 MFMA (opcode 45 or 46) with ABID 1.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/decoder.cpp:79-91 @ e74d2436 -/
def isX2 (w0 w2 : Nat) : Bool :=
  field w0 23 9 == 423 && field w0 16 7 == 44 && field w2 23 9 == 423 &&
    (field w2 16 7 == 45 || field w2 16 7 == 46) && field w2 11 4 == 1

/-- `isLegalMfmaScaleF8f6f4Selector`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/decoder.cpp:73-77 @ e74d2436 -/
def legalScaleSel (s : Nat) : Bool := (240 ≤ s && s ≤ 248) || (256 ≤ s && s ≤ 511)

/-- `isValidMfmaScaleF8f6f4`: legal scale selectors in word 1 and CBSZ/BLGP formats at most 4
in the suffix (words 2-3).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/decoder.cpp:93-101 @ e74d2436 -/
def validX2 (w1 w2 w3 : Nat) : Bool :=
  legalScaleSel (field w1 0 9) && legalScaleSel (field w1 9 9) && field w2 8 3 ≤ 4 &&
    field w3 29 3 ≤ 4

/-- `decodeCdna4MfmaF8f6f4Suffix`: ABID 0 and CBSZ/BLGP at most 4.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/decoder.cpp:221-234 @ e74d2436 -/
def f8Suffix (w0 w1 : Nat) : Except String Nat :=
  if field w0 11 4 != 0 || field w0 8 3 > 4 || field w1 29 3 > 4 then .error (invalidOpcode w0)
  else if field w0 16 7 == 45 then .ok cls_f8_16
  else if field w0 16 7 == 46 then .ok cls_f8_32
  else .error (invalidOpcode w0)

/-- The decode-table entry of word 0: the primary-table entry by word 0's top nine bits, or,
for a family with a sub table, the sub-table entry by its opcode field.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/decoder.cpp:123-128,136-144 @ e74d2436 -/
def tableEntry (w0 : Nat) : DEnt :=
  match primary.getD (field w0 23 9) .inv with
  | .sub t =>
    let st := subTables.getD t default
    st.ents.getD (field w0 st.off st.width) .inv
  | e => e

/-- The class of a table entry. FLAT LDS loads select the global (segment 2) or scratch
(segment 1) class (`decodeFlatSegmentNN`); the VOP3PX2 prefix opcode alone is invalid.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/decoder.cpp:216-219,256-265 @ e74d2436 -/
def entryResult (w0 w1 : Nat) : DEnt → Except String Nat
  | .cls k => .ok k
  | .seg c2 c1 =>
    if field w0 14 2 == 2 then .ok c2 else if field w0 14 2 == 1 then .ok c1
    else .error (invalidOpcode w0)
  | .f8suffix => f8Suffix w0 w1
  | _ => .error (invalidOpcode w0)

/-- The VOP3PX2 MFMA-scale pair: invalid unless `isValidMfmaScaleF8f6f4`, else the class of
the suffix opcode.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/decoder.cpp:110-121 @ e74d2436 -/
def classifyX2 (w0 w1 w2 w3 : Nat) : Except String Nat :=
  if !validX2 w1 w2 w3 then .error (invalidOpcode w0)
  else if field w2 16 7 == 45 then .ok cls_x2_16
  else if field w2 16 7 == 46 then .ok cls_x2_32
  else .error (invalidOpcode w0)

/-- `DecoderImpl::decode`: the VOP3PX2 pair first, then the decode tables.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/decoder.cpp:109-129 @ e74d2436 -/
def classify (w0 w1 w2 w3 : Nat) : Except String Nat :=
  if isX2 w0 w2 then classifyX2 w0 w1 w2 w3 else entryResult w0 w1 (tableEntry w0)

/-- The class record. -/
def clsOf (k : Nat) : Cls := classes.getD k default

/-- Instruction size in words: the encoding struct plus one word when the encoding class's
literal/DPP/SDWA/implied-literal condition holds on word 0, or the constructor's override
(the VOP3PX2 pair, 16 bytes).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/encodings.cpp:83-95 @ e74d2436 -/
def clsWords (k w0 : Nat) : Nat :=
  let c := clsOf k
  match c.sizeOv with
  | some n => n / 4
  | none =>
    let fi := famInfo c.fam
    fi.bytes / 4 + (if fi.extra.holds w0 then 1 else 0)

/-- The first deferred operand error, sources before destinations.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/decoder.cpp:130-147 @ e74d2436 -/
def operandError (st : St) : Option Err :=
  let ops := (st.src.take st.nsrc) ++ (st.dst.take st.ndst)
  ops.findSome? fun s => (st.slots.getD s default).err

/-- The class's decode factory, constructor and operand validation on a window.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/decoder.h:142-158 @ e74d2436 -/
def build (k win : Nat) : Except String St :=
  let c := clsOf k
  let chk := if c.hasFactory then factoryCheck c win (checks.getD c.chk []) else .ok ()
  match chk with
  | .error e => .error e
  | .ok () =>
    let st := runProg win c.nslots (progs.getD c.prog #[])
    match operandError st with
    | some e => .error e.message
    | none => .ok st

/-- A decoded instruction: its class id (index of rocjitsu's dispatch table) and the words it
consumed. -/
structure DecodedInst where
  cls : Nat
  words : Array (BitVec 32)
  deriving Inhabited, DecidableEq, Repr

/-- `Decoder::decode_window` on the cdna4 decoder: the decode result or rocjitsu's error
message. A window shorter than four words is zero-padded.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/decoder.cpp:82-121 @ e74d2436 -/
def decodeWindow (ws : Array (BitVec 32)) : Except String (DecodedInst × Nat) :=
  if ws.size = 0 then .error "empty decode window" else
  match classify (wordAt ws 0) (wordAt ws 1) (wordAt ws 2) (wordAt ws 3) with
  | .error e => .error e
  | .ok k =>
    let n := clsWords k (wordAt ws 0)
    match build k (ofWords (ws.toList.take n)) with
    | .error e => .error e
    | .ok _ =>
      if n = 0 ∨ maxWords < n then .error "decoder exceeded the maximum instruction size"
      else if ws.size < n then .error "truncated instruction encoding"
      else .ok ({ cls := k, words := (ws.toList.take n).toArray }, n)

/-- Decode the first instruction of a word stream: the instruction and its length in words. -/
def decode (ws : Array (BitVec 32)) : Option (DecodedInst × Nat) :=
  match decodeWindow ws with
  | .ok r => some r
  | .error _ => none

/-- The encoder: the words of the instruction. -/
def encode (i : DecodedInst) : Array (BitVec 32) := i.words

/-- Size in bytes. -/
def DecodedInst.size (i : DecodedInst) : Nat := 4 * i.words.size

/-- The window of a decoded instruction (its words, zero past them). -/
def DecodedInst.win (i : DecodedInst) : Nat := ofWords i.words.toList

/-- The constructor state of a decoded instruction. -/
def DecodedInst.state (i : DecodedInst) : St :=
  runProg i.win (clsOf i.cls).nslots (progs.getD (clsOf i.cls).prog #[])

/-- The class record. -/
def DecodedInst.clsInfo (i : DecodedInst) : Cls := clsOf i.cls

/-- The window at the encoding struct (`inst_`). -/
def DecodedInst.fwin (i : DecodedInst) : Nat := i.win >>> (32 * (clsOf i.cls).instOff)

/-- The encoding struct's fields, by name, in declaration order. -/
def DecodedInst.fields (i : DecodedInst) : List (String × Nat) :=
  (famInfo (clsOf i.cls).fam).fields.map fun f => (f.1, field i.fwin f.2.1 f.2.2)

/-- `encoding_id()`: bits 31:23 of the encoding struct's first word. -/
def DecodedInst.encodingId (i : DecodedInst) : Nat := field i.fwin 23 9

/-- `opcode()`: the encoding struct's opcode field. -/
def DecodedInst.opcode (i : DecodedInst) : Nat := (famInfo (clsOf i.cls).fam).get i.fwin "op"

/-- `flat_mnemonic`: FLAT encodings with segment 1 or 2 print as `scratch_`/`global_`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/encodings.cpp:16-25 @ e74d2436 -/
def flatMnemonic (mn : String) (seg : Nat) : String :=
  if seg == 1 && mn.startsWith "flat_" then "scratch_" ++ String.ofList (mn.toList.drop 5)
  else if seg == 2 && mn.startsWith "flat_" then "global_" ++ String.ofList (mn.toList.drop 5)
  else mn

/-- `mnemonic()`: the class mnemonic; FLAT classes rename it by segment in the constructor.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/encodings.cpp:969-972 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/instruction.h:399 @ e74d2436 -/
def DecodedInst.mnemonic (i : DecodedInst) : String :=
  let c := clsOf i.cls
  let mn := c.mn.eval i.win
  if c.fam == .flat then flatMnemonic mn ((famInfo .flat).get i.fwin "seg") else mn

/-- The 32-bit literal: word 1 when the encoding carries a literal (`has_encoded_literal32` or
an implied literal). It is also the value of the instruction's `OPR_SIMM32` literal operand. -/
def DecodedInst.literal (i : DecodedInst) : Option (BitVec 32) :=
  if (famInfo (clsOf i.cls).fam).lit.holds i.fwin then i.words[1]? else none

/-- The destination operands. -/
def DecodedInst.dsts (i : DecodedInst) : List Opnd :=
  let st := i.state
  (st.dst.take st.ndst).map fun s => st.slots.getD s default

/-- The source operands. -/
def DecodedInst.srcs (i : DecodedInst) : List Opnd :=
  let st := i.state
  (st.src.take st.nsrc).map fun s => st.slots.getD s default

end RjIsa.Decode
