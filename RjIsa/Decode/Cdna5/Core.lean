-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Cdna5.Vopd
import RjIsa.Decode.Cdna5.Wmma

/-!
# gfx1250 / gfx1251 (rocjitsu `cdna5`) decoder

`decodeWindow feats` is rocjitsu's length-aware `Decoder::decode_window` for the cdna5 decoder
of a target with instruction-feature mask `feats` (gfx1250: 16, gfx1251: 15), and `decode` its
success view. Decoding

1. selects the class from word 0 (`classify`; the WMMA-scale pair also reads words 1-3, all
   inside its own 4-word encoding);
2. computes the size from the class and its encoding struct (`clsWords`, reading only the
   struct's `baseWords` words);
3. on the window restricted to the instruction's own words (later words read as zero): runs the
   decode factory (`validate_encoding` and the per-class rejections, or `Vopd::validate_encoding`),
   the constructor, the target-feature check and the operand selector validation, in rocjitsu's
   order (`IsaDecoder::decode`);
4. rejects a window shorter than the instruction.

As for cdna4, a `DecodedInst` is the class id and the consumed words; operands, fields,
mnemonic and disassembly are functions of it.
-/

namespace RjIsa.Decode.Cdna5

open RjIsa.Decode.Cdna5.Gen

/-- `kGfx1250IsaFeatures` and `kGfx1251IsaFeatures`: gfx1250 has only `SetregVgprMsbFixup`
(bit 4); gfx1251 has `Dpp64bit`, `PackedFp64SingleSgprOps`, `PackedU64SingleSgprOps` and
`F64Wmma` (bits 0-3).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/isa_features.h:14-21 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/cdna5/target_descriptor.h:20,27 @ e74d2436 -/
def gfx1250Features : Nat := 16
def gfx1251Features : Nat := 15

/-- rocjitsu's `kMaxInstructionWords` for cdna5.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/decoder.h:24 @ e74d2436 -/
def maxWords : Nat := 4

/-- The decode-table entry of word 0: the primary-table entry by word 0's top nine bits, or,
for a family with a sub table, the sub-table entry by its opcode field (in word 0; the emitter
checks).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/decoder.cpp:133-140,156-163 @ e74d2436 -/
def tableEntry (w0 : Nat) : DEnt :=
  match primary.getD (field w0 23 9) .inv with
  | .sub t =>
    let st := subTables.getD t default
    st.ents.getD (field w0 st.off st.width) .inv
  | e => e

/-- `DecoderImpl::decode`: the class of a table entry; VOPD is class 0 (`decodeVopd`), the
WMMA-scale prefix checks its pair.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/decoder.cpp:133-154,226-235 @ e74d2436 -/
def classify (w0 w1 w2 w3 : Nat) : Except String Nat :=
  match tableEntry w0 with
  | .cls k => .ok k
  | .vopd => .ok 0
  | .wmma => wmmaClassify w0 w1 w2 w3
  | _ => .error (invalidOpcode w0)

/-- The class record. -/
def clsOf (k : Nat) : Cls := classes.getD k default

/-- Words of the encoding struct (the words the size rule reads): VOPD 2, the WMMA-scale pair
4, else `sizeof(OpEncoding) / 4`. -/
def baseWords (k : Nat) : Nat :=
  match (clsOf k).special with
  | 1 => 2
  | 2 => 4
  | _ => (famInfo (clsOf k).fam).bytes / 4

/-- Instruction size in words: VOPD's (`Vopd::Vopd`), the pair's 16 bytes, or the encoding
struct plus the words the encoding constructor adds (literal, DPP).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/encodings.cpp:180-194,865-883,2268-2283 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p.cpp:6228 @ e74d2436 -/
def clsWords (k win : Nat) : Nat :=
  match (clsOf k).special with
  | 1 => vopdWords (field win 0 32) (field win 32 32)
  | 2 => 4
  | _ =>
    let fi := famInfo (clsOf k).fam
    fi.bytes / 4 + (fi.extra.eval win).toNat / 4

theorem baseWords_le_clsWords (k win : Nat) : baseWords k ≤ clsWords k win := by
  unfold baseWords clsWords vopdWords
  split
  · split <;> (try split) <;> omega
  · omega
  · exact Nat.le_add_right _ _

/-- The first deferred operand error, sources before destinations.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/decoder.cpp:130-147 @ e74d2436 -/
def operandError (st : St) : Option Err :=
  let ops := (st.src.take st.nsrc) ++ (st.dst.take st.ndst)
  ops.findSome? fun s => (st.slots.getD s default).err

/-- After construction: the target-feature check, then the operand selector validation.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/decoder.h:142-158 @ e74d2436 -/
def finish (feats : Nat) (st : St) : Except String St :=
  let missing := st.feat ^^^ (st.feat &&& feats)
  if missing != 0 then
    .error ("instruction requires unavailable target ISA features (mask " ++ toString missing ++ ")")
  else match operandError st with
    | some e => .error e.message
    | none => .ok st

/-- The constructor state of a class on a window. -/
def construct (k win : Nat) : St :=
  match (clsOf k).special with
  | 1 => vopdState (field win 0 32) (field win 32 32) (field win 64 32)
  | 2 => runProg win 6 wmmaProg
  | _ => runProg win (clsOf k).nslots (progs.getD (clsOf k).prog #[])

/-- The class's decode factory, constructor, feature check and operand validation on a window.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/decoder.h:142-158 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/decoder.cpp:147-154 @ e74d2436 -/
def build (feats k win : Nat) : Except String St :=
  let c := clsOf k
  let chk : Except String Unit :=
    match c.special with
    | 1 => vopdValidate (field win 0 32) (field win 32 32) (field win 64 32)
    | 2 => .ok ()
    | _ => if c.hasFactory then factoryCheck c.fam (c.mn.eval win) win (checks.getD c.chk []) else .ok ()
  match chk with
  | .error e => .error e
  | .ok () => finish feats (construct k win)

/-- A decoded instruction: its class id (index of rocjitsu's cdna5 dispatch table) and the
words it consumed. -/
structure DecodedInst where
  cls : Nat
  words : Array (BitVec 32)
  deriving Inhabited, DecidableEq, Repr

/-- `Decoder::decode_window` on the cdna5 decoder of a target with feature mask `feats`: the
decode result or rocjitsu's error message. A window shorter than four words is zero-padded.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/decoder.cpp:82-121 @ e74d2436 -/
def decodeWindow (feats : Nat) (ws : Array (BitVec 32)) : Except String (DecodedInst × Nat) :=
  if ws.size = 0 then .error "empty decode window" else
  match classify (wordAt ws 0) (wordAt ws 1) (wordAt ws 2) (wordAt ws 3) with
  | .error e => .error e
  | .ok k =>
    let n := clsWords k (ofWords (ws.toList.take (baseWords k)))
    match build feats k (ofWords (ws.toList.take n)) with
    | .error e => .error e
    | .ok _ =>
      if n = 0 ∨ maxWords < n then .error "decoder exceeded the maximum instruction size"
      else if ws.size < n then .error "truncated instruction encoding"
      else .ok ({ cls := k, words := (ws.toList.take n).toArray }, n)

/-- Decode the first instruction of a word stream: the instruction and its length in words. -/
def decode (feats : Nat) (ws : Array (BitVec 32)) : Option (DecodedInst × Nat) :=
  match decodeWindow feats ws with
  | .ok r => some r
  | .error _ => none

/-- The encoder: the words of the instruction. -/
def encode (i : DecodedInst) : Array (BitVec 32) := i.words

/-- Size in bytes. -/
def DecodedInst.size (i : DecodedInst) : Nat := 4 * i.words.size

/-- The window of a decoded instruction (its words, zero past them). -/
def DecodedInst.win (i : DecodedInst) : Nat := ofWords i.words.toList

/-- The class record. -/
def DecodedInst.clsInfo (i : DecodedInst) : Cls := clsOf i.cls

/-- The constructor state of a decoded instruction. -/
def DecodedInst.state (i : DecodedInst) : St := construct i.cls i.win

/-- The window at the encoding struct (`inst_`; the matrix words of the WMMA-scale pair). -/
def DecodedInst.fwin (i : DecodedInst) : Nat :=
  if (clsOf i.cls).special == 2 then i.win >>> 64 else i.win

/-- The encoding struct's fields, by name, in declaration order (none for VOPD). -/
def DecodedInst.fields (i : DecodedInst) : Option (List (String × Nat)) :=
  if (clsOf i.cls).special == 1 then none
  else some ((famInfo (clsOf i.cls).fam).fields.map fun f => (f.1, field i.fwin f.2.1 f.2.2))

/-- The named encoding-struct field (0 when the struct has no such field). -/
def DecodedInst.get (i : DecodedInst) (name : String) : Nat :=
  (famInfo (clsOf i.cls).fam).get i.fwin name

/-- `encoding_id()`: bits 31:23 of word 0 (VOPD: 0x32, VOPD3: 0xCF).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:264,300 @ e74d2436 -/
def DecodedInst.encodingId (i : DecodedInst) : Nat :=
  if (clsOf i.cls).special == 1 then (if isVopd3 (field i.win 0 32) then 0xCF else 0x32)
  else field i.win 23 9

/-- `opcode()`: the encoding struct's opcode (VOPD: `opx << 8 | opy`; the WMMA-scale pair: the
scale word's opcode).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:339 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p.cpp:6227 @ e74d2436 -/
def DecodedInst.opcode (i : DecodedInst) : Nat :=
  match (clsOf i.cls).special with
  | 1 =>
    let f := vopdFields (field i.win 0 32) (field i.win 32 32) 0
    (f.opx <<< 8) ||| f.opy
  | 2 => field i.win 16 8
  | _ => i.get "op"

/-- `mnemonic()`. -/
def DecodedInst.mnemonic (i : DecodedInst) : String :=
  match (clsOf i.cls).special with
  | 1 => vopdMnemonic (field i.win 0 32) (field i.win 32 32)
  | 2 => wmmaMnemonic i.win
  | _ => (clsOf i.cls).mn.eval i.win

/-- `required_isa_features()`. -/
def DecodedInst.features (i : DecodedInst) : Nat := i.state.feat

/-- The literal words after the encoding struct (one 32-bit literal or a 64-bit literal's two
words; VOPD's literal word). -/
def DecodedInst.literal (i : DecodedInst) : List (BitVec 32) :=
  match (clsOf i.cls).special with
  | 1 => if (vopdFields (field i.win 0 32) (field i.win 32 32) 0).lit.isSome then i.words.toList.drop 2
         else []
  | 2 => []
  | _ =>
    let fi := famInfo (clsOf i.cls).fam
    (i.words.toList.drop (fi.bytes / 4)).take (fi.litWords.eval i.win).toNat

/-- The destination operands. -/
def DecodedInst.dsts (i : DecodedInst) : List Opnd :=
  let st := i.state
  (st.dst.take st.ndst).map fun s => st.slots.getD s default

/-- The source operands. -/
def DecodedInst.srcs (i : DecodedInst) : List Opnd :=
  let st := i.state
  (st.src.take st.nsrc).map fun s => st.slots.getD s default

/-- An encoding-class member's value (its default for classes that do not set it). -/
def DecodedInst.meta (i : DecodedInst) (m : Meta) : Int := i.state.get m

/-- Whether the instruction is DPP16 / DPP8 encoded (`has_encoded_dpp()`, `has_encoded_dpp8()`). -/
def DecodedInst.isDpp16 (i : DecodedInst) : Bool :=
  (clsOf i.cls).special != 1 && (famInfo (clsOf i.cls).fam).dpp.holds i.fwin
def DecodedInst.isDpp8 (i : DecodedInst) : Bool :=
  (clsOf i.cls).special != 1 && (famInfo (clsOf i.cls).fam).dpp8.holds i.fwin

/-- `dpp_modifiers_` (absolute, negate): set by the encoding constructor when the encoding is
DPP16, zero otherwise.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/encodings.cpp:879-882 @ e74d2436 -/
def DecodedInst.dppMods (i : DecodedInst) : Nat × Nat :=
  match (famInfo (clsOf i.cls).fam).dppMods with
  | some (a, n) => if i.isDpp16 then ((a.eval i.fwin).toNat, (n.eval i.fwin).toNat) else (0, 0)
  | none => (0, 0)

/-- DPP16/DPP8 controls (`dpp_*_` members and `dpp_modifiers_`). -/
structure Dpp where
  /-- DPP8 (`dpp8_lane_sel_`) rather than DPP16 (`dpp_ctrl_`). -/
  dpp8 : Bool
  ctrl : Nat
  rowMask : Nat
  bankMask : Nat
  boundCtrl : Nat
  fi : Nat
  laneSel : Nat
  absolute : Nat
  negate : Nat
  deriving DecidableEq, Repr

/-- The DPP controls of a DPP16 or DPP8 encoded instruction. -/
def DecodedInst.dpp (i : DecodedInst) : Option Dpp :=
  if i.isDpp16 || i.isDpp8 then
    let n m := (i.meta m).toNat
    some { dpp8 := i.isDpp8, ctrl := n .dppCtrl, rowMask := n .dppRowMask,
           bankMask := n .dppBankMask, boundCtrl := n .dppBoundCtrl, fi := n .dppFi,
           laneSel := n .dpp8LaneSel, absolute := i.dppMods.1, negate := i.dppMods.2 }
  else none

end RjIsa.Decode.Cdna5
