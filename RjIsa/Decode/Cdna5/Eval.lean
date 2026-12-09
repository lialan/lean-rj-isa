-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Core
import RjIsa.Decode.Cdna5.Types
import RjIsa.Decode.Gen.Cdna5

/-!
# Interpreting the generated gfx1250 decoder tables

As `RjIsa.Decode.Eval` for cdna4: `E.eval` evaluates a generated expression on a window,
`runProg` executes a constructor program (operand objects with their construction-time state,
the destination/source lists, the encoding-class members, the accumulated target-feature
requirement), `factoryCheck` runs a decode factory and `Opnd.name` prints an operand as the
generated cdna5 `Operand::name()`.

The cdna5 operand objects add the packed 16-bit VGPR halves (`Operand(..., packed_16bit_source,
packed_16bit_dst)`), 64-bit literals and 16-bit literal display values, and the wave-mask flag.
-/

namespace RjIsa.Decode.Cdna5

open RjIsa.Decode.Cdna5.Gen

/-- `cdna5_matrix_fmt_element_bits`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p.cpp:48-58 @ e74d2436 -/
def matElemBits (fmt : Nat) : Nat :=
  if fmt == 2 || fmt == 3 then 6 else if fmt == 4 then 4 else 8

/-- Evaluate an expression on a window. `isDpp8` is `SRC_DPP8_FI_0` (233) or `SRC_DPP8_FI_1`
(234); `matBits` is `(dim * k * element_bits(fmt)) / 32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:512 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p.cpp:60-62 @ e74d2436 -/
def E.eval (win : Nat) : E → Int
  | .c v => v
  | .f off w => (field win off w : Nat)
  | .add a b => a.eval win + b.eval win
  | .sub a b => a.eval win - b.eval win
  | .mul a b => a.eval win * b.eval win
  | .mod a b => a.eval win % b.eval win
  | .band a b => ofU64 (toU64 (a.eval win) &&& toU64 (b.eval win))
  | .bor a b => ofU64 (toU64 (a.eval win) ||| toU64 (b.eval win))
  | .bxor a b => ofU64 (toU64 (a.eval win) ^^^ toU64 (b.eval win))
  | .shl a b => a.eval win * 2 ^ (b.eval win).toNat
  | .shr a b => ashr (a.eval win) (b.eval win).toNat
  | .eq a b => b2i (a.eval win == b.eval win)
  | .ne a b => b2i (a.eval win != b.eval win)
  | .lt a b => b2i (decide (a.eval win < b.eval win))
  | .le a b => b2i (decide (a.eval win ≤ b.eval win))
  | .land a b => b2i (a.eval win != 0 && b.eval win != 0)
  | .lor a b => b2i (a.eval win != 0 || b.eval win != 0)
  | .not a => b2i (a.eval win == 0)
  | .ite cnd a b => if cnd.eval win != 0 then a.eval win else b.eval win
  | .s32 a =>
    let v := a.eval win % 2 ^ 32
    if v < 2 ^ 31 then v else v - 2 ^ 32
  | .u32 a => a.eval win % 2 ^ 32
  | .u16 a => a.eval win % 2 ^ 16
  | .u64 a => a.eval win % 2 ^ 64
  | .inR a rs => b2i (inRanges (a.eval win) rs)
  | .dppValid a wave bcast xmask => b2i (dppCtrlValid (a.eval win).toNat wave bcast xmask)
  | .isDpp8 a =>
    let v := a.eval win
    b2i (v == 233 || v == 234)
  | .matBits fmt dim k => ((dim * k * matElemBits (fmt.eval win).toNat / 32 : Nat) : Int)

/-- A guard holds. -/
def E.holds (e : E) (win : Nat) : Bool := e.eval win != 0

/-- The operand type of a type expression. -/
def TE.eval (win : Nat) : TE → OprType
  | .t ty => ty
  | .ite cnd a b => if cnd.holds win then a else b

/-- An operand object: type, `size_bits`, `encoding_value`, the packed 16-bit flags, the
fieldless flag, the literal widening of `make_literal32`, the 64-bit literal (`lit64`: built by
the 64-bit literal constructor; `has64`: `has_literal64_`), the 16-bit literal display value,
and the construction-time setters (`vgpr_msb_role_`, `lane_inline_float_format_`,
`register_byte_mask_`, `preserve_unwritten_bytes_`, `wave_mask_`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:262-280,342-347,513-558 @ e74d2436 -/
structure Opnd where
  ty : OprType
  size : Int
  val : Int
  src16 : Bool := false
  dst16 : Bool := false
  fieldless : Bool := false
  widen : Option Widen := none
  lit64 : Option Nat := none
  has64 : Bool := false
  lit16 : Option Nat := none
  role : Role := .none
  laneFmt : LaneFmt := .f16
  bmask : Nat := 0xF
  preserve : Bool := false
  waveMask : Bool := false
  deriving Inhabited, DecidableEq, Repr

/-- The packed 16-bit masking of the type's VGPR reference applies (`size_bits == 16` and the
flags the type's constructor case tests).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.cpp:614-793 @ e74d2436 -/
def Opnd.packedMode (o : Opnd) : Bool :=
  o.size == 16 &&
    match (selector o.ty).packed with
    | 1 => o.src16
    | 2 => o.src16 || o.dst16
    | _ => false

/-- The first VGPR reference range of the type containing the selector. -/
def Opnd.vrefOf (o : Opnd) : Option (Nat × Nat × Nat) :=
  (selector o.ty).vref.find? (fun r => (r.1 : Int) ≤ o.val && o.val ≤ (r.2.1 : Int))

/-- `decoded_vgpr()`: the VGPR (index, width) the constructor's `initialize_vgpr_reference`
records (index masked to 7 bits in packed mode, width `max(1, size_bits / 32)`); none for the
64-bit literal constructor and fieldless operands.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:316-340,375-380,535-539 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.cpp:614-820 @ e74d2436 -/
def Opnd.decodedVgpr (o : Opnd) : Option (Nat × Nat) :=
  if o.fieldless || o.lit64.isSome then none
  else match o.vrefOf with
    | some (lo, _, base) =>
      let idx := (o.val - lo).toNat + base
      some (if o.packedMode then idx % 128 else idx % 256, (max 1 (o.size.toNat / 32)) % 256)
    | none => none

/-- `is_vgpr()`: a field-bearing operand of a VGPR-capable type.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.cpp:792,812 @ e74d2436 -/
def Opnd.isVgpr (o : Opnd) : Bool := !o.fieldless && (selector o.ty).vgpr

/-- `packed_16bit_vgpr_source`: the register and half of a packed 16-bit source (`OPR_VGPR`
selectors 0-255, `OPR_SRC` 256-511).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.cpp:31-52 @ e74d2436 -/
def Opnd.packedSrc (o : Opnd) : Option (Nat × Bool) :=
  if !o.src16 || o.size != 16 then none
  else
    let base : Option Int :=
      if o.ty == .OPR_VGPR then some 0 else if o.ty == .OPR_SRC then some 256 else none
    match base with
    | none => none
    | some b =>
      let s := o.val - b
      if 0 ≤ s && s ≤ 127 then some (s.toNat, false)
      else if 128 ≤ s && s ≤ 255 then some ((s - 128).toNat, true)
      else none

/-- `packed_16bit_vgpr_dst`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.cpp:54-66 @ e74d2436 -/
def Opnd.packedDst (o : Opnd) : Option (Nat × Bool) :=
  if !o.dst16 || o.size != 16 || o.ty != .OPR_VGPR then none
  else if 0 ≤ o.val && o.val ≤ 127 then some (o.val.toNat, false)
  else if 128 ≤ o.val && o.val ≤ 255 then some ((o.val - 128).toNat, true)
  else none

/-- `to_register_ref()` is a VGPR: a sized field-bearing operand naming a packed 16-bit half or
a selector in its type's VGPR range (the emitter checks that the VGPR cases of
`to_register_ref` are exactly the `initialize_vgpr_reference` ranges).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.cpp:1933-1958 @ e74d2436 -/
def Opnd.regVgpr (o : Opnd) : Bool :=
  o.size != 0 && !o.fieldless &&
    (o.packedSrc.isSome || o.packedDst.isSome || o.vrefOf.isSome)

/-- The operand built by a constructor call. The packed constructor sets the byte mask of a
packed 16-bit VGPR half (0x3 low, 0xC high).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.cpp:614-820 @ e74d2436 -/
def OC.build (win : Nat) : OC → Opnd
  | .mk size ty v s16 d16 =>
    let o : Opnd := { ty := ty.eval win, size := size.eval win, val := v.eval win, src16 := s16,
                      dst16 := d16 }
    if o.packedMode && o.vrefOf.isSome then
      { o with bmask := if (toU64 o.val >>> 7) % 2 == 1 then 0xC else 0x3 }
    else o
  | .lit32 size v w =>
    let x := v.eval win % 2 ^ 32
    { ty := .OPR_SIMM32, size := size, val := if x < 2 ^ 31 then x else x - 2 ^ 32,
      widen := some w }
  | .lit64 size ty v is64 =>
    let x := toU64 (v.eval win)
    let lo : Int := (x % 2 ^ 32 : Nat)
    { ty := ty.eval win, size := size.eval win, val := if lo < 2 ^ 31 then lo else lo - 2 ^ 32,
      lit64 := some x, has64 := is64 }
  | .lit16 size ty v disp has =>
    { ty := ty.eval win, size := size.eval win, val := v.eval win,
      lit16 := if has then some (toU64 (disp.eval win) % 2 ^ 16) else none }

/-- The deferred selector error of an operand (the constructor's validation switch; the 64-bit
literal constructor validates nothing).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.cpp:614-812 @ e74d2436 -/
def Opnd.err (o : Opnd) : Option Err :=
  if o.lit64.isSome then none
  else match (selector o.ty).valid with
    | some v => if inRanges o.val v.iv then none else some v.err
    | none => none

/-- The first matching name pattern of a selector. -/
def patName (v size : Int) : List Pat → Option String
  | [] => none
  | .named x nm :: ps => if v == x then some nm else patName v size ps
  | .reg lo hi pfx :: ps =>
    if lo ≤ v && v ≤ hi then some (regName pfx (v - lo) size) else patName v size ps
  | .posInt lo hi :: ps =>
    if lo ≤ v && v ≤ hi then some (toString (v - lo)) else patName v size ps
  | .negInt lo hi :: ps =>
    if lo ≤ v && v ≤ hi then some (toString (-(v - lo + 1))) else patName v size ps

/-- `Operand::name()`: a 64-bit literal or 16-bit display value in hexadecimal, a packed 16-bit
half as `vN.l`/`vN.h`, `OPR_SIMM32` in hexadecimal, else the type's name patterns or the decimal
value. `reg_name` is the cdna4 one (`RjIsa.Decode.regName`, the same text).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/operand.cpp:17-24,856-1931 @ e74d2436 -/
def Opnd.name (o : Opnd) : String :=
  match o.has64, o.lit64 with
  | true, some v => "0x" ++ hexLower v
  | _, _ =>
    match o.lit16 with
    | some d => "0x" ++ hexLower d
    | none =>
      match o.packedSrc with
      | some (r, h) => "v" ++ toString r ++ (if h then ".h" else ".l")
      | none =>
        match o.packedDst with
        | some (r, h) => "v" ++ toString r ++ (if h then ".h" else ".l")
        | none =>
          if (selector o.ty).hex then "0x" ++ hexLower (o.val % 2 ^ 32).toNat
          else (patName o.val o.size (selector o.ty).pats).getD (toString o.val)

/-- Default values of the encoding-class members (`encodings.h` member initialisers): SDWA
selections `DWORD` (6), DPP row/bank masks 0xF, `dpp_fi_` 1, `sdwa_sdst_` 106, every other 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/encodings.h:578-602,664-684 @ e74d2436 -/
def Meta.default : Meta → Int
  | .sdwaSrc0Sel | .sdwaSrc1Sel | .sdwaDstSel => 6
  | .dppRowMask | .dppBankMask => 0xF
  | .dppFi => 1
  | .sdwaSdst => 106
  | _ => 0

/-- Index of a member in the state's member array. -/
def Meta.idx : Meta → Nat
  | .sdwaSrc0Sel => 0 | .sdwaSrc0Sext => 1 | .sdwaSrc0Neg => 2 | .sdwaSrc0Abs => 3
  | .sdwaSrc1Sel => 4 | .sdwaSrc1Sext => 5 | .sdwaSrc1Neg => 6 | .sdwaSrc1Abs => 7
  | .sdwaSrc0Opnd => 8 | .sdwaSrc1Opnd => 9 | .sdwaSrc0Fmt => 10 | .sdwaSrc1Fmt => 11
  | .sdwaDstSel => 12 | .sdwaDstUnused => 13 | .sdwaClamp => 14 | .sdwaOmod => 15
  | .sdwaSdst => 16 | .sdwaSd => 17 | .dppCtrl => 18 | .dppRowMask => 19 | .dppBankMask => 20
  | .dppBoundCtrl => 21 | .dppFi => 22 | .dpp8LaneSel => 23

/-- All members, in index order. -/
def Meta.all : List Meta :=
  [.sdwaSrc0Sel, .sdwaSrc0Sext, .sdwaSrc0Neg, .sdwaSrc0Abs, .sdwaSrc1Sel, .sdwaSrc1Sext,
   .sdwaSrc1Neg, .sdwaSrc1Abs, .sdwaSrc0Opnd, .sdwaSrc1Opnd, .sdwaSrc0Fmt, .sdwaSrc1Fmt,
   .sdwaDstSel, .sdwaDstUnused, .sdwaClamp, .sdwaOmod, .sdwaSdst, .sdwaSd, .dppCtrl,
   .dppRowMask, .dppBankMask, .dppBoundCtrl, .dppFi, .dpp8LaneSel]

/-- The C++ member name. -/
def Meta.cname : Meta → String
  | .sdwaSrc0Sel => "sdwa_src0_sel_" | .sdwaSrc0Sext => "sdwa_src0_sext_"
  | .sdwaSrc0Neg => "sdwa_src0_neg_" | .sdwaSrc0Abs => "sdwa_src0_abs_"
  | .sdwaSrc1Sel => "sdwa_src1_sel_" | .sdwaSrc1Sext => "sdwa_src1_sext_"
  | .sdwaSrc1Neg => "sdwa_src1_neg_" | .sdwaSrc1Abs => "sdwa_src1_abs_"
  | .sdwaSrc0Opnd => "sdwa_src0_operand_" | .sdwaSrc1Opnd => "sdwa_src1_operand_"
  | .sdwaSrc0Fmt => "sdwa_src0_format_" | .sdwaSrc1Fmt => "sdwa_src1_format_"
  | .sdwaDstSel => "sdwa_dst_sel_" | .sdwaDstUnused => "sdwa_dst_unused_"
  | .sdwaClamp => "sdwa_clamp_" | .sdwaOmod => "sdwa_omod_" | .sdwaSdst => "sdwa_sdst_"
  | .sdwaSd => "sdwa_sd_" | .dppCtrl => "dpp_ctrl_" | .dppRowMask => "dpp_row_mask_"
  | .dppBankMask => "dpp_bank_mask_" | .dppBoundCtrl => "dpp_bound_ctrl_" | .dppFi => "dpp_fi_"
  | .dpp8LaneSel => "dpp8_lane_sel_"

/-- Constructor state: operand slots, operand lists (slot indices), members, the accumulated
`required_isa_features_` and `omit_repeated_destination_sources_`. -/
structure St where
  slots : Array Opnd
  dst : List Nat := []
  src : List Nat := []
  ndst : Nat := 0
  nsrc : Nat := 0
  metas : Array Int := (Meta.all.map Meta.default).toArray
  feat : Nat := 0
  omitRep : Bool := false
  deriving Inhabited

/-- `amdgpu::true16_source_byte_mask(opsel, k)`: the high half (0xC) when bit `k` of `opsel` is
set, else the low half (0x3).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:742-744 @ e74d2436 -/
def true16Mask (opsel k : Nat) : Nat := if (opsel >>> k) % 2 == 1 then 0xC else 0x3

/-- One constructor action (as `RjIsa.Decode.St.step`, plus the wave-mask, feature, true16
byte-mask and repeated-source actions).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:264,273-275,280,316-347 @ e74d2436 -/
def St.step (win : Nat) (st : St) : Act → St
  | .init s oc | .set s oc => { st with slots := st.slots.setIfInBounds s (oc.build win) }
  | .dst i s => { st with dst := put st.dst i s }
  | .src i s => { st with src := put st.src i s }
  | .nsrc k => { st with nsrc := k }
  | .ndst k => { st with ndst := k }
  | .pushSrc s => { st with src := put st.src st.nsrc s, nsrc := st.nsrc + 1 }
  | .pushDst s => { st with dst := put st.dst st.ndst s, ndst := st.ndst + 1 }
  | .rmSrc s =>
    match removeFirst st.src st.nsrc s with
    | some l => { st with src := l, nsrc := st.nsrc - 1 }
    | none => st
  | .fieldless s =>
    { st with slots := st.slots.modify s fun o => { o with fieldless := true } }
  | .mset m v => { st with metas := st.metas.setIfInBounds m.idx (v.eval win) }
  | .metaSlot m s => { st with metas := st.metas.setIfInBounds m.idx (s + 1 : Nat) }
  | .role s r => { st with slots := st.slots.modify s fun o => { o with role := r } }
  | .laneFmt s f => { st with slots := st.slots.modify s fun o => { o with laneFmt := f } }
  | .bmask s v vg =>
    { st with slots := st.slots.modify s fun o =>
        let e := match vg with
          | some e => if o.decodedVgpr.isSome then e else v
          | none => v
        { o with bmask := toU64 (e.eval win) % 256 } }
  | .bmaskT16 s sel k m =>
    { st with slots := st.slots.modify s fun o =>
        let opsel := match sel with
          | some e => toU64 (e.eval win) % 2 ^ 32
          | none => toU64 o.val % 2 ^ 32
        { o with bmask := if o.isVgpr then true16Mask opsel k else m % 256 } }
  | .preserve s => { st with slots := st.slots.modify s fun o => { o with preserve := true } }
  | .waveMask s => { st with slots := st.slots.modify s fun o => { o with waveMask := true } }
  | .feat k => { st with feat := st.feat ||| k }
  | .omitRep => { st with omitRep := true }

/-- Run a constructor program. -/
def runProg (win : Nat) (nslots : Nat) (prog : Array Stmt) : St :=
  prog.foldl (fun st x => if x.g.holds win then st.step win x.a else st)
    { slots := Array.replicate nslots default }

/-- A member value. -/
def St.get (st : St) (m : Meta) : Int := st.metas.getD m.idx m.default

/-- The named field of a family's encoding struct, on the window at the struct. -/
def FamInfo.get (fi : FamInfo) (fwin : Nat) (name : String) : Nat :=
  match fi.fields.find? (·.1 == name) with
  | some (_, off, w) => field fwin off w
  | none => 0

/-- `validate_encoding` of an encoding class: VOP3P's unconditional 64-bit literal rejection,
the literal-support rejections over the first `nsrc` source fields, then the DPP/literal
combination over every source field. Classes without one accept every encoding.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/encodings.h:370-379,386-399,803-822,915-945 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/instruction.h:807 @ e74d2436 -/
def validateEncoding (fam : Fam) (mn : String) (fwin : Nat) (lit nsrc : Nat) :
    Except String Unit :=
  let fi := famInfo fam
  let enc := (fi.vsrcs.take nsrc).map (fi.get fwin)
  let all := fi.vsrcs.map (fi.get fwin)
  let src0 := fi.get fwin "src0"
  if fi.vpolicy && enc.contains 254 then .error "Vop3p does not support Literal64"
  else if lit % 2 == 0 && enc.contains 255 then .error (mn ++ " does not support 32-bit literals")
  else if (lit / 2) % 2 == 0 && enc.contains 254 then
    .error (mn ++ " does not support 64-bit literals")
  else if fi.vdpp && (src0 == 250 || src0 == 233 || src0 == 234) && all.contains 255 then
    .error "DPP and literal operands cannot be combined"
  else .ok ()

/-- The class mnemonic. -/
def Mn.eval (m : Mn) (win : Nat) : String :=
  match m with
  | .s x => x
  | .ite cnd a b => if cnd.holds win then a else b

/-- Run a decode factory's checks in order. -/
def factoryCheck (fam : Fam) (mn : String) (win : Nat) : List Chk → Except String Unit
  | [] => .ok ()
  | .validate lit nsrc :: cs => do
    validateEncoding fam mn win lit nsrc
    factoryCheck fam mn win cs
  | .fail g msg :: cs => if g.holds win then .error msg else factoryCheck fam mn win cs

end RjIsa.Decode.Cdna5
