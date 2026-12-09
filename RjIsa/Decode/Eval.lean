-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Gen.Cdna4

/-!
# Interpreting the generated decoder tables

`E.eval` evaluates a generated expression on a 128-bit window; `runProg` executes a class's
constructor program and yields the operand objects with their construction-time setters (GPR
index role, lane inline-float format, register byte mask, byte preservation), the
destination/source lists and the encoding-class SDWA/DPP members (`Meta`); `factoryCheck` runs a
decode factory's rejections; `Opnd.name` prints an operand as rocjitsu's generated
`Operand::name()`.
-/

namespace RjIsa.Decode

open Gen.Cdna4

/-- The unsigned bit field at `off` of width `w` of a window. -/
def field (win : Nat) (off w : Nat) : Nat := (win >>> off) % 2 ^ w

/-- `field` on machine-sized arithmetic for widths below 63 (plan Phase 6, P80): `Nat.pow` runs
through GMP even for a small result, while a shift and a mask of a window below `2^63` stay on
scalars. The compiled code runs it (`field_csimp`). -/
def fieldFast (win off w : Nat) : Nat :=
  if w < 63 then (win >>> off) &&& ((1 <<< w) - 1) else (win >>> off) % 2 ^ w

@[csimp] theorem field_csimp : @field = @fieldFast := by
  funext win off w
  unfold field fieldFast
  split
  · rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  · rfl

/-- The masks `2^w - 1` for `w < 63`, built once. -/
def lowMasks : Array Nat := (Array.range 63).map fun w => 2 ^ w - 1

/-- `fieldFast` with the mask from `lowMasks`: the runtime's `Nat` left shift (`1 <<< w`) goes
through GMP even for a small result, so each field extraction allocated and freed a big number.
The compiled code runs it (`field_csimp_masks`, which replaces `field_csimp` for every caller
compiled after it). -/
def fieldMasked (win off w : Nat) : Nat :=
  if w < 63 then (win >>> off) &&& lowMasks.getD w 0 else (win >>> off) % 2 ^ w

@[csimp] theorem field_csimp_masks : @field = @fieldMasked := by
  funext win off w
  unfold field fieldMasked
  split
  · rename_i h
    have e : lowMasks.getD w 0 = 2 ^ w - 1 := by
      simp [lowMasks, Array.getD_eq_getD_getElem?, h]
    rw [e, Nat.and_two_pow_sub_one_eq_mod]
  · rfl

/-- Two's-complement 64-bit image of an integer. -/
def toU64 (x : Int) : Nat := (x % 2 ^ 64).toNat

/-- `toU64` without the GMP remainder by `2^64` for an integer already in `[0, 2^64)` (plan
Phase 6, P80); the compiled code runs it (`toU64_csimp`). -/
def toU64Fast (x : Int) : Nat := if 0 ≤ x ∧ x < 2 ^ 64 then x.toNat else (x % 2 ^ 64).toNat

@[csimp] theorem toU64_csimp : @toU64 = @toU64Fast := by
  funext x
  unfold toU64 toU64Fast
  split
  · rename_i h
    rw [Int.emod_eq_of_lt h.1 h.2]
  · rfl

/-- The integer of a 64-bit two's-complement image. -/
def ofU64 (n : Nat) : Int := if n < 2 ^ 63 then n else (n : Int) - 2 ^ 64

/-- Arithmetic shift right (floor division by `2^n`). -/
def ashr (a : Int) (n : Nat) : Int :=
  if 0 ≤ a then ((a.toNat >>> n : Nat) : Int) else -(((-a - 1).toNat >>> n : Nat) : Int) - 1

/-- C++ truth value. -/
def b2i (b : Bool) : Int := if b then 1 else 0

/-- Membership of `v` in a union of closed intervals. -/
def inRanges (v : Int) (rs : List (Nat × Nat)) : Bool :=
  rs.any fun r => (r.1 : Int) ≤ v && v ≤ (r.2 : Int)

/-- `amdgpu::dpp::dpp_ctrl_is_valid`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:498-509 @ e74d2436 -/
def dppCtrlValid (c : Nat) (wave bcast xmask : Bool) : Bool :=
  c ≤ 0xFF || (0x101 ≤ c && c ≤ 0x10F) || (0x111 ≤ c && c ≤ 0x11F) ||
    (0x121 ≤ c && c ≤ 0x12F) ||
    (wave && (c == 0x130 || c == 0x134 || c == 0x138 || c == 0x13C)) || c == 0x140 ||
    c == 0x141 || (bcast && (c == 0x142 || c == 0x143)) || (0x150 ≤ c && c ≤ 0x15F) ||
    (xmask && 0x160 ≤ c && c ≤ 0x16F)

/-- `cdna4_matrix_fmt_element_bits`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p.cpp:17-31 @ e74d2436 -/
def matElemBits (fmt : Nat) : Nat :=
  if fmt == 2 || fmt == 3 then 6 else if fmt == 4 then 4 else 8

/-- Evaluate an expression on a window.

`mfmaSrc2` adds `OPR_SRC_VGPR_OR_ACCVGPR_OR_CONST_ACC_MIN - VGPR_MIN = 768 - 256` to a VGPR
selector when `acc_cd` is set.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p.cpp:35-43 @ e74d2436 -/
def E.eval (win : Nat) : E → Int
  | .c v => v
  | .f off w => (field win off w : Nat)
  | .add a b => a.eval win + b.eval win
  | .sub a b => a.eval win - b.eval win
  | .mul a b => a.eval win * b.eval win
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
  | .inR a rs => b2i (inRanges (a.eval win) rs)
  | .dppValid a wave bcast xmask => b2i (dppCtrlValid (a.eval win).toNat wave bcast xmask)
  | .isDpp8 a =>
    let v := a.eval win
    b2i (v == 233 || v == 234)
  | .mfmaSrc2 v acc =>
    let x := v.eval win
    x + (if acc.eval win != 0 && 256 ≤ x && x ≤ 511 then 512 else 0)
  | .matBits fmt dim k => ((dim * k * matElemBits (fmt.eval win).toNat / 64 : Nat) : Int)

/-- A guard holds. -/
def E.holds (e : E) (win : Nat) : Bool := e.eval win != 0

/-- An operand object: type, `size_bits`, `encoding_value`, the fieldless flag, the literal
widening of `make_literal32`, and the construction-time setters: `vgpr_msb_role_`,
`lane_inline_float_format_`, `register_byte_mask_` (a `uint8_t`) and
`preserve_unwritten_bytes_`. A new operand object has the defaults; every cdna4 fieldless
operand has the capability triple `(false, false, false)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:513-516,552-558 @ e74d2436 -/
structure Opnd where
  ty : OprType
  size : Int
  val : Int
  fieldless : Bool := false
  widen : Option Widen := none
  role : Role := .none
  laneFmt : LaneFmt := .f16
  bmask : Nat := 0xF
  preserve : Bool := false
  deriving Inhabited, DecidableEq, Repr

/-- `decoded_vgpr()`: the VGPR (index, width) a field-bearing operand's selector names, from the
type's `initialize_vgpr_reference` ranges (AccVGPRs from 256); the width is
`max(1, size_bits / 32)`. `apply_fieldless_caps` clears it.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:375-380,535-539 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.cpp:27-253 @ e74d2436 -/
def Opnd.decodedVgpr (o : Opnd) : Option (Nat × Nat) :=
  if o.fieldless then none
  else match (selector o.ty).vref.find? (fun r => (r.1 : Int) ≤ o.val && o.val ≤ (r.2.1 : Int)) with
    | some (lo, _, base) => some ((o.val - lo).toNat + base, (max 1 (o.size.toNat / 32)) % 256)
    | none => none

/-- `is_vgpr()`: a field-bearing operand of a VGPR-capable type.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.cpp:252 @ e74d2436 -/
def Opnd.isVgpr (o : Opnd) : Bool := !o.fieldless && (selector o.ty).vgpr

/-- The operand built by a constructor call.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem.cpp:18-31 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.cpp:270-274 @ e74d2436 -/
def OC.build (win : Nat) : OC → Opnd
  | .mk size ty v =>
    let t := match ty with
      | .t t => t
      | .ite cnd a b => if cnd.holds win then a else b
    { ty := t, size := size.eval win, val := v.eval win }
  | .lit32 size v w =>
    let x := v.eval win % 2 ^ 32
    { ty := .OPR_SIMM32, size := size, val := if x < 2 ^ 31 then x else x - 2 ^ 32,
      widen := some w }
  | .smemOff =>
    -- SMEM is at word 0: soffset_en 14, imm 17, offset 32:21, soffset 57:7.
    if field win 14 1 != 0 then { ty := .OPR_SMEM_OFFSET, size := 32, val := field win 57 7 }
    else if field win 17 1 != 0 then { ty := .OPR_SIMM32, size := 32, val := field win 32 21 }
    else { ty := .OPR_SMEM_OFFSET, size := 32, val := field win 32 21 % 0x80 }

/-- The deferred selector error of an operand (`Operand::Operand` validation switch).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.cpp:27-253 @ e74d2436 -/
def Opnd.err (o : Opnd) : Option Err :=
  match (selector o.ty).valid with
  | some v => if inRanges o.val v.iv then none else some v.err
  | none => none

/-- `Operand::emit_encoding_error`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.cpp:21-39 @ e74d2436 -/
def Err.message : Err → String
  | .invalidSelector => "invalid operand selector"
  | .invalidScalarRegister => "invalid scalar register selector"
  | .invalidLane => "invalid lane selector"
  | .invalidExec => "invalid EXEC selector"
  | .invalidVgprSource => "invalid VGPR source selector"
  | .invalidScalarSource => "invalid scalar source selector"

/-- Lower-case hexadecimal digits of a natural number. -/
def hexLower (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

/-- `reg_name(prefix, reg_num, size_bits)`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.cpp:17-24 @ e74d2436 -/
def regName (pfx : String) (n : Int) (size : Int) : String :=
  let count := size.tdiv 32
  if count ≤ 1 then pfx ++ toString n
  else pfx ++ "[" ++ toString n ++ ":" ++ toString (n + count - 1) ++ "]"

/-- The first matching name pattern of a selector. -/
def patName (v size : Int) : List Pat → Option String
  | [] => none
  | .reg lo hi pfx :: ps =>
    if (lo : Int) ≤ v && v ≤ (hi : Int) then some (regName pfx (v - lo) size) else patName v size ps
  | .named x nm alt :: ps =>
    if v == (x : Int) then some (if size == 64 then alt else nm) else patName v size ps
  | .posInt lo hi :: ps =>
    if (lo : Int) ≤ v && v ≤ (hi : Int) then some (toString (v - lo)) else patName v size ps
  | .negInt lo hi :: ps =>
    if (lo : Int) ≤ v && v ≤ (hi : Int) then some (toString (-(v - lo + 1))) else patName v size ps

/-- `Operand::name()`. cdna4 constructors never build 64-bit or 16-bit literal operands, so
the `has_literal64_` and `has_literal16_display_` branches do not arise.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/operand.cpp:311-1301 @ e74d2436 -/
def Opnd.name (o : Opnd) : String :=
  match o.ty with
  | .OPR_HWREG | .OPR_LABEL | .OPR_SENDMSG | .OPR_SIMM16 | .OPR_SIMM4 | .OPR_SIMM8 =>
    toString o.val
  | .OPR_SIMM32 => "0x" ++ hexLower (o.val % 2 ^ 32).toNat
  | .OPR_WAITCNT =>
    let v := toU64 o.val
    let vm := (v % 16) ||| (((v >>> 14) % 4) <<< 4)
    let exp := (v >>> 4) % 8
    let lgkm := (v >>> 8) % 16
    s!"vmcnt({vm}) expcnt({exp}) lgkmcnt({lgkm})"
  | t => (patName o.val o.size (selector t).pats).getD (toString o.val)

/-- Default values of the encoding-class members (`encodings.h` member initialisers):
SDWA selections `DWORD` (6), DPP row/bank masks 0xF, `sdwa_sdst_` 106, every other member 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/encodings.h:600-620 @ e74d2436 -/
def Meta.default : Meta → Int
  | .sdwaSrc0Sel | .sdwaSrc1Sel | .sdwaDstSel => 6
  | .dppRowMask | .dppBankMask => 0xF
  | .sdwaSdst => 106
  | _ => 0

/-- Index of a member in the state's member array. -/
def Meta.idx : Meta → Nat
  | .sdwaSrc0Sel => 0 | .sdwaSrc0Sext => 1 | .sdwaSrc0Neg => 2 | .sdwaSrc0Abs => 3
  | .sdwaSrc1Sel => 4 | .sdwaSrc1Sext => 5 | .sdwaSrc1Neg => 6 | .sdwaSrc1Abs => 7
  | .sdwaSrc0Opnd => 8 | .sdwaSrc1Opnd => 9 | .sdwaSrc0Fmt => 10 | .sdwaSrc1Fmt => 11
  | .sdwaDstSel => 12 | .sdwaDstUnused => 13 | .sdwaClamp => 14 | .sdwaOmod => 15
  | .sdwaSdst => 16 | .sdwaSd => 17 | .dppCtrl => 18 | .dppRowMask => 19 | .dppBankMask => 20
  | .dppBoundCtrl => 21 | .dppFi => 22

/-- All members, in index order. -/
def Meta.all : List Meta :=
  [.sdwaSrc0Sel, .sdwaSrc0Sext, .sdwaSrc0Neg, .sdwaSrc0Abs, .sdwaSrc1Sel, .sdwaSrc1Sext,
   .sdwaSrc1Neg, .sdwaSrc1Abs, .sdwaSrc0Opnd, .sdwaSrc1Opnd, .sdwaSrc0Fmt, .sdwaSrc1Fmt,
   .sdwaDstSel, .sdwaDstUnused, .sdwaClamp, .sdwaOmod, .sdwaSdst, .sdwaSd, .dppCtrl,
   .dppRowMask, .dppBankMask, .dppBoundCtrl, .dppFi]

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

/-- Constructor state: operand slots, operand lists (slot indices) and members.
An SDWA operand pointer member holds its slot index plus one (0 is `nullptr`). -/
structure St where
  slots : Array Opnd
  dst : List Nat := []
  src : List Nat := []
  ndst : Nat := 0
  nsrc : Nat := 0
  metas : Array Int := (Meta.all.map Meta.default).toArray
  deriving Inhabited

/-- Store `v` at index `i`, extending with zeros. -/
def put (l : List Nat) (i v : Nat) : List Nat :=
  if i < l.length then l.set i v else l ++ List.replicate (i - l.length) 0 ++ [v]

/-- Remove the first occurrence of `s` among the first `n` entries. -/
def removeFirst (l : List Nat) (n s : Nat) : Option (List Nat) :=
  match l.take n |>.idxOf? s with
  | some i => some (l.eraseIdx i)
  | none => none

/-- One constructor action. `rmSrc` is the source-list removal loop of the generated
constructors (the FLAT scratch address, for example). The operand setters act on the slot's
current operand object; a later reassignment of the slot replaces the object and resets them.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/flat.cpp:39-49 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/operand.h:264,273-275,280,350 @ e74d2436 -/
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
  | .preserve s => { st with slots := st.slots.modify s fun o => { o with preserve := true } }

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

/-- `Mubuf::validate_encoding` and `Flat::validate_encoding`; the other encoding classes
accept every encoding.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/encodings.h:800-809,868-882 @ e74d2436 -/
def validateEncoding (fam : Fam) (mn : String) (fwin : Nat) : Except String Unit :=
  let fi := famInfo fam
  match fam with
  | .mubuf =>
    if fi.get fwin "lds" != 0 && !fi.ldsOk.holds fwin then .error (mn ++ " does not support LDS")
    else .ok ()
  | .flat =>
    let mask := fi.segMasks.getD (fi.get fwin "op") 0
    if (mask >>> fi.get fwin "seg") % 2 == 0 then .error (mn ++ " has an invalid segment")
    else .ok ()
  | _ => .ok ()

/-- The class mnemonic before the FLAT segment rename. -/
def Mn.eval (m : Mn) (win : Nat) : String :=
  match m with
  | .s x => x
  | .ite cnd a b => if cnd.holds win then a else b

/-- Run a decode factory's checks in order. -/
def factoryCheck (c : Cls) (win : Nat) : List Chk → Except String Unit
  | [] => .ok ()
  | .validate :: cs => do
    validateEncoding c.fam (c.mn.eval win) (win >>> (32 * c.instOff))
    factoryCheck c win cs
  | .fail g msg :: cs => if g.holds win then .error msg else factoryCheck c win cs

end RjIsa.Decode
