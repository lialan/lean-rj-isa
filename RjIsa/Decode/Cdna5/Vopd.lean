-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Cdna5.Eval

/-!
# VOPD and VOPD3 (hand port of the generated cdna5 `vopd.cpp`)

A dual-issue instruction carries two VALU operations, X and Y. VOPD (`word0[31:26] = 0x32`) is
two or three words: the X/Y opcodes, `srcx0`/`srcy0` selectors, VGPR `vsrc1`s and destinations
(the Y destination's low bit is the complement of the X one's), and a 32-bit literal word when a
source selects 255 or an operation is `fmaak`/`fmamk`. VOPD3 (`word0[31:24] = 0xCF`) is three
words with six-bit opcodes, source negations and VGPR `vsrc2`s (an SGPR wave mask for
`cndmask`). `Vopd::validate_encoding` rejects invalid opcodes, literal selectors and overlapping
VOPD3 destinations; the constructor builds eight operand objects, which `vopdState` models as
the slots of an `St`:

  0 `dstx_`, 1 `dsty_`, 2 `srcx0_`, 3 `srcx1_`, 4 `srcx2_`, 5 `srcy0_`, 6 `srcy1_`, 7 `srcy2_`.

The emitter pins the source text (`tools/amdisa_lean/emit_cdna5.py`, `HANDPORT`). The
constructor's `INVALID_VOPD_OPERANDS` bank-conflict flag is an instruction flag, not a decode
result, and is not modelled.
-/

namespace RjIsa.Decode.Cdna5

/-- The VOPD slot opcodes: `kVopd*` (the MRISA `V_DUAL_*` opcode values).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:19-44 @ e74d2436 -/
def vopdFmac : Nat := 0
def vopdFmaak : Nat := 1
def vopdFmamk : Nat := 2
def vopdMov : Nat := 8
def vopdCndmask : Nat := 9
def vopdBitop2 : Nat := 18
def vopdFmaF32 : Nat := 19
def vopdFmaF64 : Nat := 32

/-- `Vopd::op_name`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:68-124 @ e74d2436 -/
def vopdOpName : Nat → String
  | 0 => "v_dual_fmac_f32" | 1 => "v_dual_fmaak_f32" | 2 => "v_dual_fmamk_f32"
  | 3 => "v_dual_mul_f32" | 4 => "v_dual_add_f32" | 5 => "v_dual_sub_f32"
  | 6 => "v_dual_subrev_f32" | 7 => "v_dual_mul_dx9_zero_f32" | 8 => "v_dual_mov_b32"
  | 9 => "v_dual_cndmask_b32" | 10 => "v_dual_max_num_f32" | 11 => "v_dual_min_num_f32"
  | 16 => "v_dual_add_nc_u32" | 17 => "v_dual_lshlrev_b32" | 18 => "v_dual_bitop2_b32"
  | 19 => "v_dual_fma_f32" | 20 => "v_dual_sub_nc_u32" | 21 => "v_dual_lshrrev_b32"
  | 22 => "v_dual_ashrrev_i32" | 23 => "v_dual_max_i32" | 24 => "v_dual_min_i32"
  | 32 => "v_dual_fma_f64" | 33 => "v_dual_add_f64" | 34 => "v_dual_mul_f64"
  | 35 => "v_dual_max_num_f64" | 36 => "v_dual_min_num_f64"
  | _ => "v_dual_unknown"

/-- `Vopd::is_float64_op`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:192-203 @ e74d2436 -/
def vopdF64 (op : Nat) : Bool := 32 ≤ op && op ≤ 36

/-- `is_valid_opcode` with the four opcode masks (`kVopd{,3}{X,Y}OpcodeMask`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:46-53 @ e74d2436 -/
def vopdValidOp (op mask : Nat) : Bool := op < 64 && (mask >>> op) % 2 == 1

/-- Whether word 0 is VOPD3 (`word0 >> 24 == 0xCF`). -/
def isVopd3 (w0 : Nat) : Bool := w0 / 2 ^ 24 % 256 == 0xCF

/-- The decoded fields of a VOPD/VOPD3 window (words 0-2): opcodes, source selectors, VGPR
sources and destinations, negations. -/
structure VopdF where
  vopd3 : Bool
  opx : Nat
  opy : Nat
  srcx0 : Nat
  srcy0 : Nat
  vsrcx1 : Nat
  vsrcy1 : Nat
  vsrcx2 : Nat
  vsrcy2 : Nat
  vdstx : Nat
  vdsty : Nat
  negx : Nat
  negy : Nat
  /-- The XY literal word (`has_literal_`), word 2. -/
  lit : Option Nat
  deriving Inhabited

/-- The fields the constructor extracts.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:249-325 @ e74d2436 -/
def vopdFields (w0 w1 w2 : Nat) : VopdF :=
  if isVopd3 w0 then
    { vopd3 := true, opx := field w0 18 6, opy := field w0 12 6, srcx0 := field w0 0 9,
      srcy0 := field w1 0 9, negx := field w1 9 3, negy := field w1 12 3,
      vsrcx1 := field w1 16 8, vsrcx2 := field w1 24 8, vdstx := field w2 0 8,
      vsrcy1 := field w2 8 8, vsrcy2 := field w2 16 8, vdsty := field w2 24 8, lit := none }
  else
    let opx := field w0 22 4
    let opy := field w0 17 5
    let srcx0 := field w0 0 9
    let srcy0 := field w1 0 9
    let vdstx := field w1 24 8
    let hasLit := srcx0 == 255 || srcy0 == 255 || opx == vopdFmaak || opx == vopdFmamk ||
      opy == vopdFmaak || opy == vopdFmamk
    { vopd3 := false, opx := opx, opy := opy, srcx0 := srcx0, srcy0 := srcy0,
      vsrcx1 := field w0 9 8, vsrcy1 := field w1 9 8, vsrcx2 := 0, vsrcy2 := 0, vdstx := vdstx,
      vdsty := (field w1 17 7 <<< 1) ||| (1 - vdstx % 2), negx := 0, negy := 0,
      lit := if hasLit then some w2 else none }

/-- Instruction size in words: 3 for VOPD3 and for VOPD with a literal, else 2. -/
def vopdWords (w0 w1 : Nat) : Nat :=
  if isVopd3 w0 then 3 else if (vopdFields w0 w1 0).lit.isSome then 3 else 2

/-- `Vopd::validate_encoding`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:205-247 @ e74d2436 -/
def vopdValidate (w0 w1 w2 : Nat) : Except String Unit :=
  let f := vopdFields w0 w1 w2
  if f.vopd3 then
    if !vopdValidOp f.opx 0x0000001F007B0FF9 then .error "invalid VOPD3 X opcode"
    else if !vopdValidOp f.opy 0x0000000001FF0FF9 then .error "invalid VOPD3 Y opcode"
    else if f.srcx0 == 254 || f.srcx0 == 255 || f.srcy0 == 254 || f.srcy0 == 255 then
      .error "VOPD3 does not support literal selectors"
    else
      let xEnd := f.vdstx + (if vopdF64 f.opx then 2 else 1)
      let yEnd := f.vdsty + (if vopdF64 f.opy then 2 else 1)
      if f.vdstx < yEnd && f.vdsty < xEnd then .error "VOPD3 destination ranges overlap"
      else .ok ()
  else
    if !vopdValidOp f.opx 0x0000000000000FFF then .error "invalid VOPD X opcode"
    else if !vopdValidOp f.opy 0x0000000001F30FFF then .error "invalid VOPD Y opcode"
    else if f.srcx0 == 254 || f.srcy0 == 254 then .error "VOPD does not support 64-bit literals"
    else .ok ()

/-- `make_src0`: the literal (`OPR_SIMM32`) for selector 255 of a VOPD with a literal, else an
`OPR_SRC_SIMPLE` (VOPD3) or `OPR_SRC` (VOPD) source.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:55-60 @ e74d2436 -/
def vopdSrc0 (bits : Int) (vopd3 : Bool) (lit : Option Nat) (enc : Nat) : Opnd :=
  match lit with
  | some l =>
    if enc == 255 then
      { ty := .OPR_SIMM32, size := bits, val := if l < 2 ^ 31 then (l : Int) else (l : Int) - 2 ^ 32 }
    else { ty := if vopd3 then .OPR_SRC_SIMPLE else .OPR_SRC, size := bits, val := enc }
  | none => { ty := if vopd3 then .OPR_SRC_SIMPLE else .OPR_SRC, size := bits, val := enc }

/-- The sources one slot adds (`add_slot_sources`): `fmac` reads its destination;
`fma` three sources; `mov` one; `cndmask` its SGPR mask only in VOPD3 (VOPD reads VCC).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:466-495 @ e74d2436 -/
def vopdSlotSrcs (vopd3 : Bool) (op dst s0 s1 s2 : Nat) : List Nat :=
  if op == vopdFmac then [dst, s0, s1]
  else if op == vopdFmaF32 || op == vopdFmaF64 then [s0, s1, s2]
  else if op == vopdMov then [s0]
  else if op == vopdCndmask then (if vopd3 then [s0, s1, s2] else [s0, s1])
  else [s0, s1]

/-- The constructor state of a VOPD/VOPD3 window: the eight operand objects with their
GPR-index roles (`fmamk`'s `vsrc1` is the Src2 port), the VOPD3 `cndmask` wave mask, and the
operand lists of `init_operands`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:249-347,433-499 @ e74d2436 -/
def vopdState (w0 w1 w2 : Nat) : St :=
  let f := vopdFields w0 w1 w2
  let xb : Int := if vopdF64 f.opx then 64 else 32
  let yb : Int := if vopdF64 f.opy then 64 else 32
  let vg (b : Int) (v : Nat) (r : Role) : Opnd := { ty := .OPR_VGPR, size := b, val := v, role := r }
  let src2 (b : Int) (op v : Nat) : Opnd :=
    if f.vopd3 then
      if op == vopdCndmask then
        { ty := .OPR_SREG, size := 32, val := v, role := .src2, waveMask := true }
      else vg b v .src2
    else vg 32 0 .src2
  let r1 (op : Nat) : Role := if op == vopdFmamk then .src2 else .src1
  let slots : Array Opnd := #[
    vg xb f.vdstx .dst, vg yb f.vdsty .dst,
    { vopdSrc0 xb f.vopd3 f.lit f.srcx0 with role := .src0 }, vg xb f.vsrcx1 (r1 f.opx),
    src2 xb f.opx f.vsrcx2,
    { vopdSrc0 yb f.vopd3 f.lit f.srcy0 with role := .src0 }, vg yb f.vsrcy1 (r1 f.opy),
    src2 yb f.opy f.vsrcy2]
  let srcs := vopdSlotSrcs f.vopd3 f.opx 0 2 3 4 ++ vopdSlotSrcs f.vopd3 f.opy 1 5 6 7
  { slots := slots, dst := [0, 1], ndst := 2, src := srcs, nsrc := srcs.length }

/-- `std::format("{:0Nx}", v)`. -/
def hexPad (n v : Nat) : String :=
  let d := hexLower v
  String.ofList (List.replicate (n - d.length) '0') ++ d

/-- `Vopd::format_slot`: one operation's text.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:62-64,509-543 @ e74d2436 -/
def vopdSlotText (vopd3 : Bool) (op : Nat) (imm : Nat) (dst s0 s1 s2 : Opnd) : String :=
  let three := dst.name ++ ", " ++ s0.name ++ ", " ++ s1.name
  vopdOpName op ++ " " ++
    if op == vopdMov then dst.name ++ ", " ++ s0.name
    else if op == vopdCndmask then three ++ (if vopd3 then ", " ++ s2.name else "")
    else if op == vopdBitop2 then three ++ " bitop3:0x" ++ hexPad 2 (imm % 256)
    else if op == vopdFmaF32 || op == vopdFmaF64 then three ++ ", " ++ s2.name
    else if op == vopdFmaak then three ++ ", 0x" ++ hexPad 8 imm
    else if op == vopdFmamk then dst.name ++ ", " ++ s0.name ++ ", 0x" ++ hexPad 8 imm ++ ", " ++ s1.name
    else three

/-- The slot immediates (`src2_imm`): VOPD3 the `vsrc2` field (the `bitop2` truth table), VOPD
the literal for `fmaak`/`fmamk`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:433-458 @ e74d2436 -/
def vopdImm (f : VopdF) (op v : Nat) : Nat :=
  if f.vopd3 then v
  else if op == vopdFmaak || op == vopdFmamk then f.lit.getD 0 else 0

/-- `Vopd::disassemble`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:431 @ e74d2436 -/
def vopdDisasm (w0 w1 w2 : Nat) : String :=
  let f := vopdFields w0 w1 w2
  let st := vopdState w0 w1 w2
  let o (k : Nat) := st.slots.getD k default
  vopdSlotText f.vopd3 f.opx (vopdImm f f.opx f.vsrcx2) (o 0) (o 2) (o 3) (o 4) ++ " :: " ++
    vopdSlotText f.vopd3 f.opy (vopdImm f f.opy f.vsrcy2) (o 1) (o 5) (o 6) (o 7)

/-- The VOPD mnemonic (`mnemonic_storage_`): `x :: y`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vopd.cpp:427-428 @ e74d2436 -/
def vopdMnemonic (w0 w1 : Nat) : String :=
  let f := vopdFields w0 w1 0
  vopdOpName f.opx ++ " :: " ++ vopdOpName f.opy

end RjIsa.Decode.Cdna5
