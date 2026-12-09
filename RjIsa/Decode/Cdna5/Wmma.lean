-- SPDX-License-Identifier: MIT
import RjIsa.Decode.Cdna5.Eval

/-!
# The 4-word WMMA-scale pair (hand port)

A VOP3P instruction with opcode 0x35 (`v_wmma_scale_*`) or 0x3A (`v_wmma_scale16_*`) in words
0-1 is the scale prefix of a matrix instruction in words 2-3 (VOP3P opcode 0x33, the
16x16x128 F8F6F4 WMMA, or 0x88, the 32x16x128 F4 WMMA). `decodeVWmmaScaleF32Vop3px2` checks the
pair (`isGfx1250WmmaScalePairValid`) and builds one 16-byte `VWmmaScaleF32Vop3px2`: a VOP3P
instruction over the matrix words (`inst_`) with the scale words' two scale sources added
(`scale_src0`, `scale_src1`), its mnemonic, operand sizes and modifiers chosen by the scale
and matrix opcodes. Its slots are

  0 `vdst`, 1 `src0`, 2 `src1`, 3 `src2`, 4 `scale_src0`, 5 `scale_src1`.

The emitter pins the source text (`tools/amdisa_lean/emit_cdna5.py`, `HANDPORT`).
-/

namespace RjIsa.Decode.Cdna5

open RjIsa.Decode.Cdna5.Gen

/-- A VOP3P field of the VOP3P struct at word `k` of a window. -/
def vop3pField (win k : Nat) (name : String) : Nat := (famInfo .vop3p).get (win >>> (32 * k)) name

/-- `isVop3pOp`: a VOP3P word 0 (bits 31:24 = 0xCC) with opcode `op`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/decoder.cpp:74-76 @ e74d2436 -/
def isVop3pOp (w op : Nat) : Bool := field w 24 8 == 0xCC && field w 16 8 == op

/-- `isGfx1250WmmaScaleSource`: an SGPR (0-105), the inline 0 (128) or a VGPR (256-511), an
even one below 511 for the 64-bit scale16 sources.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/decoder.cpp:78-86 @ e74d2436 -/
def wmmaScaleSource (sel : Nat) (scale16 : Bool) : Bool :=
  if sel ≤ 105 || sel == 128 then true
  else if sel < 256 || sel > 511 then false
  else !scale16 || ((sel - 256) % 2 == 0 && sel < 511)

/-- `isGfx1250WmmaScaleFormatPairLegal`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/decoder.cpp:88-100 @ e74d2436 -/
def wmmaFmtPairLegal (ma mb sa sb : Nat) : Bool :=
  if ma > 4 || mb > 4 || sa > 2 || sb > 2 then false
  else if sa == 0 && sb == 0 then true
  else if (sa != 0 && ma != 4) || (sb != 0 && mb != 4) then false
  else ma != 4 || mb != 4 || sa == sb

/-- `isGfx1250WmmaScalePairValid` on a 4-word window: the scale word's unused fields are zero
(`src2` 0x80 or LLVM's 0x100), the matrix word's negations and clamp are zero, legal scale
sources, and a legal matrix/scale format pair.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/decoder.cpp:102-125 @ e74d2436 -/
def wmmaPairValid (win : Nat) : Bool :=
  let s := vop3pField win 0
  let m := vop3pField win 2
  let scale16 := s "op" == 0x3A
  if s "vdst" != 0 || s "neg_hi" &&& 4 != 0 || s "opsel" &&& 2 != 0 || s "clamp" != 0 ||
      !(s "src2" == 0x80 || s "src2" == 0x100) || s "opsel_hi" &&& 2 != 0 || s "neg" &&& 4 != 0 ||
      m "neg_hi" &&& 3 != 0 || m "clamp" != 0 || m "neg" &&& 3 != 0 then false
  else if !wmmaScaleSource (s "src0") scale16 || !wmmaScaleSource (s "src1") scale16 then false
  else
    let ma := if m "op" == 0x88 then 4 else m "opsel"
    let mb := if m "op" == 0x88 then 4 else (m "opsel_hi_2" <<< 2) ||| m "opsel_hi"
    wmmaFmtPairLegal ma mb (s "neg" % 4) (s "neg_hi" % 4)

/-- `decodeVWmmaScaleF32Vop3px2`: the class, or the invalid-opcode error, of a WMMA-scale prefix
in word 0.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/decoder.cpp:226-235 @ e74d2436 -/
def wmmaClassify (w0 w1 w2 w3 : Nat) : Except String Nat :=
  if !(isVop3pOp w2 0x33 || isVop3pOp w2 0x88) then .error (invalidOpcode w0)
  else if !wmmaPairValid (w0 + 2 ^ 32 * (w1 + 2 ^ 32 * (w2 + 2 ^ 32 * w3))) then
    .error (invalidOpcode w0)
  else .ok cls_wmma

/-- `cdna5_scaled_wmma_is_scale16` (scale opcode 0x3A) and `cdna5_scaled_wmma_is_f4_32x16x128`
(matrix opcode 0x88), as expressions over the window.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p.cpp:64-70 @ e74d2436 -/
def wmmaScale16 : E := .eq (.f 16 8) (.c 0x3A)
def wmmaF4 : E := .eq (.f 80 8) (.c 0x88)

/-- The constructor: operand sizes from `cdna5_scaled_wmma_*_size_bits` (the matrix formats in
the matrix word's `op_sel`/`op_sel_hi`), the 64-bit scale16 VGPR scale sources, the operand lists
and the four VGPR-MSB roles.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p.cpp:81-106,6206-6251 @ e74d2436 -/
def wmmaProg : Array Stmt :=
  let dstSize : E := .ite wmmaF4 (.c 512) (.c 256)
  let scaleSize (v : E) : E := .ite (.land wmmaScale16 (.inR v [(256, 511)])) (.c 64) (.c 32)
  let one (a : Act) : Stmt := ⟨.c 1, a⟩
  #[one (.init 0 (.mk dstSize (.t .OPR_VGPR) (.f 64 8) false false)),
    one (.init 1 (.mk (.ite wmmaF4 (.c 512) (.matBits (.f 75 3) 16 128)) (.t .OPR_SRC_VGPR)
      (.f 96 9) false false)),
    one (.init 2 (.mk (.ite wmmaF4 (.c 256) (.matBits (.bor (.shl (.f 78 1) (.c 2)) (.f 123 2)) 16 128))
      (.t .OPR_SRC_VGPR) (.f 105 9) false false)),
    one (.init 3 (.mk dstSize (.t .OPR_SRC_VGPR_OR_INLINE) (.f 114 9) false false)),
    one (.init 4 (.mk (scaleSize (.f 32 9)) (.t .OPR_SRC_SIMPLE) (.f 32 9) false false)),
    one (.init 5 (.mk (scaleSize (.f 41 9)) (.t .OPR_SRC_SIMPLE) (.f 41 9) false false)),
    one (.dst 0 0), one (.src 0 1), one (.src 1 2), one (.src 2 3), one (.src 3 4),
    one (.src 4 5), one (.nsrc 5), one (.ndst 1),
    one (.role 0 .dst), one (.role 1 .src0), one (.role 2 .src1), one (.role 3 .src2)]

/-- `cdna5_scaled_wmma_mnemonic`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p.cpp:72-79 @ e74d2436 -/
def wmmaMnemonic (win : Nat) : String :=
  if wmmaF4.holds win then
    if wmmaScale16.holds win then "v_wmma_scale16_f32_32x16x128_f4"
    else "v_wmma_scale_f32_32x16x128_f4"
  else if wmmaScale16.holds win then "v_wmma_scale16_f32_16x16x128_f8f6f4"
  else "v_wmma_scale_f32_16x16x128_f8f6f4"

/-- `cdna5_matrix_fmt_name`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p.cpp:18-33 @ e74d2436 -/
def matrixFmtName : Nat → String
  | 0 => "MATRIX_FMT_FP8" | 1 => "MATRIX_FMT_BF8" | 2 => "MATRIX_FMT_FP6" | 3 => "MATRIX_FMT_BF6"
  | 4 => "MATRIX_FMT_FP4" | _ => "MATRIX_FMT_INVALID"

/-- `cdna5_matrix_scale_fmt_name`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p.cpp:35-46 @ e74d2436 -/
def matrixScaleFmtName : Nat → String
  | 0 => "MATRIX_SCALE_FMT_E8" | 1 => "MATRIX_SCALE_FMT_E5M3" | 2 => "MATRIX_SCALE_FMT_E4M3"
  | _ => "MATRIX_SCALE_FMT_INVALID"

/-- `VWmmaScaleF32Vop3px2::build_modifiers`: the matrix formats (not for the F4 WMMA), scale
rows, scale formats and reuse flags.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p.cpp:6253-6288 @ e74d2436 -/
def wmmaModifiers (win : Nat) : String :=
  let s := vop3pField win 0
  let m := vop3pField win 2
  let ma := m "opsel"
  let mb := (m "opsel_hi_2" <<< 2) ||| m "opsel_hi"
  (if m "op" != 0x88 then
      (if ma != 0 then " matrix_a_fmt:" ++ matrixFmtName ma else "") ++
        (if mb != 0 then " matrix_b_fmt:" ++ matrixFmtName mb else "")
    else "") ++
    (if s "opsel" % 2 == 1 then " matrix_a_scale:MATRIX_SCALE_ROW1" else "") ++
    (if s "opsel_hi" % 2 == 1 then " matrix_b_scale:MATRIX_SCALE_ROW1" else "") ++
    (if s "neg" % 4 != 0 then " matrix_a_scale_fmt:" ++ matrixScaleFmtName (s "neg" % 4) else "") ++
    (if s "neg_hi" % 4 != 0 then " matrix_b_scale_fmt:" ++ matrixScaleFmtName (s "neg_hi" % 4)
     else "") ++
    (if (s "opsel" >>> 2) % 2 == 1 then " matrix_a_reuse" else "") ++
    (if s "opsel_hi_2" != 0 then " matrix_b_reuse" else "")

end RjIsa.Decode.Cdna5
