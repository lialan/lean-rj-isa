-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Mfma
import RjArith.Api.MfmaFp

/-!
# Block-scaled MFMA (VOP3PX2), hand bodies

`V_MFMA_SCALE_F32_16X16X128_F8F6F4` (class 716) and `V_MFMA_SCALE_F32_32X32X64_F8F6F4`
(class 717): a `v_mfma_ld_scale_b32` prefix (words 0-1) carries the scale selectors and their
byte selects, the MFMA words (2-3) the matrix operands. Not generated: the entry is called
through a lambda that adds the scale arrays, and the body differs from the dense template in
order (the accumulator is resolved against the destination before its GPR indexing; operand
roles come from the operands) and in the scale reads.

The decoder admits only inline scale selectors 240-248 and VGPRs 256-511 (U27), and CBSZ/BLGP
at most 4 (the F8F6F4 formats), so the rejection below does not fire on a decoded instruction.
-/

namespace RjIsa.Exec.Hand.Cdna4.Mfma

open RjIsa.Operand RjIsa.Exec RjIsa.Exec.Cdna4 RjIsa.Glue.Mfma RjArith

/-- The `scale_selector` lambda: a VGPR selector (256 and above) gets M0 GPR indexing for the
operand's role.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:2285-2289 @ e74d2436 -/
def scaleSelectorP (c : WaveConfig) (o : Opnd) : Rd Nat :=
  if 256 ≤ o.ev then (256 + ·) <$> applyGprIdxP c (o.ev - 256) o.role else pure o.ev

/-- The scale byte select of `raw_words_`: bit `lo` of word 0 and bit `hi` of word 1.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:2292-2293 @ e74d2436 -/
def scaleByte (i : Decode.DecodedInst) (lo hi : Nat) : Nat :=
  ((i.words.getD 0 0).getLsbD lo).toNat ||| (((i.words.getD 1 0).getLsbD hi).toNat <<< 1)

/-- The block-scaled body: destination base, accumulator (`resolve_acc` on the unindexed
destination), GPR indexing of the destination, accumulator and sources with the operands'
roles, scale selectors and byte selects, the CBSZ/BLGP rejection, the 64 scales of each side
(`read_mfma_scale_e8m0`), then `exec_dense_fp_matrix<8, R, 64>` with the mixed-format register
counts and the scales as the entry's `scale_a`/`scale_b`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:2270-2317 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:2319-2366 @ e74d2436 -/
def scaleBody (c : WaveConfig) (entry : String) (m : Mirror) (result : Nat)
    (i : Decode.DecodedInst) (vdst src0 src1 src2 scale0 scale1 : Opnd) : Body := do
  let cbsz := fieldOf i "cbsz"
  let blgp := fieldOf i "blgp"
  let dst0 := dstBase vdst.ev (fieldOf i "acc_cd")
  let (s2, constAcc, ws) ← liftRd (resolveAccP c dst0 src2)
  let dst ← liftRd (mmaBaseP c dst0 vdst.role)
  let isReg := src2.decodedVgpr.isSome
  let s2 ← if isReg then liftRd (mmaBaseP c s2 src2.role) else pure s2
  let a ← liftRd (mmaBaseP c (srcBase src0.ev) src0.role)
  let b ← liftRd (mmaBaseP c (srcBase src1.ev) src1.role)
  let selA ← liftRd (scaleSelectorP c scale0)
  let selB ← liftRd (scaleSelectorP c scale1)
  let byteA := scaleByte i 11 27
  let byteB := scaleByte i 12 28
  if cbsz > 4 || blgp > 4 then
    return { writes := ws ++ [.error .unsupportedOperandValue] }
  let sa ← liftRd ((List.range 64).mapM fun l => readScaleE8m0P c selA l byteA)
  let sb ← liftRd ((List.range 64).mapM fun l => readScaleE8m0P c selB l byteB)
  let mode ← liftRd (getCell .mode)
  let elems (xs : List (BitVec 32)) : RjArith.Operand :=
    .ofElems (Vector.ofFn (n := 64) fun j => xs.getD j.val 0)
  execDense c entry m false 8 result false (flagsOvfl mode c.arithmeticFlags)
    (ctlFormats cbsz 0 blgp) dst a b s2 (if isReg then none else some (constAcc.setWidth 64))
    (BitVec.allOnes 64) (BitVec.allOnes 64) (registersFor cbsz) (registersFor blgp) ws
    (extra := [("scale_a", elems sa), ("scale_b", elems sb)])

/-- A block-scaled class (`Vop3pMfma`: VALU, VSKIP-affected): destination `vdst`, sources
`src0`, `src1`, `src2`, `scale_src0`, `scale_src1`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p.cpp:4769-4819 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/encodings.cpp:1044-1052 @ e74d2436 -/
def scaleForm (name entry : String) (m : Mirror) (result : Nat) : Form :=
  { name, isValu := true, isSalu := false, vskip := true
    body := fun c i srcs dsts =>
      scaleBody c entry m result i (opnd dsts 0) (opnd srcs 0) (opnd srcs 1) (opnd srcs 2)
        (opnd srcs 3) (opnd srcs 4) }

/-- `v_mfma_scale_f32_16x16x128_f8f6f4` (class 716).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:2270-2317 @ e74d2436 -/
def vMfmaScaleF3216x16x128F8f6f4Vop3px2 : Form :=
  scaleForm "v_mfma_scale_f32_16x16x128_f8f6f4" "rj_arith_v_mfma_scale_f32_16x16x128_f8f6f4_w64"
    RjArith.Api.rj_arith_v_mfma_scale_f32_16x16x128_f8f6f4_w64 4

/-- `v_mfma_scale_f32_32x32x64_f8f6f4` (class 717).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3p_exec.cpp:2319-2366 @ e74d2436 -/
def vMfmaScaleF3232x32x64F8f6f4Vop3px2 : Form :=
  scaleForm "v_mfma_scale_f32_32x32x64_f8f6f4" "rj_arith_v_mfma_scale_f32_32x32x64_f8f6f4_w64"
    RjArith.Api.rj_arith_v_mfma_scale_f32_32x32x64_f8f6f4_w64 16

end RjIsa.Exec.Hand.Cdna4.Mfma
