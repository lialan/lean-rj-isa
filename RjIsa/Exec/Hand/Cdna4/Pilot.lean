-- SPDX-License-Identifier: MIT
import RjIsa.Glue.Vector
import RjIsa.Perf.Vector
import RjArith.Api.ScalarInt
import RjArith.Api.FpBinary
import RjArith.Api.Register

/-!
# Pilot bodies (cdna4)

The four forms of the walking skeleton (plan unit 1e), ported from the generated cdna4 bodies:

| class | form | body |
|---|---|---|
| 127 | `s_add_u32` (SOP2) | `sAddU32Sop2` |
| 265 | `v_mov_b32` (VOP1) | `vMovB32Vop1` |
| 551 | `v_add_f32` (VOP2) | `vAddF32Vop2` |
| 805 | `v_add_f32` (VOP3) | `vAddF32Vop3` |

Each body takes the decoded operands (rocjitsu order: `srcs`, `dsts`) and the encoding fields it
reads. The DPP (`src0 = 250`) and SDWA (`src0 = 249`) modifier paths of the VOP1/VOP2 forms
(`execute_modifier_impl`: DPP plans and staging, SDWA source selection and byte placement) are
model gaps.
-/

namespace RjIsa.Exec.Hand.Cdna4

open RjIsa.Operand RjIsa.Exec RjIsa.Glue RjArith

/-- `SAddU32Sop2::execute_impl`: read both sources; stop after a failed read; call
`rj_arith_s_add_u32` with the CU flags; an error code reports `UnsupportedOperandValue`;
otherwise write the sum to `sdst` and the carry to SCC.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/sop2_exec.cpp:26-44 @ e74d2436 -/
def sAddU32Sop2 (c : WaveConfig) (ssrc0 ssrc1 sdst : Opnd) : Body := do
  let (a, wa) ← liftRd (readScalar32P c ssrc0)
  let (b, wb) ← liftRd (readScalar32P c ssrc1)
  if failed (wa ++ wb) then return { writes := wa ++ wb }
  let out? ← callMirror "rj_arith_s_add_u32" RjArith.Api.rj_arith_s_add_u32
    (.complete c.arithmeticFlags (some 0) none
      [("d", .ofWord (0 : BitVec 32)), ("a", .ofWord a), ("b", .ofWord b),
       ("scc", .ofWord (0 : BitVec 32))])
  match out? with
  | none => return { writes := wa ++ wb ++ [.error .unsupportedOperandValue] }
  | some out =>
    let ws ← liftRd (writeScalar32P c sdst (outWord out "d"))
    return { writes := wa ++ wb ++ ws ++ writeSccW (outWord out "scc" != 0) }

/-- `src0` encodings that select the DPP and SDWA modifier words (`amdgpu::SRC_DPP`,
`amdgpu::SRC_SDWA`).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop1_exec.cpp:31-33 @ e74d2436 -/
def isModifierSrc0 (src0 : Nat) : Bool := src0 == 250 || src0 == 249

/-- `VMovB32Vop1::execute_impl`: the DPP/SDWA modifier path is a model gap; otherwise
`execute_move32`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop1_exec.cpp:31-37 @ e74d2436 -/
def vMovB32Vop1 (c : WaveConfig) (src0Field : Nat) (vdst src0 : Opnd) : Body :=
  if isModifierSrc0 src0Field then gap "v_mov_b32 DPP/SDWA modifier path is not modeled"
  else executeMove32 c false vdst src0

/-- `VAddF32Vop2::execute_impl`: the DPP/SDWA modifier path is a model gap; an empty EXEC does
nothing; mode 3 (strict with FP status) reports `UnsupportedOperandValue` (the mode-2 rejections
need a DPP or SDWA `src0`); otherwise `execute_sdwa_binary32`, which without SDWA is
`execute_float_binary32` with `rj_arith_v_add_f32_w64`, the CU flags, no modifiers and
`rdna3 = true`. `lanes` is the publication-mask map of `executeFloatBinary32` (`id` in
production).

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop2_exec.cpp:81-103 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_sdwa_binary_exec.h:14-23 @ e74d2436 -/
def vAddF32Vop2 (c : WaveConfig) (src0Field : Nat) (vdst src0 vsrc1 : Opnd)
    (lanes : BitVec 64 → BitVec 64 := id) : Body := do
  if isModifierSrc0 src0Field then gap "v_add_f32 DPP/SDWA modifier path is not modeled"
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  if c.arithmeticFlags &&& semanticsMask == semStrictWithFpStatus then
    return { writes := [.error .unsupportedOperandValue] }
  executeFloatBinary32 c "rj_arith_v_add_f32_w64" RjArith.Api.rj_arith_v_add_f32_w64
    c.arithmeticFlags 0 vdst src0 vsrc1 true lanes

/-- The VOP3 source and output modifiers as rj-arith instruction flags: ABS/NEG of A and B,
OMOD and CLAMP.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:1144-1147 @ e74d2436 -/
def vop3Modifiers (abs neg omod clamp : Nat) : BitVec 64 :=
  (if abs % 2 == 1 then aluAbsA else 0) ||| (if abs / 2 % 2 == 1 then aluAbsB else 0) |||
  (if neg % 2 == 1 then aluNegA else 0) ||| (if neg / 2 % 2 == 1 then aluNegB else 0) |||
  BitVec.ofNat 64 (omod * aluOmod2.toNat) ||| (if clamp != 0 then aluClamp else 0)

/-- `VAddF32Vop3::execute_impl`: an empty EXEC does nothing; mode 3 reports
`UnsupportedOperandValue`; otherwise `execute_float_binary32` with the VOP3 modifiers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:1134-1151 @ e74d2436 -/
def vAddF32Vop3 (c : WaveConfig) (abs neg omod clamp : Nat) (vdst src0 src1 : Opnd) : Body := do
  let exec ← liftRd (execMaskP c)
  if exec == 0 then return { writes := [] }
  if c.arithmeticFlags &&& semanticsMask == semStrictWithFpStatus then
    return { writes := [.error .unsupportedOperandValue] }
  executeFloatBinary32 c "rj_arith_v_add_f32_w64" RjArith.Api.rj_arith_v_add_f32_w64
    c.arithmeticFlags (vop3Modifiers abs neg omod clamp) vdst src0 src1 true

end RjIsa.Exec.Hand.Cdna4
