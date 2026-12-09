-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Cdna4
import RjIsa.Glue.VfpConv

/-!
# U-VFP bodies: the shared pieces

The vocabulary the generated VFP bodies (`RjIsa.Exec.Gen.Cdna4.Vfp*`, `tools/exec_gen/vfp.py`)
and the hand-written ones are written in:

* `modifierGap`: the modifier dispatch of the VOP1/VOP2 bodies. A DPP (`src0 = 250`) or SDWA
  (`src0 = 249`) `src0` runs `execute_modifier_impl` (DPP plans and staging, SDWA selection and
  byte placement), a model gap. This is the only place the VFP bodies detect the modifier paths;
  after it, `inst_.src0 == SRC_DPP/SRC_SDWA` is false and the glue helpers take their non-SDWA
  branches.
* `rejectUnsupported` (the `reject` guard).
* in `RjIsa.Exec.Vfp` (no upstream counterpart): `fld`, an encoding field as the 64-bit
  value the C++ computes with; `u8`, `u32`, the implicit truncations of `uint8_t` and
  `unsigned` locals; `noOp`, an early `return`.
-/

namespace RjIsa.Exec.Vfp

open RjIsa.Operand

/-- An encoding field of a decoded instruction as a 64-bit value (0 when absent). -/
def fld (i : Decode.DecodedInst) (name : String) : BitVec 64 :=
  BitVec.ofNat 64 (Cdna4.fieldOf i name)

/-- A `uint8_t` local. -/
def u8 (x : BitVec 64) : BitVec 64 := x &&& 0xFF

/-- An `unsigned` (`uint32_t`) local. -/
def u32 (x : BitVec 64) : BitVec 64 := x &&& 0xFFFFFFFF

/-- An early `return`: nothing written. -/
def noOp : Body := pure { writes := [] }

end RjIsa.Exec.Vfp

namespace RjIsa.Exec.Hand.Cdna4.Vfp

open RjIsa.Operand RjIsa.Exec

/-- The modifier dispatch of the generated `execute` bodies: with DPP (`dpp`) and SDWA (`sdwa`)
encodings, a `src0` of `SRC_DPP` (250) or `SRC_SDWA` (249) selects `execute_modifier_impl`, which
is not modeled.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop1_exec.cpp:31-33 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/instruction_encoding.h:429-430 @ e74d2436 -/
def modifierGap (dpp sdwa : Bool) (src0 : Nat) : BodyM Unit :=
  if (dpp && src0 == 250) || (sdwa && src0 == 249) then
    gap "DPP/SDWA modifier path (execute_modifier_impl) is not modeled"
  else pure ()

/-- The `reject` guard: `report_instruction_execution_error(UnsupportedOperandValue)` and
`return`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/vop3_exec.cpp:1139-1143 @ e74d2436 -/
def rejectUnsupported : Body := pure { writes := [.error .unsupportedOperandValue] }

end RjIsa.Exec.Hand.Cdna4.Vfp
