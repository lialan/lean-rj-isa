-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Valu
import RjArith.Api.IntegerArith
import RjArith.Api.Register

/-!
# cdna5 family VINT (Phase 8)

Owned by the p8-vint unit. `table` maps a cdna5 class id to its form (`RjIsa.Exec.Cdna5.Form`);
`classes` lists exactly the ids `table` covers, all assigned to VINT in
`inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`). `RjIsa.Exec.Table` joins
the family tables (`families5`) and checks that the lists are disjoint and match the tables.

Covered: the walking-skeleton forms of classes 292 `v_mov_b32` (VOP1, `vMovB32Vop1`) and 597
`v_add_nc_u32` (VOP2, `vAddNcU32Vop2`), wave32, on the shared helpers of
`RjIsa.Exec.Families.Cdna5Valu`. Any VALU form exercises VGPR-MSB banking through its operands'
roles.
-/

namespace RjIsa.Exec.Hand.Cdna5

open RjIsa.Operand (failed execMaskP vgprWriteMaskP writeSccW)
open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjArith

/-- `VAddNcU32Vop2::execute_impl`: the DPP16/DPP8 modifier path is a model gap; otherwise
`execute_binary32` with `rj_arith_v_add_nc_u32_w32`, the CU flags and no modifiers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop2_exec.cpp:1402-1409 @ e74d2436 -/
def vAddNcU32Vop2 (c : WaveConfig) (src0Field : Nat) (vdst src0 vsrc1 : Opnd) : Body :=
  if isDppSrc0 src0Field then gap "v_add_nc_u32 DPP/DPP8 modifier path is not modeled"
  else executeBinary32 c "rj_arith_v_add_nc_u32_w32" RjArith.Api.rj_arith_v_add_nc_u32_w32
    c.arithmeticFlags 0 vdst src0 vsrc1

/-- `VMovB32Vop1::execute_impl`: the DPP16/DPP8 modifier path is a model gap; otherwise
`execute_move32`, which without SDWA (cdna5 has none) is `execute_unary32` with
`rj_arith_v_mov_b32_w32`, the CU flags and no modifiers.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop1_exec.cpp:31-37 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/shared/rj_arith_vector_exec.h:1087-1121 @ e74d2436 -/
def vMovB32Vop1 (c : WaveConfig) (src0Field : Nat) (vdst src0 : Opnd) : Body :=
  if isDppSrc0 src0Field then gap "v_mov_b32 DPP/DPP8 modifier path is not modeled"
  else executeUnary32 c "rj_arith_v_mov_b32_w32" RjArith.Api.rj_arith_v_mov_b32_w32
    c.arithmeticFlags 0 vdst src0

end RjIsa.Exec.Hand.Cdna5

namespace RjIsa.Exec.Families.Cdna5.Vint

open RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Hand.Cdna5

/-- The forms of this family, by cdna5 class id (the positions of the classes' callbacks in the
cdna5 dispatch table: `VMovB32Vop1` at 292, `VAddNcU32Vop2` at 597). Operands follow the
carrier's rocjitsu order: VOP1/VOP2 `srcs = [src0, (vsrc1)]`, `dsts = [vdst]`; the `src0` field
(word 0, bits 8:0) selects the DPP16/DPP8 modifier path.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:55 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:347 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:652 @ e74d2436 -/
def table : Nat → Option Cdna5.Form
  | 292 => some { name := "v_mov_b32", isValu := true, isSalu := false,
                  kernel := .body fun c i =>
                    vMovB32Vop1 c ((i.words.getD 0 0).toNat % 512) (opnd i.dsts 0)
                      (opnd i.srcs 0) }
  | 597 => some { name := "v_add_nc_u32", isValu := true, isSalu := false,
                  kernel := .body fun c i =>
                    vAddNcU32Vop2 c ((i.words.getD 0 0).toNat % 512) (opnd i.dsts 0)
                      (opnd i.srcs 0) (opnd i.srcs 1) }
  | _ => none

/-- The class ids `table` covers. -/
def classes : List Nat := [292, 597]

end RjIsa.Exec.Families.Cdna5.Vint
