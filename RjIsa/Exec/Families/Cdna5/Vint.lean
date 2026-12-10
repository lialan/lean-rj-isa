-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5.Dpp
import RjIsa.Glue.Cdna5.VintVector
import RjArith.Api.IntegerArith
import RjArith.Api.Register

/-!
# cdna5 family VINT (Phase 8)

Owned by the p8-vint unit. `table` maps a cdna5 class id to its form (`RjIsa.Exec.Cdna5.Form`);
`classes` lists exactly the ids `table` covers, all assigned to VINT in
`inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`). `RjIsa.Exec.Table` joins
the family tables (`families5`) and checks that the lists are disjoint and match the tables.

Covered: classes 292 `v_mov_b32` (VOP1, `vMovB32Vop1`) and 597 `v_add_nc_u32` (VOP2,
`vAddNcU32Vop2`), wave32, with their DPP16/DPP8 modifier paths
(`RjIsa.Exec.Families.Cdna5.Dpp`). Any VALU form exercises VGPR-MSB banking through its
operands' roles.
-/

namespace RjIsa.Exec.Hand.Cdna5

open RjIsa.Operand.Cdna5 RjIsa.Exec RjIsa.Exec.Cdna5 RjArith

/-- `VAddNcU32Vop2::execute_impl`: `execute_binary32` with `rj_arith_v_add_nc_u32_w32`, the CU
flags and no modifiers; the DPP16/DPP8 selectors run the same call in `execute_modifier_impl`
on the staged `src0`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop2_exec.cpp:1402-1434 @ e74d2436 -/
def vAddNcU32Vop2 (c : WaveConfig) (i : Inst) : Body :=
  Hand.Cdna5.Dpp.body "v_add_nc_u32" {} c { cls := i.cls, words := i.words } i.srcs
    fun _ ss => Glue.Cdna5.executeBinary32 c "rj_arith_v_add_nc_u32_w32"
      Api.rj_arith_v_add_nc_u32_w32 c.arithmeticFlags 0 (opnd i.dsts 0) (srcAt ss 0) (srcAt ss 1)

/-- `VMovB32Vop1::execute_impl`: `execute_move32`; the DPP16/DPP8 selectors run the same call in
`execute_modifier_impl` on the staged `src0`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop1_exec.cpp:31-61 @ e74d2436 -/
def vMovB32Vop1 (c : WaveConfig) (i : Inst) : Body :=
  Hand.Cdna5.Dpp.body "v_mov_b32" {} c { cls := i.cls, words := i.words } i.srcs
    fun _ ss => Glue.Cdna5.executeMove32 c (opnd i.dsts 0) (srcAt ss 0)

end RjIsa.Exec.Hand.Cdna5

namespace RjIsa.Exec.Families.Cdna5.Vint

open RjIsa.Exec RjIsa.Exec.Cdna5 RjIsa.Exec.Hand.Cdna5

/-- The forms of this family, by cdna5 class id (the positions of the classes' callbacks in the
cdna5 dispatch table: `VMovB32Vop1` at 292, `VAddNcU32Vop2` at 597). Operands follow the
carrier's rocjitsu order: VOP1/VOP2 `srcs = [src0, (vsrc1)]`, `dsts = [vdst]`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:55 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:347 @ e74d2436
Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/execution_backend_exec.cpp:652 @ e74d2436 -/
def table : Nat → Option Cdna5.Form
  | 292 => some { name := "v_mov_b32", isValu := true, isSalu := false,
                  kernel := .body vMovB32Vop1 }
  | 597 => some { name := "v_add_nc_u32", isValu := true, isSalu := false,
                  kernel := .body vAddNcU32Vop2 }
  | _ => none

/-- The class ids `table` covers. -/
def classes : List Nat := [292, 597]

end RjIsa.Exec.Families.Cdna5.Vint
