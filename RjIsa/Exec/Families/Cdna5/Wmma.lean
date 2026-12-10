-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5.Gen.Wmma

/-!
# cdna5 family WMMA (Phase 8)

Owned by the p8-wmma unit. `table` maps a cdna5 class id to its form (`RjIsa.Exec.Cdna5.Form`);
`classes` lists exactly the ids `table` covers, all assigned to WMMA in
`inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`). `RjIsa.Exec.Table` joins
the family tables (`families5`) and checks that the lists are disjoint and match the tables.

Covered: all 41 WMMA classes. 39 are generated (`Gen.Wmma`, `tools/exec_gen/wmma.py`: the dense
WMMA and sparse SWMMAC templates, every legal F8F6F4 format pair through the mixed-format
controls); two are hand bodies: `V_WMMA_F64_16X16X4_F64` (1259, gfx1251) and the VOP3PX2
block-scaled `V_WMMA_SCALE*_F32_*` (1260, SCALE and SCALE16, both shapes).
-/

namespace RjIsa.Exec.Families.Cdna5.Wmma

open RjIsa.Exec RjIsa.Exec.Cdna5

/-- `V_WMMA_F64_16X16X4_F64` (class 1259, `VWmmaF6416x16x4F64Vop3p`): `Glue.Cdna5.Wmma.f64Body`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:3018-3064 @ e74d2436 -/
def f64Form : Form :=
  { name := "V_WMMA_F64_16X16X4_F64", isValu := true, isSalu := false
    kernel := .body Glue.Cdna5.Wmma.f64Body }

/-- `V_WMMA_SCALE_F32` (class 1260, `VWmmaScaleF32Vop3px2`, VOP3PX2): `Glue.Cdna5.Wmma.scaleBody`.

Upstream: emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5/vop3p_exec.cpp:3081-3209 @ e74d2436 -/
def scaleForm : Form :=
  { name := "V_WMMA_SCALE_F32", isValu := true, isSalu := false
    kernel := .body Glue.Cdna5.Wmma.scaleBody }

/-- The forms of this family, by cdna5 class id: the hand forms, then the generated table. -/
def table : Nat → Option RjIsa.Exec.Cdna5.Form
  | 1259 => some f64Form
  | 1260 => some scaleForm
  | c => Gen.Wmma.table c

/-- The class ids `table` covers. -/
def classes : List Nat := Gen.Wmma.classes ++ [1259, 1260]

end RjIsa.Exec.Families.Cdna5.Wmma
