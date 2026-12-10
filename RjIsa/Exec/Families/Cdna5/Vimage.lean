-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form
import RjIsa.Mem.Cdna5.Tensor

/-!
# cdna5 family VIMAGE (Phase 8)

Owned by the p8-mem2 unit. `table` maps a cdna5 class id to its form (`RjIsa.Exec.Cdna5.Form`);
`classes` lists exactly the ids `table` covers, all assigned to VIMAGE in
`inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`). `RjIsa.Exec.Table` joins
the family tables (`families5`) and checks that the lists are disjoint and match the tables.

The two classes are the tensor DMA (`RjIsa.Mem.Cdna5.Tensor`): `TENSOR_LOAD_TO_LDS` (1447) and
`TENSOR_STORE_FROM_LDS` (1448), memory forms (`RjIsa.Mem.Cdna5.memForm`). Their bodies read the
descriptor groups and hand over the tensor request; the transfer itself is
`RjIsa.Mem.Cdna5.Tensor.resume`.
-/

namespace RjIsa.Exec.Families.Cdna5.Vimage

/-- The forms of this family, by cdna5 class id. -/
def table : Nat → Option RjIsa.Exec.Cdna5.Form
  | 1447 => some (RjIsa.Mem.Cdna5.Tensor.form false)
  | 1448 => some (RjIsa.Mem.Cdna5.Tensor.form true)
  | _ => none

/-- The class ids `table` covers. -/
def classes : List Nat := [1447, 1448]

end RjIsa.Exec.Families.Cdna5.Vimage
