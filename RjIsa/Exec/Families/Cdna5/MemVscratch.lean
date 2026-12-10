-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form
import RjIsa.Mem.Cdna5.FlatSpec

/-!
# cdna5 family MEM_VSCRATCH (Phase 8)

Owned by the p8-mem2 unit. `table` maps a cdna5 class id to its form (`RjIsa.Exec.Cdna5.Form`);
`classes` lists exactly the ids `table` covers, all assigned to MEM_VSCRATCH in
`inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`). `RjIsa.Exec.Table` joins
the family tables (`families5`) and checks that the lists are disjoint and match the tables.

Covered: all 24 classes, each the memory form of its descriptor
(`RjIsa.Mem.Cdna5.Flat.vscratch`, generated from the class bodies; `Flat.Spec.form`): loads
(sign-extending, D16), stores and the block load and store.
-/

namespace RjIsa.Exec.Families.Cdna5.MemVscratch

open RjIsa.Mem.Cdna5

/-- The forms of this family, by cdna5 class id. -/
def table (c : Nat) : Option RjIsa.Exec.Cdna5.Form := (Flat.vscratch c).map Flat.Spec.form

/-- The class ids `table` covers. -/
def classes : List Nat := Flat.vscratchClasses

end RjIsa.Exec.Families.Cdna5.MemVscratch
