-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Families.Cdna5Form

/-!
# cdna5 family MEM_VSCRATCH (Phase 8)

Owned by the p8-mem2 unit. `table` maps a cdna5 class id to its form (`RjIsa.Exec.Cdna5.Form`);
`classes` lists exactly the ids `table` covers, all assigned to MEM_VSCRATCH in
`inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`). `RjIsa.Exec.Table` joins
the family tables (`families5`) and checks that the lists are disjoint and match the tables.

No class has a form yet.
-/

namespace RjIsa.Exec.Families.Cdna5.MemVscratch

/-- The forms of this family, by cdna5 class id. -/
def table : Nat → Option RjIsa.Exec.Cdna5.Form := fun _ => none

/-- The class ids `table` covers. -/
def classes : List Nat := []

end RjIsa.Exec.Families.Cdna5.MemVscratch
