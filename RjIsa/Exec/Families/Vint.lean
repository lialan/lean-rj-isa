-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Cdna4

/-!
# Family U-VINT (plan §4 Phase 2): VALU integer, bit, move, carry, conditional and lane forms, VOPC compares and their VOP3 forms

Owned by the U-VINT unit. `table` maps a cdna4 class id to its form (`RjIsa.Exec.Cdna4.Form`);
`classes` lists exactly the ids `table` covers, all assigned to VINT in
`inventory/isa/cdna4/families.json` (`tools/inventory/families.py`). `RjIsa.Exec.Table` joins the families after the
pilot table and checks that the lists are disjoint and match the tables. Bodies and glue live in
their own modules (`RjIsa.Exec.Hand.Cdna4.*`, `RjIsa.Glue.*`) imported here; their per-class O1
budgets live in `tools/isarec/budgets/vint.json`.
-/

namespace RjIsa.Exec.Families.Vint

/-- The forms of this family. -/
def table : Nat → Option Cdna4.Form := fun _ => none

/-- The class ids `table` covers. -/
def classes : List Nat := []

end RjIsa.Exec.Families.Vint
