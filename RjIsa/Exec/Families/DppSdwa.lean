-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Cdna4

/-!
# Family U-DPPSDWA (plan §4 Phase 2): the 256 `execute_modifier_impl` paths (DPP, SDWA)

Owned by the U-DPPSDWA unit. `table` maps a cdna4 class id to its form (`RjIsa.Exec.Cdna4.Form`);
`classes` lists exactly the ids `table` covers. Modifier paths are not classes: the
dispatch for them is designed when U-DPPSDWA starts (after U-VINT/U-VFP). `RjIsa.Exec.Table` joins the families after the
pilot table and checks that the lists are disjoint and match the tables. Bodies and glue live in
their own modules (`RjIsa.Exec.Hand.Cdna4.*`, `RjIsa.Glue.*`) imported here; their per-class O1
budgets live in `tools/isarec/budgets/dppsdwa.json`.
-/

namespace RjIsa.Exec.Families.DppSdwa

/-- The forms of this family. -/
def table : Nat → Option Cdna4.Form := fun _ => none

/-- The class ids `table` covers. -/
def classes : List Nat := []

end RjIsa.Exec.Families.DppSdwa
