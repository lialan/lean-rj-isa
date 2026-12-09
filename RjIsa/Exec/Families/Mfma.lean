-- SPDX-License-Identifier: MIT
import RjIsa.Exec.Gen.Cdna4.Mfma
import RjIsa.Exec.Hand.Cdna4.Mfma.Scale

/-!
# Family table: MFMA (unit p2-mfma)

The 68 cdna4 classes assigned to MFMA (`inventory/isa/cdna4/families.json`, ids 650-717): 66
generated from the ExecSpec (`RjIsa.Exec.Gen.Cdna4.Mfma`, `tools/exec_gen/mfma.py`: 38 dense
`V_MFMA_*`, 28 sparse `V_SMFMAC_*`) and the two block-scaled VOP3PX2 forms 716 and 717 by hand
(`RjIsa.Exec.Hand.Cdna4.Mfma`).
-/

namespace RjIsa.Exec.Families.Mfma

open RjIsa.Exec

/-- The forms of this family by class id. -/
def table : Nat → Option Cdna4.Form
  | 716 => some Hand.Cdna4.Mfma.vMfmaScaleF3216x16x128F8f6f4Vop3px2
  | 717 => some Hand.Cdna4.Mfma.vMfmaScaleF3232x32x64F8f6f4Vop3px2
  | c => Gen.Cdna4.Mfma.table c

/-- The class ids this family covers. -/
def classes : List Nat := Gen.Cdna4.Mfma.classes ++ [716, 717]

end RjIsa.Exec.Families.Mfma
