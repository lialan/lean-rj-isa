-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Proofs.Pr247220
import RjIsa.Logic.Export.Cdna5.Gen.Pr247220_permlane16_uniform

/-!
# Exported gfx1250 goal: PR #247220 `permlane16_uniform`, from the V5 theorem

The exported region pair (`RjIsa.Logic.Export.Cdna5.Gen.Pr247220_permlane16_uniform`) is the
PERMLANE16 window of `RjIsa.Logic.Examples.Cdna5.Pr247220` at 0x1308 (`before false`, `after`).
-/

namespace RjIsa.Logic.Export.Cdna5.Proofs.Pr247220_permlane16_uniform

open RjIsa RjIsa.Logic RjIsa.Logic.Export.Cdna5 RjIsa.Logic.Export.Cdna5.Proofs.Pr247220
open RjIsa.Logic.Export.Cdna5.Gen.Pr247220_permlane16_uniform

/-- **The exported goal holds**, from `Pr247220.equivAt false`. -/
theorem goal_holds : goal :=
  goal_of_v5 (Examples.Cdna5.Pr247220.equivAt false oldBase newBase) rfl rfl (msb_f0 rfl)
    (lanes_cover 0) (progBefore false oldBase) (progAfter newBase) (by decide)

/-- **The keep-inactive clause holds**: `v0`-`v7` agree at the two exits on every lane. -/
theorem keep_holds : keep :=
  keep_of_v5 (Examples.Cdna5.Pr247220.equivAt false oldBase newBase) (msb_f0 rfl)
    (lanes_cover 0) (progBefore false oldBase) (progAfter newBase) (by decide)

end RjIsa.Logic.Export.Cdna5.Proofs.Pr247220_permlane16_uniform
