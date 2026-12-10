-- SPDX-License-Identifier: MIT
import Lean

/-!
# Automated region proofs on gfx1250: the lane-comparison simp set

`auto5_lane` collects the rewrites `lane_equiv` (`RjIsa.Logic.Cdna5.Auto.Tactic`) runs on the
exit states of two generated programs: issue posts to `cellAfter`, the families' closed forms,
EXEC across plain issues, the region's entry.
-/

register_simp_attr auto5_lane
