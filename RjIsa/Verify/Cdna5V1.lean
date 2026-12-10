-- SPDX-License-Identifier: MIT
import RjIsa.Verify.Cdna5V1Base
import RjIsa.Verify.Cdna5VintFrame
import RjIsa.Verify.Cdna5VopdFrame

/-!
# V1 write frames of the cdna5 families (p8-v1)

The V1 proof status of the cdna5 paths: every family body writes only the cells its ExecSpec write
set declares, lanes outside `EXEC & vgpr_write_mask` and undeclared scalar words (SCC, VCC, EXEC)
keep their values at the callback boundary of `Table.forms5`, and the post-state factors through
the locked body's slice.

* `RjIsa.Verify.Cdna5V1Base`: reads write nothing, lane and scalar writes, the publication
  helpers, the DPP16/DPP8 template (`dppBody_frame`) and the boundary lemma `boundary_unchanged`.
* `RjIsa.Verify.Cdna5VintFrame`: VINT (`classes_frame`, `vint_unchanged`, `vint_inactive`, ...).
* `RjIsa.Verify.Cdna5VopdFrame`: VOPD (`classes_frame`, `vopd_unchanged`, `vopd_inactive`, ...).
* WMMA: `RjIsa.Verify.Cdna5Wmma` (`classes_frame`, `wmma_unchanged`, ...).
-/
