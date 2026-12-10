-- SPDX-License-Identifier: MIT
import RjIsa.Verify.Cdna5V1Base
import RjIsa.Verify.Cdna5VintFrame
import RjIsa.Verify.Cdna5VopdFrame
import RjIsa.Verify.Cdna5VfpFrameForms
import RjIsa.Verify.Cdna5V1Mem
import RjIsa.Verify.Cdna5V1Mem1
import RjIsa.Verify.Cdna5V1Mem2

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
* `RjIsa.Verify.Cdna5VfpFrame`, `RjIsa.Verify.Cdna5VfpFrameForms`: VFP (`classes_frame`,
  `vfp_unchanged`, `vfp_inactive`, `vfp_scc_vcc_exec`, `vfp_eq_slice`, ...).
* SALU, SCTRL, BARRIER (SOP1/SOPP): `RjIsa.Verify.Cdna5Scalar`, `RjIsa.Verify.Cdna5ScalarCtrl`.
* BARRIER (DS barrier arrives): `RjIsa.Verify.Cdna5V1Mem` (`barrier_ds_kframe`,
  `barrier_ds_unchanged`; memory request bodies write no cell, `vdsBody_frame`).
* MEM_VDS, MEM_SMEM, MEM_VBUFFER: `RjIsa.Verify.Cdna5V1Mem1` (`memvds_kframe`,
  `memsmem_kframe`, `memvbuffer_kframe`; `memvds_unchanged`, `memsmem_unchanged`,
  `memvbuffer_unchanged`: the forms change no cell at the callback boundary).
* MEM_VGLOBAL, MEM_VFLAT, MEM_VSCRATCH, VIMAGE: `RjIsa.Verify.Cdna5V1Mem2`
  (`spec_kframe`, `tensor_quiet`; `memvglobal_unchanged`, `memvflat_unchanged`,
  `memvscratch_unchanged`, `vimage_unchanged`).
* WMMA: `RjIsa.Verify.Cdna5Wmma` (`classes_frame`, `wmma_unchanged`, ...).
-/
