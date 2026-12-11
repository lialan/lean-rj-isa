	.amdgcn_target "amdgcn-amd-amdhsa--gfx1250"
	.text
	.globl	f
	.p2align	7
	.type	f,@function
f:
	v_cmp_gt_u32_e32 vcc_lo, v0, v1
	s_delay_alu instid0(VALU_DEP_1)
	v_add_co_ci_u32_e32 v0, vcc_lo, v1, v0, vcc_lo
	s_set_pc_i64 s[30:31]
.Lfunc_end0:
	.size	f, .Lfunc_end0-f
