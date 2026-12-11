	.amdgcn_target "amdgcn-amd-amdhsa--gfx1250"
	.text
	.globl	f
	.p2align	7
	.type	f,@function
f:
	v_add_co_ci_u32_e64 v0, s3, v1, v0, s2
	s_set_pc_i64 s[30:31]
.Lfunc_end0:
	.size	f, .Lfunc_end0-f
