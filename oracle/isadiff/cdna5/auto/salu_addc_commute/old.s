	.amdgcn_target "amdgcn-amd-amdhsa--gfx1250"
	.text
	.globl	f
	.p2align	7
	.type	f,@function
f:
	s_add_co_u32 s0, s0, s1
	s_add_co_ci_u32 s2, s2, 0
	v_mov_b32_e32 v0, s2
	s_set_pc_i64 s[30:31]
.Lfunc_end0:
	.size	f, .Lfunc_end0-f
