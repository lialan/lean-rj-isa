	.amdgcn_target "amdgcn-amd-amdhsa--gfx1250"
	.text
	.globl	f
	.p2align	7
	.type	f,@function
f:
	s_cmp_gt_u32 s1, s0
	s_cselect_b32 s0, s0, s1
	v_mov_b32_e32 v0, s0
	s_set_pc_i64 s[30:31]
.Lfunc_end0:
	.size	f, .Lfunc_end0-f
