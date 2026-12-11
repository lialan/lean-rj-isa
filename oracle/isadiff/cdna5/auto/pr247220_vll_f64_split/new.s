	.amdgcn_target "amdgcn-amd-amdhsa--gfx1250"
	.text
	.globl	f
	.p2align	7
	.type	f,@function
f:
	v_mov_b32_e32 v2, 0
	v_mov_b32_e32 v0, s2
	v_mov_b32_e32 v1, s3
	s_set_pc_i64 s[30:31]
.Lfunc_end0:
	.size	f, .Lfunc_end0-f
