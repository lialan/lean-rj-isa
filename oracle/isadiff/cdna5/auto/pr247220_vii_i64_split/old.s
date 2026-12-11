	.amdgcn_target "amdgcn-amd-amdhsa--gfx1250"
	.text
	.globl	f
	.p2align	7
	.type	f,@function
f:
	v_mov_b32_e32 v2, 0
	v_mov_b32_e32 v1, s3
	v_mov_b32_e32 v0, s2
	s_delay_alu instid0(VALU_DEP_2) | instskip(NEXT) | instid1(VALU_DEP_2)
	v_permlane16_b32 v1, v1, 1, 2
	v_permlane16_b32 v0, v0, 1, 2
	s_set_pc_i64 s[30:31]
.Lfunc_end0:
	.size	f, .Lfunc_end0-f
