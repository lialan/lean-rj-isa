	.amdgcn_target "amdgcn-amd-amdhsa--gfx1250"
	.text
	.globl	f
	.p2align	7
	.type	f,@function
f:
	v_dual_mov_b32 v9, v4 :: v_dual_bitop2_b32 v0, v1, v2 bitop3:0xc0
	s_delay_alu instid0(VALU_DEP_1)
	v_add_nc_u32_e32 v0, v0, v9
	s_set_pc_i64 s[30:31]
.Lfunc_end0:
	.size	f, .Lfunc_end0-f
