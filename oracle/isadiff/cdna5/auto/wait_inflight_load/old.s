	.amdgcn_target "amdgcn-amd-amdhsa--gfx1250"
	.text
	.globl	f
	.p2align	7
	.type	f,@function
f:
	s_load_b64 s[4:5], s[0:1], 0x0
	v_mov_b32_e32 v0, s0
	v_mov_b32_e32 v0, s2
	s_wait_kmcnt 0x0
	s_delay_alu instid0(VALU_DEP_1)
	v_permlane16_b32 v0, v0, s4, s5
	s_set_pc_i64 s[30:31]
.Lfunc_end0:
	.size	f, .Lfunc_end0-f
