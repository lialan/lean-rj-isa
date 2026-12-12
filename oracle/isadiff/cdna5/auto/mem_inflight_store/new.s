	.amdgcn_target "amdgcn-amd-amdhsa--gfx1250"
	.text
	.globl	f
	.p2align	7
	.type	f,@function
f:
	s_load_b64 s[4:5], s[0:1], 0x0
	s_setreg_imm32_b32 hwreg(HW_REG_MODE, 25, 1), 1
	s_load_b64 s[8:9], s[0:1], 0x10
	v_mov_b32_e32 v1, 0
	s_wait_kmcnt 0x0
	v_mov_b32_e32 v2, s4
	global_store_b32 v1, v2, s[8:9]
	s_set_pc_i64 s[30:31]
.Lfunc_end0:
	.size	f, .Lfunc_end0-f
