	.amdgcn_target "amdgcn-amd-amdhsa--gfx1250"
	.text
	.globl	f
	.p2align	7
	.type	f,@function
f:
	s_load_b32 s4, s[0:1], 0x10
	s_load_b32 s5, s[0:1], 0x14
	s_load_b64 s[8:9], s[0:1], 0x0
	v_mov_b32_e32 v1, 0
	s_wait_kmcnt 0x0
	v_mov_b32_e32 v2, s4
	v_mov_b32_e32 v3, s5
	global_store_b64 v1, v[2:3], s[8:9]
	s_set_pc_i64 s[30:31]
.Lfunc_end0:
	.size	f, .Lfunc_end0-f
