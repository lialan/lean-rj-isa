	.text
	.globl	v_permlanex16_convergent
	.p2align	8
	.type	v_permlanex16_convergent,@function
v_permlanex16_convergent:
	; %bb.0:
	s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1 ;  msbs: dst=0 src0=0 src1=0 src2=0
	s_mov_b64 s[64:65], 0
	v_nop
	global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE
	v_and_b32_e32 v0, 0x3ff, v0
	s_mov_b32 s0, exec_lo
	s_delay_alu instid0(VALU_DEP_1)
	v_cmpx_ne_u32_e32 0, v0
	s_cbranch_execz .LBB142_2
	; %bb.1:                                ; %t
	s_load_b96 s[0:2], s[4:5], 0x8 nv
	s_wait_kmcnt 0x0
	s_load_b64 s[2:3], s[4:5], 0x0 nv
	; kill: killed $sgpr4_sgpr5
	v_dual_mov_b32 v1, 0 :: v_dual_mov_b32 v0, s0
	s_wait_kmcnt 0x0
	global_store_b32 v1, v0, s[2:3]
	.LBB142_2:                              ; %f
	s_endpgm
.Lrj_func_end:
	.size	v_permlanex16_convergent, .Lrj_func_end-v_permlanex16_convergent
