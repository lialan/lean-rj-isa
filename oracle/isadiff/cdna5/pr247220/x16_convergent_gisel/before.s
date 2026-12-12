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
	s_load_b96 s[0:2], s[4:5], 0x8 nv
	s_mov_b32 s3, 0x3ff
	s_wait_kmcnt 0x0
	v_dual_mov_b32 v1, s0 :: v_dual_bitop2_b32 v0, s3, v0 bitop3:0x40
	s_mov_b32 s0, exec_lo
	s_delay_alu instid0(VALU_DEP_1) | instskip(NEXT) | instid1(VALU_DEP_2)
	v_permlanex16_b32 v1, v1, s1, s2
	v_cmpx_eq_u32_e32 0, v0
	s_cbranch_execz .LBB142_2
	; %bb.1:                                ; %t
	s_load_b64 s[0:1], s[4:5], 0x0 nv
	v_mov_b32_e32 v0, 0
	s_wait_kmcnt 0x0
	global_store_b32 v0, v1, s[0:1]
	.LBB142_2:                              ; %f
	s_endpgm
.Lrj_func_end:
	.size	v_permlanex16_convergent, .Lrj_func_end-v_permlanex16_convergent
