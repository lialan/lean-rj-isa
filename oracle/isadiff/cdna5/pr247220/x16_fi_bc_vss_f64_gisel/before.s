	.text
	.globl	v_permlanex16_b32_vss_fi_bc_f64
	.p2align	8
	.type	v_permlanex16_b32_vss_fi_bc_f64,@function
v_permlanex16_b32_vss_fi_bc_f64:
	; %bb.0:
	s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1 ;  msbs: dst=0 src0=0 src1=0 src2=0
	s_mov_b64 s[64:65], 0
	v_nop
	global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE
	s_clause 0x1
	s_load_b128 s[0:3], s[4:5], 0x0 nv
	s_load_b64 s[6:7], s[4:5], 0x10 nv
	s_wait_kmcnt 0x0
	v_dual_mov_b32 v0, s2 :: v_dual_mov_b32 v2, s2
	v_dual_mov_b32 v1, s3 :: v_dual_mov_b32 v3, s3
	s_delay_alu instid0(VALU_DEP_2) | instskip(SKIP_1) | instid1(VALU_DEP_3)
	v_permlanex16_b32 v0, v2, s6, s7 op_sel:[1,1]
	v_mov_b32_e32 v2, 0
	v_permlanex16_b32 v1, v3, s6, s7 op_sel:[1,1]
	global_store_b64 v2, v[0:1], s[0:1]
	s_endpgm
.Lrj_func_end:
	.size	v_permlanex16_b32_vss_fi_bc_f64, .Lrj_func_end-v_permlanex16_b32_vss_fi_bc_f64
