	.text
	.globl	bfe_u32_arg_imm_arg
	.p2align	8
	.type	bfe_u32_arg_imm_arg,@function
bfe_u32_arg_imm_arg:
; %bb.0:
	s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1 ;  msbs: dst=0 src0=0 src1=0 src2=0
	s_mov_b64 s[64:65], 0
	v_nop
	global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE
	s_load_b128 s[0:3], s[4:5], 0x0 nv
	v_mov_b32_e32 v1, 0
	s_wait_kmcnt 0x0
	s_lshl_b32 s3, s3, 16
	s_delay_alu instid0(SALU_CYCLE_1) | instskip(NEXT) | instid1(SALU_CYCLE_1)
	s_or_b32 s3, 27, s3
	s_bfe_u32 s2, s2, s3
	s_delay_alu instid0(SALU_CYCLE_1)
	v_mov_b32_e32 v0, s2
	global_store_b32 v1, v0, s[0:1]
	s_endpgm
.Lrj_func_end:
	.size	bfe_u32_arg_imm_arg, .Lrj_func_end-bfe_u32_arg_imm_arg
