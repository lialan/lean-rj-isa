	.text
	.globl	s_bfe_u32_offset_72_width_8
	.p2align	8
	.type	s_bfe_u32_offset_72_width_8,@function
s_bfe_u32_offset_72_width_8:
; %bb.0:
	s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1 ;  msbs: dst=0 src0=0 src1=0 src2=0
	s_mov_b64 s[64:65], 0
	v_nop
	global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE
	s_load_b96 s[0:2], s[4:5], 0x0 nv
	s_wait_kmcnt 0x0
	s_bfe_u32 s2, s2, 0x80048
	s_delay_alu instid0(SALU_CYCLE_1)
	v_dual_mov_b32 v0, 0 :: v_dual_mov_b32 v1, s2
	global_store_b32 v0, v1, s[0:1]
	s_endpgm
.Lrj_func_end:
	.size	s_bfe_u32_offset_72_width_8, .Lrj_func_end-s_bfe_u32_offset_72_width_8
