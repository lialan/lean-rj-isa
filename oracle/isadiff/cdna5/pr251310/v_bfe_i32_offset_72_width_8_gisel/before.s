	.text
	.globl	v_bfe_i32_offset_72_width_8
	.p2align	8
	.type	v_bfe_i32_offset_72_width_8,@function
v_bfe_i32_offset_72_width_8:
; %bb.0:
	s_wait_loadcnt_dscnt 0x0
	s_wait_kmcnt 0x0
	v_bfe_i32 v0, v0, 0x48, 8
	s_set_pc_i64 s[30:31]
.Lrj_func_end:
	.size	v_bfe_i32_offset_72_width_8, .Lrj_func_end-v_bfe_i32_offset_72_width_8
