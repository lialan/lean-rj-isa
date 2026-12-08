# Port-validation regions (oracle O2, plan Phase 0 item 6). Each section is `=== name processor`;
# gen_cases.py --assemble records it as instruction words in regions.json, so checking the port
# never runs an assembler.

=== salu_valu gfx950
s_add_u32 s4, s2, s3
s_addc_u32 s5, s0, s1
s_cselect_b32 s6, s4, s5
s_lshl_b64 s[8:9], s[4:5], 3
s_mul_i32 s10, s2, s3
s_bfe_u32 s11, s2, 0x80004
s_ff1_i32_b32 s19, s2
s_bcnt1_i32_b64 s20, s[0:1]
s_and_saveexec_b64 s[12:13], s[14:15]
v_add_u32 v2, v0, v1
v_sub_co_u32 v3, vcc, v0, v1
v_add_f32 v4, v0, v1
v_mul_f32 v5, v0, s2
v_fma_f32 v6, v0, v1, v4
v_max_f32 v7, v0, v1
v_cmp_gt_f32 vcc, v0, v1
v_cndmask_b32 v8, v1, v0, vcc
v_rcp_f32 v9, v0
v_cvt_f16_f32 v10, v0
v_pk_add_f16 v11, v0, v1
v_mad_u64_u32 v[12:13], s[16:17], v0, v1, v[2:3]
v_add_f64 v[14:15], v[0:1], v[4:5]
v_lshlrev_b32 v16, v1, v0
v_readfirstlane_b32 s18, v4
s_mov_b64 exec, s[12:13]
v_bfi_b32 v17, v0, v1, s2
v_mul_hi_u32 v18, v0, v1
v_sqrt_f32 v19, v1
v_exp_f32 v20, v0
v_cvt_i32_f32 v21, v0
v_med3_f32 v22, v0, v1, v4
v_dot2_f32_f16 v23, v0, v1, v4

=== mfma gfx950
v_mfma_f32_4x4x4_16b_f16 a[0:3], v[0:1], v[2:3], a[0:3]
v_accvgpr_read_b32 v4, a1
v_accvgpr_write_b32 a4, v5
v_mfma_f32_4x4x1_16b_f32 a[0:3], v6, v7, a[0:3]

=== memory gfx950
s_load_dwordx2 s[4:5], s[0:1], 0x0
s_load_dword s6, s[0:1], 0x8
s_waitcnt lgkmcnt(0)
global_load_dword v1, v0, s[4:5]
global_load_dwordx2 v[2:3], v0, s[4:5] offset:512
s_waitcnt vmcnt(0)
v_add_f32 v4, v1, v2
v_add_u32 v5, s6, v3
global_store_dword v0, v4, s[4:5] offset:256
global_atomic_add v6, v0, v5, s[4:5] offset:1024 sc0
flat_load_dword v7, v[8:9]
s_waitcnt vmcnt(0) lgkmcnt(0)
ds_write_b32 v10, v1
ds_write_b64 v10, v[2:3] offset:256
s_waitcnt lgkmcnt(0)
ds_read_b32 v12, v10 offset:4
ds_add_rtn_u32 v13, v10, v5 offset:512
ds_bpermute_b32 v11, v10, v1
s_waitcnt lgkmcnt(0)
global_store_dwordx2 v0, v[12:13], s[4:5] offset:2048
s_waitcnt vmcnt(0)

=== branch gfx950
s_mov_b32 s2, 0
v_mov_b32 v2, 0
loop:
s_add_u32 s2, s2, 1
v_add_u32 v2, v2, v0
s_cmp_lt_u32 s2, s3
s_cbranch_scc1 loop
v_cmp_lt_u32 vcc, v2, v1
s_and_saveexec_b64 s[4:5], vcc
s_cbranch_execz skip
v_mov_b32 v3, 42
v_add_u32 v2, v2, v3
skip:
s_or_b64 exec, exec, s[4:5]
s_cmp_eq_u32 s0, 0
s_cbranch_scc1 9
s_add_u32 s1, s1, 1
s_branch done
s_add_u32 s1, s1, 100
done:
s_sub_u32 s6, s1, s2
