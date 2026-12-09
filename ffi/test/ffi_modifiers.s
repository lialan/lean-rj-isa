// SPDX-License-Identifier: MIT
// The DPP/SDWA and V5 kernel of the Level B check (docs/ffi.md, "Modifier paths";
// tools/ffi/ffi_kernels.py): one wave64 workgroup.
//
// Part 1, DPP and SDWA on integer and float operations: DPP row_shr, row_shl, row_ror,
// row_mirror, row_bcast:15, wave_shr, quad_perm; bound_ctrl on and off; full, partial and zero
// row masks and a zero bank mask; SDWA byte and word source selects, sext, dst_sel byte/word/dword
// and dst_unused UNUSED_PAD, UNUSED_SEXT and UNUSED_PRESERVE, on VOP1, VOP2 and VOPC. The float
// multiply runs once writing every lane of EXEC and once with a partial row mask and no
// bound_ctrl, whose write mask differs from EXEC: in compatibility semantics (the default) that
// is mul_f32_compatibility_staged.
// Part 2, the before/after windows of docs/v5.md with their exact encodings and registers
// (#243196, #230701, #243098 test_126 and test_12, #241946, #248230; the divergent variants of
// #243196 and #230701, whose v_cmp results differ across lanes; #237629, v_pk_mov_b32), each on
// two values of the uniform condition registers, and the O2 loop loop_count (three trips) with
// its unrolled result. Both parts run with a full and with a partial EXEC.
//
// Kernel arguments: in (u64), out (u64). in: a[64] at 0, b[64] at 256, c[64] (floats) at 512,
// scalars at 768: s24..s27 (partial EXEC mask lo/hi, two condition values). Every result row is
// 64 lanes stored at the running pointer (s[22:23], 256 bytes per row); rows in program order
// (tools/ffi/ffi_kernels.py names them).
//
// Build: clang -x assembler -target amdgcn-amd-amdhsa -mcpu=gfx950 -c, ld.lld -shared.

  .amdgcn_target "amdgcn-amd-amdhsa--gfx950"

  // Store vR as the next row.
  .macro row r
    global_store_dword v20, \r, s[22:23]
    s_add_u32 s22, s22, 0x100
    s_addc_u32 s23, s23, 0
  .endm

  // A DPP/SDWA result: old value b in the destination, then the operation, then the row.
  .macro dpp_sdwa
    v_mov_b32_e32 v4, v2
    v_mov_b32_dpp v4, v1 row_shr:1 row_mask:0xf bank_mask:0xf bound_ctrl:1
    row v4
    v_mov_b32_e32 v4, v2
    v_add_u32_dpp v4, v1, v2 quad_perm:[3,2,1,0] row_mask:0xf bank_mask:0xf
    row v4
    v_mov_b32_e32 v4, v2
    v_mov_b32_dpp v4, v1 row_shr:3 row_mask:0x5 bank_mask:0x3
    row v4
    v_mov_b32_e32 v4, v2
    v_mov_b32_dpp v4, v1 quad_perm:[1,0,0,0] row_mask:0x0 bank_mask:0xf
    row v4
    v_mov_b32_e32 v4, v2
    v_add_f32_dpp v4, v3, v3 row_shl:1 row_mask:0xf bank_mask:0xf bound_ctrl:1
    row v4
    v_mov_b32_e32 v4, v2
    v_sub_f32_dpp v4, -v3, |v3| row_ror:4 row_mask:0xf bank_mask:0xf
    row v4
    v_mov_b32_e32 v4, v2
    v_max_i32_dpp v4, v1, v2 row_bcast:15 row_mask:0xa bank_mask:0xf
    row v4
    v_mov_b32_e32 v4, v2
    v_mov_b32_dpp v4, v1 wave_shr:1 row_mask:0xf bank_mask:0xf
    row v4
    v_mov_b32_e32 v4, v2
    v_mul_f32_dpp v4, v3, v1 row_mirror row_mask:0xf bank_mask:0xf bound_ctrl:1
    row v4
    v_mov_b32_e32 v4, v2
    v_mul_f32_dpp v4, v3, v1 row_shr:1 row_mask:0x5 bank_mask:0xf
    row v4
    v_mov_b32_e32 v4, v2
    v_xor_b32_dpp v4, v1, v2 row_shl:2 row_mask:0xf bank_mask:0x0
    row v4
    v_mov_b32_e32 v4, v2
    v_add_f32_dpp v4, v3, v1 row_mirror row_mask:0xc bank_mask:0x5
    row v4
    v_mov_b32_e32 v4, v2
    v_mov_b32_sdwa v4, v1 dst_sel:BYTE_1 dst_unused:UNUSED_PAD src0_sel:BYTE_0
    row v4
    v_mov_b32_e32 v4, v2
    v_add_u32_sdwa v4, v1, v2 dst_sel:WORD_1 dst_unused:UNUSED_PRESERVE src0_sel:BYTE_2 src1_sel:WORD_0
    row v4
    v_mov_b32_e32 v4, v2
    v_add_u32_sdwa v4, sext(v1), v2 dst_sel:DWORD dst_unused:UNUSED_PAD src0_sel:BYTE_3 src1_sel:BYTE_1
    row v4
    v_mov_b32_e32 v4, v2
    v_mul_f32_sdwa v4, v3, v3 dst_sel:WORD_0 dst_unused:UNUSED_SEXT src0_sel:WORD_1 src1_sel:DWORD
    row v4
    v_mov_b32_e32 v4, v2
    v_add_f16_sdwa v4, v3, -v1 dst_sel:WORD_1 dst_unused:UNUSED_PRESERVE src0_sel:WORD_1 src1_sel:WORD_0
    row v4
    v_mov_b32_e32 v4, v2
    v_sub_u32_sdwa v4, sext(v1), v2 dst_sel:BYTE_2 dst_unused:UNUSED_SEXT src0_sel:WORD_1 src1_sel:BYTE_0
    row v4
    v_cmp_gt_u32_sdwa vcc, v1, v2 src0_sel:BYTE_0 src1_sel:BYTE_0
    v_cndmask_b32_e32 v4, v1, v2, vcc
    row v4
    v_mov_b32_e32 v4, v2
    v_cvt_f32_ubyte0_sdwa v4, v1 dst_sel:DWORD dst_unused:UNUSED_PAD src0_sel:BYTE_2
    row v4
  .endm

  // The inputs of a V5 window: s0 = \cond, s1 = s26, s2 = s27, v0 = a, v1 = b, v2 = c.
  .macro v5_in cond
    s_mov_b32 s0, \cond
    s_mov_b32 s1, s26
    s_mov_b32 s2, s27
    v_mov_b32_e32 v0, v30
    v_mov_b32_e32 v1, v31
    v_mov_b32_e32 v2, v32
  .endm

  // s0 as a row (uniform).
  .macro row_s0
    v_mov_b32_e32 v5, s0
    row v5
  .endm

  .macro v5 cond
    // #243196 before, after
    v5_in \cond
    s_cmp_eq_u32 s0, 0
    s_cselect_b32 s0, -1, 0
    v_or_b32_e32 v0, s0, v0
    row v0
    v5_in \cond
    s_cmp_lg_u32 s0, 0
    s_cselect_b64 vcc, -1, 0
    v_cndmask_b32_e32 v0, -1, v0, vcc
    row v0
    // #230701 before, after
    v5_in \cond
    s_cmp_eq_u32 s0, 0
    s_cselect_b32 s0, 1, 0
    v_lshrrev_b32_e32 v0, 31, v0
    v_and_b32_e32 v0, s0, v0
    row v0
    v5_in \cond
    s_cmp_eq_u32 s0, 0
    v_lshrrev_b32_e32 v0, 31, v0
    s_cselect_b64 vcc, -1, 0
    v_cndmask_b32_e32 v0, 0, v0, vcc
    row v0
    // #243098 test_126 before, after
    v5_in \cond
    v_xor_b32_e32 v1, v0, v1
    v_xor_b32_e32 v0, v0, v2
    v_or_b32_e32 v0, v1, v0
    row v0
    v5_in \cond
    v_bitop3_b32 v0, v0, v2, v1 bitop3:0x7e
    row v0
    // #243098 test_12 before, after
    v5_in \cond
    v_bitop3_b32 v0, v0, v1, v0 bitop3:0xc
    row v0
    v5_in \cond
    v_bfi_b32 v0, v0, 0, v1
    row v0
    // #241946 before, after (live-out s0 and v0)
    v5_in \cond
    s_add_i32 s3, s2, 1
    s_cmp_ge_u32 s0, s1
    s_cselect_b32 s0, s3, s2
    v_mov_b32_e32 v0, s0
    row v0
    row_s0
    v5_in \cond
    s_cmp_ge_u32 s0, s1
    s_addc_u32 s0, s2, 0
    v_mov_b32_e32 v0, s0
    row v0
    row_s0
    // #248230 before, after (empty)
    v5_in \cond
    v_mov_b32_dpp v0, v1 quad_perm:[1,0,0,0] row_mask:0x0 bank_mask:0xf
    row v0
    v5_in \cond
    row v0
    // #243196 divergent before, after (v0 = a & 3, 0 in some lanes)
    v5_in \cond
    v_and_b32_e32 v0, 3, v0
    v_cmp_eq_u32_e32 vcc, 0, v0
    s_nop 1
    v_cndmask_b32_e64 v0, 0, -1, vcc
    v_or_b32_e32 v0, v0, v1
    row v0
    v5_in \cond
    v_and_b32_e32 v0, 3, v0
    v_cmp_ne_u32_e32 vcc, 0, v0
    s_nop 1
    v_cndmask_b32_e32 v0, -1, v1, vcc
    row v0
    // #230701 divergent before, after
    v5_in \cond
    v_and_b32_e32 v0, 3, v0
    v_cmp_eq_u32_e32 vcc, 0, v0
    v_lshrrev_b32_e32 v1, 31, v1
    s_nop 0
    v_cndmask_b32_e64 v0, 0, 1, vcc
    v_and_b32_e32 v0, v0, v1
    row v0
    v5_in \cond
    v_and_b32_e32 v0, 3, v0
    v_lshrrev_b32_e32 v1, 31, v1
    v_cmp_eq_u32_e32 vcc, 0, v0
    s_nop 1
    v_cndmask_b32_e32 v0, 0, v1, vcc
    row v0
    // #237629 before, after (v3 = b; live-out v0 and v1)
    v5_in \cond
    v_mov_b32_e32 v3, v31
    v_mov_b32_e32 v0, v3
    v_mov_b32_e32 v1, v2
    row v0
    row v1
    v5_in \cond
    v_mov_b32_e32 v3, v31
    v_pk_mov_b32 v[0:1], v[2:3], v[2:3] op_sel:[1,0]
    row v0
    row v1
    // loop_count with s4 = 3, then the same unrolled (live-out v1 and s3)
    v5_in \cond
    s_mov_b32 s4, 3
    s_mov_b32 s3, 0
  .Lloop_count\@:
    v_add_u32_e32 v1, v1, v2
    s_add_u32 s3, s3, s2
    s_sub_u32 s4, s4, 1
    s_cmp_lg_u32 s4, 0
    s_cbranch_scc1 .Lloop_count\@
    row v1
    v_mov_b32_e32 v5, s3
    row v5
    v5_in \cond
    v_add_u32_e32 v1, v1, v2
    v_add_u32_e32 v1, v1, v2
    v_add_u32_e32 v1, v1, v2
    s_add_u32 s3, s2, s2
    s_add_u32 s3, s3, s2
    row v1
    v_mov_b32_e32 v5, s3
    row v5
  .endm

  .text
  .globl ffi_modifiers
  .p2align 8
  .type ffi_modifiers,@function
ffi_modifiers:
  s_load_dwordx4 s[20:23], s[0:1], 0x0
  s_waitcnt lgkmcnt(0)
  v_lshlrev_b32_e32 v20, 2, v0
  global_load_dword v1, v20, s[20:21]
  global_load_dword v2, v20, s[20:21] offset:256
  global_load_dword v3, v20, s[20:21] offset:512
  s_load_dwordx4 s[24:27], s[20:21], 0x300
  s_waitcnt vmcnt(0) lgkmcnt(0)
  v_mov_b32_e32 v30, v1
  v_mov_b32_e32 v31, v2
  v_mov_b32_e32 v32, v3
  dpp_sdwa
  v5 0
  v5 s26
  // the same with a partial EXEC
  s_mov_b64 s[28:29], exec
  s_mov_b64 exec, s[24:25]
  v_mov_b32_e32 v1, v30
  v_mov_b32_e32 v2, v31
  v_mov_b32_e32 v3, v32
  dpp_sdwa
  v5 0
  v5 s26
  s_mov_b64 exec, s[28:29]
  s_endpgm
.Lffi_modifiers_end:
  .size ffi_modifiers, .Lffi_modifiers_end - ffi_modifiers

  .rodata
  .p2align 6
  .amdhsa_kernel ffi_modifiers
    .amdhsa_group_segment_fixed_size 0
    .amdhsa_kernarg_size 16
    .amdhsa_user_sgpr_kernarg_segment_ptr 1
    .amdhsa_system_sgpr_workgroup_id_x 1
    .amdhsa_system_vgpr_workitem_id 0
    .amdhsa_next_free_vgpr 40
    .amdhsa_next_free_sgpr 40
    .amdhsa_accum_offset 40
    .amdhsa_reserve_vcc 1
  .end_amdhsa_kernel
