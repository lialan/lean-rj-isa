// SPDX-License-Identifier: MIT
// The VGPR indexing kernel of the Level B check (docs/ffi.md, "Register batch";
// tools/ffi/ffi_kernels.py): one wave64. S_SET_GPR_IDX_ON sets MODE.GPR_IDX_EN, the offset
// M0[7:0] and the operand roles M0[15:12]; v_mov_b32 then reads and writes the indexed VGPRs,
// which the request's register batch must hold (rocjitsu applies the index per operand role:
// amdgpu::apply_gpr_idx, vm/amdgpu/wavefront.h:1737-1753). Cases: an indexed source (offset 3),
// an indexed destination (offset 5), both (offset 2), an indexed destination on a partial EXEC
// (offset 4: the lanes outside EXEC keep the old value), and offset 0 with indexing on.
//
// Before the cases vK = 0x10000 * K + lane for K = 10..17, 20..27, 30..35, 40..47.
// Kernel arguments: in (u64, unused), out (u64). Row r is out[64 * r + lane]:
//   0: v1  = v[10 + 3]          1: v2  = v[14 + 0]       2: v20 (unchanged)   3: v25 = v11
//   4: v30 (unchanged)          5: v32 = v[10 + 2]       6: v40 (unchanged)
//   7: v44 = v12 on the lanes of EXEC 0x3C3C0FF0F0F0A5A5, unchanged on the others
//
// Build: clang -x assembler -target amdgcn-amd-amdhsa -mcpu=gfx950 -c, ld.lld -shared.

  .amdgcn_target "amdgcn-amd-amdhsa--gfx950"
  .text
  .globl ffi_gpr_idx
  .p2align 8
  .type ffi_gpr_idx,@function
ffi_gpr_idx:
  s_load_dwordx4 s[4:7], s[0:1], 0x0
  v_lshlrev_b32_e32 v3, 2, v0
  v_add_u32_e32 v10, 0xa0000, v0
  v_add_u32_e32 v11, 0xb0000, v0
  v_add_u32_e32 v12, 0xc0000, v0
  v_add_u32_e32 v13, 0xd0000, v0
  v_add_u32_e32 v14, 0xe0000, v0
  v_add_u32_e32 v15, 0xf0000, v0
  v_add_u32_e32 v16, 0x100000, v0
  v_add_u32_e32 v17, 0x110000, v0
  v_add_u32_e32 v20, 0x140000, v0
  v_add_u32_e32 v21, 0x150000, v0
  v_add_u32_e32 v22, 0x160000, v0
  v_add_u32_e32 v23, 0x170000, v0
  v_add_u32_e32 v24, 0x180000, v0
  v_add_u32_e32 v25, 0x190000, v0
  v_add_u32_e32 v26, 0x1a0000, v0
  v_add_u32_e32 v27, 0x1b0000, v0
  v_add_u32_e32 v30, 0x1e0000, v0
  v_add_u32_e32 v31, 0x1f0000, v0
  v_add_u32_e32 v32, 0x200000, v0
  v_add_u32_e32 v33, 0x210000, v0
  v_add_u32_e32 v34, 0x220000, v0
  v_add_u32_e32 v35, 0x230000, v0
  v_add_u32_e32 v40, 0x280000, v0
  v_add_u32_e32 v41, 0x290000, v0
  v_add_u32_e32 v42, 0x2a0000, v0
  v_add_u32_e32 v43, 0x2b0000, v0
  v_add_u32_e32 v44, 0x2c0000, v0
  v_add_u32_e32 v45, 0x2d0000, v0
  v_add_u32_e32 v46, 0x2e0000, v0
  v_add_u32_e32 v47, 0x2f0000, v0
  // indexed source, offset 3: v1 = v13
  s_mov_b32 s8, 3
  s_set_gpr_idx_on s8, gpr_idx(SRC0)
  v_mov_b32_e32 v1, v10
  s_set_gpr_idx_off
  // indexed destination, offset 5: v25 = v11
  s_mov_b32 s8, 5
  s_set_gpr_idx_on s8, gpr_idx(DST)
  v_mov_b32_e32 v20, v11
  s_set_gpr_idx_off
  // both, offset 2: v32 = v12
  s_mov_b32 s8, 2
  s_set_gpr_idx_on s8, gpr_idx(SRC0,DST)
  v_mov_b32_e32 v30, v10
  s_set_gpr_idx_off
  // indexed destination on a partial EXEC, offset 4: v44 = v12 on the lanes of EXEC
  s_mov_b64 s[10:11], exec
  s_mov_b32 s12, 0xf0f0a5a5
  s_mov_b32 s13, 0x3c3c0ff0
  s_mov_b64 exec, s[12:13]
  s_mov_b32 s8, 4
  s_set_gpr_idx_on s8, gpr_idx(DST)
  v_mov_b32_e32 v40, v12
  s_set_gpr_idx_off
  s_mov_b64 exec, s[10:11]
  // offset 0 with indexing on: v2 = v14
  s_mov_b32 s8, 0
  s_set_gpr_idx_on s8, gpr_idx(SRC0)
  v_mov_b32_e32 v2, v14
  s_set_gpr_idx_off
  s_waitcnt lgkmcnt(0)
  global_store_dword v3, v1, s[6:7]
  global_store_dword v3, v2, s[6:7] offset:256
  global_store_dword v3, v20, s[6:7] offset:512
  global_store_dword v3, v25, s[6:7] offset:768
  global_store_dword v3, v30, s[6:7] offset:1024
  global_store_dword v3, v32, s[6:7] offset:1280
  global_store_dword v3, v40, s[6:7] offset:1536
  global_store_dword v3, v44, s[6:7] offset:1792
  s_endpgm
.Lffi_gpr_idx_end:
  .size ffi_gpr_idx, .Lffi_gpr_idx_end - ffi_gpr_idx

  .rodata
  .p2align 6
  .amdhsa_kernel ffi_gpr_idx
    .amdhsa_group_segment_fixed_size 0
    .amdhsa_kernarg_size 16
    .amdhsa_user_sgpr_kernarg_segment_ptr 1
    .amdhsa_system_sgpr_workgroup_id_x 1
    .amdhsa_system_vgpr_workitem_id 0
    .amdhsa_next_free_vgpr 48
    .amdhsa_next_free_sgpr 16
    .amdhsa_accum_offset 48
    .amdhsa_reserve_vcc 1
  .end_amdhsa_kernel
