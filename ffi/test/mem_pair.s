// SPDX-License-Identifier: MIT
// The resident-page store/load kernel of the Level B memory check (docs/ffi.md, "Memory
// requests"; plan Phase 1, last paragraph): one wave64 workgroup per dispatch.
//
// Kernel arguments: buf (u64), out (u64), src (u64), n (u32). Lane l:
//   s_load_dword        s10 = n                                          (class 180)
//   v2 = l * 0x01010101 + n
//   flat_store_dword    buf[l] = v2                                      (class 1456, FLAT)
//   flat_load_dword     v6 = buf[l]                    the returned register (class 1448, FLAT)
//   global_store_dword  out[l] = v6                                      (class 1456, GLOBAL)
//   global_load_dword   v7 = out[l]                                      (class 1448, GLOBAL)
//   ds_write_b32        lds[l] = v6                                      (class 1241)
//   ds_read_b32         v8 = lds[l]
//   buffer_load_dword   v9 = src[l] through a raw buffer resource        (class 1374)
//   global_store_dword  out[64 + l] = v8, out[128 + l] = v9, out[192 + l] = v7
// Expected (tools/ffi/mem_pair.py): buf[l], out[l], out[64 + l], out[192 + l] and v6, v7, v8
// equal v2; out[128 + l] and v9 equal src[l].
//
// Build: clang -x assembler -target amdgcn-amd-amdhsa -mcpu=gfx950 -c, ld.lld -shared.

  .amdgcn_target "amdgcn-amd-amdhsa--gfx950"
  .text
  .globl mem_pair
  .p2align 8
  .type mem_pair,@function
mem_pair:
  s_load_dwordx2 s[4:5], s[0:1], 0x0
  s_load_dwordx2 s[6:7], s[0:1], 0x8
  s_load_dwordx2 s[8:9], s[0:1], 0x10
  s_load_dword s10, s[0:1], 0x18
  s_waitcnt lgkmcnt(0)
  v_lshlrev_b32_e32 v1, 2, v0
  v_mov_b32_e32 v3, 0x01010101
  v_mul_lo_u32 v2, v0, v3
  v_add_u32_e32 v2, s10, v2
  v_mov_b32_e32 v5, s5
  v_add_co_u32_e32 v4, vcc, s4, v1
  v_addc_co_u32_e32 v5, vcc, 0, v5, vcc
  flat_store_dword v[4:5], v2
  s_waitcnt vmcnt(0) lgkmcnt(0)
  flat_load_dword v6, v[4:5]
  s_waitcnt vmcnt(0) lgkmcnt(0)
  global_store_dword v1, v6, s[6:7]
  s_waitcnt vmcnt(0)
  global_load_dword v7, v1, s[6:7]
  ds_write_b32 v1, v6
  s_waitcnt vmcnt(0) lgkmcnt(0)
  ds_read_b32 v8, v1
  s_mov_b32 s12, s8
  s_and_b32 s13, s9, 0xffff
  s_mov_b32 s14, 0x1000
  s_mov_b32 s15, 0x00027000
  buffer_load_dword v9, v1, s[12:15], 0 offen
  s_waitcnt vmcnt(0) lgkmcnt(0)
  global_store_dword v1, v8, s[6:7] offset:256
  global_store_dword v1, v9, s[6:7] offset:512
  global_store_dword v1, v7, s[6:7] offset:768
  s_waitcnt vmcnt(0)
  s_endpgm
.Lmem_pair_end:
  .size mem_pair, .Lmem_pair_end - mem_pair

  .rodata
  .p2align 6
  .amdhsa_kernel mem_pair
    .amdhsa_group_segment_fixed_size 256
    .amdhsa_kernarg_size 32
    .amdhsa_user_sgpr_kernarg_segment_ptr 1
    .amdhsa_system_sgpr_workgroup_id_x 1
    .amdhsa_system_vgpr_workitem_id 0
    .amdhsa_next_free_vgpr 16
    .amdhsa_next_free_sgpr 16
    .amdhsa_accum_offset 16
    .amdhsa_reserve_vcc 1
  .end_amdhsa_kernel
