// SPDX-License-Identifier: MIT
// The events and HWREG kernel of the Level B check (docs/ffi.md, "Events"; tools/ffi/ffi_kernels.py):
// two wave64 waves per workgroup, two workgroups. Each wave reads the hardware registers, writes
// MODE and TRAPSTS fields (and tries STATUS and HW_ID, which refuse), reads both clocks, runs the
// scalar control and cache maintenance instructions that report events (waits, sleep, priority,
// cache invalidations and writebacks, discards, an L2 writeback and invalidations, a wakeup, a
// message, a barrier), two SMEM accesses with a negative combined offset (undefined behavior:
// rocjitsu reports a diagnostic), then stores every read value to its row of `out` and ends
// with the stores outstanding (s_endpgm moves the wave to ENDING).
//
// Kernel arguments: in (u64), out (u64). Row of wave w (w = 2 * workgroup + wave in group):
// out[64 * w + k], k = 0..31: s10..s41 below.
//
// Build: clang -x assembler -target amdgcn-amd-amdhsa -mcpu=gfx950 -c, ld.lld -shared.

  .amdgcn_target "amdgcn-amd-amdhsa--gfx950"
  .text
  .globl ffi_events
  .p2align 8
  .type ffi_events,@function
ffi_events:
  s_load_dwordx4 s[4:7], s[0:1], 0x0
  s_mov_b32 m0, 0x5a5a
  s_waitcnt lgkmcnt(0)
  v_lshrrev_b32_e32 v1, 6, v0
  v_readfirstlane_b32 s8, v1
  s_lshl_b32 s9, s2, 1
  s_add_u32 s9, s9, s8
  s_lshl_b32 s9, s9, 8
  s_add_u32 s6, s6, s9
  s_addc_u32 s7, s7, 0
  v_mov_b32_e32 v2, 0
  // HWREG reads
  s_getreg_b32 s10, hwreg(HW_REG_MODE)
  s_getreg_b32 s11, hwreg(HW_REG_STATUS)
  s_getreg_b32 s12, hwreg(HW_REG_TRAPSTS)
  s_getreg_b32 s13, hwreg(HW_REG_HW_ID)
  s_getreg_b32 s14, hwreg(HW_REG_GPR_ALLOC)
  s_getreg_b32 s15, hwreg(HW_REG_LDS_ALLOC)
  s_getreg_b32 s16, hwreg(HW_REG_IB_STS)
  s_getreg_b32 s17, hwreg(HW_REG_SH_MEM_BASES)
  s_getreg_b32 s18, hwreg(HW_REG_TBA_LO)
  s_getreg_b32 s19, hwreg(HW_REG_TMA_HI)
  s_getreg_b32 s20, hwreg(HW_REG_XCC_ID)
  s_getreg_b32 s21, hwreg(HW_REG_HW_ID, 8, 4)
  // HWREG writes: MODE fields, TRAPSTS; STATUS (privileged) and HW_ID (read-only) refuse
  s_mov_b32 s22, 5
  s_setreg_b32 hwreg(HW_REG_MODE, 0, 4), s22
  s_setreg_imm32_b32 hwreg(HW_REG_MODE, 4, 4), 0x3
  s_getreg_b32 s23, hwreg(HW_REG_MODE)
  s_setreg_imm32_b32 hwreg(HW_REG_TRAPSTS, 0, 9), 0
  s_setreg_b32 hwreg(HW_REG_STATUS, 0, 1), s22
  s_setreg_b32 hwreg(HW_REG_HW_ID), s22
  s_getreg_b32 s24, hwreg(HW_REG_STATUS)
  s_setreg_b32 hwreg(HW_REG_MODE), s10
  s_getreg_b32 s25, hwreg(HW_REG_MODE)
  // clocks
  s_memtime s[26:27]
  s_memrealtime s[28:29]
  // events
  s_sleep 1
  s_setprio 2
  s_setprio 0
  s_nop 1
  s_icache_inv
  s_dcache_inv
  s_dcache_wb
  s_dcache_inv_vol
  s_dcache_wb_vol
  s_dcache_discard s[4:5], 0x40
  s_dcache_discard_x2 s[4:5], s9
  s_add_u32 s30, s4, 0x100
  s_addc_u32 s31, s5, 0
  s_dcache_discard s[30:31], -0x40
  s_load_dword s32, s[30:31], -0x4
  buffer_wbl2 sc0 sc1
  buffer_inv sc1
  buffer_inv sc0 sc1
  buffer_inv
  s_wakeup
  s_sendmsg sendmsg(MSG_GS_ALLOC_REQ)
  s_sethalt 0
  s_setkill 0
  s_ttracedata
  s_incperflevel 1
  s_decperflevel 1
  s_waitcnt lgkmcnt(0)
  s_barrier
  s_memtime s[34:35]
  s_getreg_b32 s33, hwreg(HW_REG_STATUS)
  s_getreg_b32 s36, hwreg(HW_REG_IB_STS)
  s_mov_b32 s37, m0
  s_mov_b32 s38, s8
  s_mov_b32 s39, s9
  s_getreg_b32 s40, hwreg(HW_REG_GPR_ALLOC, 0, 6)
  s_getreg_b32 s41, hwreg(HW_REG_TRAPSTS)
  // results
  v_mov_b32_e32 v10, s10
  v_mov_b32_e32 v11, s11
  v_mov_b32_e32 v12, s12
  v_mov_b32_e32 v13, s13
  v_mov_b32_e32 v14, s14
  v_mov_b32_e32 v15, s15
  v_mov_b32_e32 v16, s16
  v_mov_b32_e32 v17, s17
  v_mov_b32_e32 v18, s18
  v_mov_b32_e32 v19, s19
  v_mov_b32_e32 v20, s20
  v_mov_b32_e32 v21, s21
  v_mov_b32_e32 v22, s22
  v_mov_b32_e32 v23, s23
  v_mov_b32_e32 v24, s24
  v_mov_b32_e32 v25, s25
  v_mov_b32_e32 v26, s26
  v_mov_b32_e32 v27, s27
  v_mov_b32_e32 v28, s28
  v_mov_b32_e32 v29, s29
  v_mov_b32_e32 v30, s30
  v_mov_b32_e32 v31, s31
  v_mov_b32_e32 v32, s32
  v_mov_b32_e32 v33, s33
  v_mov_b32_e32 v34, s34
  v_mov_b32_e32 v35, s35
  v_mov_b32_e32 v36, s36
  v_mov_b32_e32 v37, s37
  v_mov_b32_e32 v38, s38
  v_mov_b32_e32 v39, s39
  v_mov_b32_e32 v40, s40
  v_mov_b32_e32 v41, s41
  global_store_dwordx4 v2, v[10:13], s[6:7]
  global_store_dwordx4 v2, v[14:17], s[6:7] offset:16
  global_store_dwordx4 v2, v[18:21], s[6:7] offset:32
  global_store_dwordx4 v2, v[22:25], s[6:7] offset:48
  global_store_dwordx4 v2, v[26:29], s[6:7] offset:64
  global_store_dwordx4 v2, v[30:33], s[6:7] offset:80
  global_store_dwordx4 v2, v[34:37], s[6:7] offset:96
  global_store_dwordx4 v2, v[38:41], s[6:7] offset:112
  s_endpgm
.Lffi_events_end:
  .size ffi_events, .Lffi_events_end - ffi_events

  .rodata
  .p2align 6
  .amdhsa_kernel ffi_events
    .amdhsa_group_segment_fixed_size 0
    .amdhsa_kernarg_size 16
    .amdhsa_user_sgpr_kernarg_segment_ptr 1
    .amdhsa_system_sgpr_workgroup_id_x 1
    .amdhsa_system_vgpr_workitem_id 0
    .amdhsa_next_free_vgpr 48
    .amdhsa_next_free_sgpr 48
    .amdhsa_accum_offset 48
    .amdhsa_reserve_vcc 1
  .end_amdhsa_kernel
