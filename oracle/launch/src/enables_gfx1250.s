// SPDX-License-Identifier: MIT
// Synthetic gfx1250 kernels for the gfx1250 launch-state check (docs/launch.md, "gfx1250"). Each
// kernel is a single s_endpgm: only the state before the first instruction matters. Together
// they enable every user SGPR the gfx1250 assembler accepts, kernarg preload, the work-item id
// VGPR components, a private segment, LDS up to the 320 KiB of a CU, named barriers, large VGPR
// and SGPR counts and the MODE fields the descriptor initialises. Workgroup ids live in TTMP7-9
// on gfx1250 (rocjitsu `uses_ttmp_workgroup_ids`), so the system SGPR enables only set
// COMPUTE_PGM_RSRC2 bits. The `raw_*` kernels carry hand-written kernel descriptors.
//
// Build: clang -x assembler -target amdgcn-amd-amdhsa -mcpu=gfx1250 -c, ld.lld -shared.

  .amdgcn_target "amdgcn-amd-amdhsa--gfx1250"
  .text

  .macro endpgm_kernel name
  .globl \name
  .p2align 8
  .type \name,@function
\name:
  s_endpgm
  .size \name, . - \name
  .endm

  endpgm_kernel enables_all
  endpgm_kernel multiwave
  endpgm_kernel lds_full
  endpgm_kernel lds_over
  endpgm_kernel wgid_x_only
  endpgm_kernel named_barriers
  endpgm_kernel vgpr_max
  endpgm_kernel scratch_waves

  .globl raw_legacy
  .p2align 8
  .type raw_legacy,@function
raw_legacy:
.Lraw_legacy_start:
  s_endpgm
  .size raw_legacy, . - raw_legacy

  .globl raw_preload_bad
  .p2align 8
  .type raw_preload_bad,@function
raw_preload_bad:
.Lraw_preload_bad_start:
  s_endpgm
  .size raw_preload_bad, . - raw_preload_bad

  .rodata

// Every user SGPR the assembler accepts (dispatch ptr, queue ptr, kernarg ptr, dispatch id,
// private segment size), two preloaded kernarg words from word 1, workgroup ids x/y/z and info
// (TTMPs on gfx1250), work-item ids x/y/z, a private segment, LDS and nondefault MODE fields.
  .p2align 6
  .amdhsa_kernel enables_all
    .amdhsa_group_segment_fixed_size 4096
    .amdhsa_private_segment_fixed_size 48
    .amdhsa_kernarg_size 32
    .amdhsa_user_sgpr_dispatch_ptr 1
    .amdhsa_user_sgpr_queue_ptr 1
    .amdhsa_user_sgpr_kernarg_segment_ptr 1
    .amdhsa_user_sgpr_dispatch_id 1
    .amdhsa_user_sgpr_private_segment_size 1
    .amdhsa_user_sgpr_kernarg_preload_length 2
    .amdhsa_user_sgpr_kernarg_preload_offset 1
    .amdhsa_enable_private_segment 1
    .amdhsa_system_sgpr_workgroup_id_x 1
    .amdhsa_system_sgpr_workgroup_id_y 1
    .amdhsa_system_sgpr_workgroup_id_z 1
    .amdhsa_system_sgpr_workgroup_info 1
    .amdhsa_system_vgpr_workitem_id 2
    .amdhsa_next_free_vgpr 24
    .amdhsa_next_free_sgpr 40
    .amdhsa_float_round_mode_32 1
    .amdhsa_float_round_mode_16_64 2
    .amdhsa_float_denorm_mode_32 0
    .amdhsa_float_denorm_mode_16_64 1
    .amdhsa_fp16_overflow 1
  .end_amdhsa_kernel

// A 200-item workgroup: seven waves of 32, the last with 8 lanes; ids x only.
  .p2align 6
  .amdhsa_kernel multiwave
    .amdhsa_kernarg_size 16
    .amdhsa_user_sgpr_kernarg_segment_ptr 1
    .amdhsa_system_sgpr_workgroup_id_x 1
    .amdhsa_system_sgpr_workgroup_info 1
    .amdhsa_system_vgpr_workitem_id 0
    .amdhsa_next_free_vgpr 64
    .amdhsa_next_free_sgpr 96
  .end_amdhsa_kernel

// The whole 320 KiB of a CU's LDS.
  .p2align 6
  .amdhsa_kernel lds_full
    .amdhsa_group_segment_fixed_size 327680
    .amdhsa_kernarg_size 8
    .amdhsa_user_sgpr_kernarg_segment_ptr 1
    .amdhsa_system_sgpr_workgroup_id_x 1
    .amdhsa_next_free_vgpr 8
    .amdhsa_next_free_sgpr 8
  .end_amdhsa_kernel

// One byte more than fits: admission rejects the packet.
  .p2align 6
  .amdhsa_kernel lds_over
    .amdhsa_group_segment_fixed_size 327681
    .amdhsa_kernarg_size 8
    .amdhsa_user_sgpr_kernarg_segment_ptr 1
    .amdhsa_next_free_vgpr 8
    .amdhsa_next_free_sgpr 8
  .end_amdhsa_kernel

// Workgroup id x only, work-item ids x and y.
  .p2align 6
  .amdhsa_kernel wgid_x_only
    .amdhsa_kernarg_size 8
    .amdhsa_user_sgpr_kernarg_segment_ptr 1
    .amdhsa_system_sgpr_workgroup_id_x 1
    .amdhsa_system_vgpr_workitem_id 1
    .amdhsa_next_free_vgpr 8
    .amdhsa_next_free_sgpr 16
  .end_amdhsa_kernel

// Named barriers (COMPUTE_PGM_RSRC3 NAMED_BAR_CNT).
  .p2align 6
  .amdhsa_kernel named_barriers
    .amdhsa_kernarg_size 8
    .amdhsa_user_sgpr_kernarg_segment_ptr 1
    .amdhsa_system_sgpr_workgroup_id_x 1
    .amdhsa_named_barrier_count 3
    .amdhsa_next_free_vgpr 8
    .amdhsa_next_free_sgpr 8
  .end_amdhsa_kernel

// Every VGPR of a gfx1250 wave and the largest SGPR count.
  .p2align 6
  .amdhsa_kernel vgpr_max
    .amdhsa_kernarg_size 8
    .amdhsa_user_sgpr_kernarg_segment_ptr 1
    .amdhsa_system_sgpr_workgroup_id_x 1
    .amdhsa_next_free_vgpr 1024
    .amdhsa_next_free_sgpr 106
  .end_amdhsa_kernel

// A private segment over many waves: the per-wave scratch slots.
  .p2align 6
  .amdhsa_kernel scratch_waves
    .amdhsa_private_segment_fixed_size 64
    .amdhsa_kernarg_size 8
    .amdhsa_user_sgpr_kernarg_segment_ptr 1
    .amdhsa_enable_private_segment 1
    .amdhsa_system_sgpr_workgroup_id_x 1
    .amdhsa_next_free_vgpr 8
    .amdhsa_next_free_sgpr 8
  .end_amdhsa_kernel

// Hand-written descriptors (kernel_descriptor_t, 64 bytes).
//   COMPUTE_PGM_RSRC1: VGPR granule [5:0], modes [19:12]
//   COMPUTE_PGM_RSRC2: private segment 0, USER_SGPR_COUNT [5:1], wg id x/y/z 7/8/9, info 10,
//                      work-item id [12:11]
//   KERNEL_CODE_PROPERTIES: kernarg ptr 3, wavefront size 32 bit 10

// KERNEL_CODE_PROPERTIES 0 (only the wave32 bit): the kernarg pointer goes to s[0:1].
  .p2align 6
  .globl raw_legacy.kd
  .type raw_legacy.kd,@object
raw_legacy.kd:
  .long 0
  .long 0
  .long 8
  .long 0
  .quad .Lraw_legacy_start - . + 16
  .zero 20
  .long 0
  .long 0
  .long ((2 << 1) | (1 << 7))
  .short (1 << 10)
  .short 0
  .zero 4
  .size raw_legacy.kd, 64

// Kernarg preload of 4 words with only 2 user SGPRs after the kernarg pointer: malformed.
  .p2align 6
  .globl raw_preload_bad.kd
  .type raw_preload_bad.kd,@object
raw_preload_bad.kd:
  .long 0
  .long 0
  .long 32
  .long 0
  .quad .Lraw_preload_bad_start - . + 16
  .zero 20
  .long 0
  .long 0
  .long ((4 << 1) | (1 << 7))
  .short (0x8 | (1 << 10))
  .short 4
  .zero 4
  .size raw_preload_bad.kd, 64
