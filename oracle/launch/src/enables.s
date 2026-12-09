// SPDX-License-Identifier: MIT
// Synthetic gfx950 kernels for the launch-state check (docs/launch.md, "Fixtures"). Each kernel
// is a single s_endpgm: only the state before the first instruction matters. Together they enable
// every user and system SGPR, the work-item id VGPR components, kernarg preload, a private
// segment, LDS and every MODE field the descriptor initialises. The `raw_*` kernels carry
// hand-written kernel descriptors for KERNEL_CODE_PROPERTIES bits the gfx950 assembler refuses
// (private segment buffer, FLAT_SCRATCH_INIT) and for KERNEL_CODE_PROPERTIES = 0.
//
// Build: clang -x assembler -target amdgcn-amd-amdhsa -mcpu=gfx950 -c, ld.lld -shared.

  .amdgcn_target "amdgcn-amd-amdhsa--gfx950"
  .text

  .globl enables_all
  .p2align 8
  .type enables_all,@function
enables_all:
  s_endpgm
.Lenables_all_end:
  .size enables_all, .Lenables_all_end - enables_all

  .globl multiwave
  .p2align 8
  .type multiwave,@function
multiwave:
  s_endpgm
.Lmultiwave_end:
  .size multiwave, .Lmultiwave_end - multiwave

  .globl lds_full
  .p2align 8
  .type lds_full,@function
lds_full:
  s_endpgm
.Llds_full_end:
  .size lds_full, .Llds_full_end - lds_full

  .globl lds_over
  .p2align 8
  .type lds_over,@function
lds_over:
  s_endpgm
.Llds_over_end:
  .size lds_over, .Llds_over_end - lds_over

  .globl wgid_x_only
  .p2align 8
  .type wgid_x_only,@function
wgid_x_only:
  s_endpgm
.Lwgid_x_only_end:
  .size wgid_x_only, .Lwgid_x_only_end - wgid_x_only

  .globl raw_psb
  .p2align 8
  .type raw_psb,@function
raw_psb:
.Lraw_psb_start:
  s_endpgm
.Lraw_psb_end:
  .size raw_psb, .Lraw_psb_end - raw_psb

  .globl raw_legacy
  .p2align 8
  .type raw_legacy,@function
raw_legacy:
.Lraw_legacy_start:
  s_endpgm
.Lraw_legacy_end:
  .size raw_legacy, .Lraw_legacy_end - raw_legacy

  .globl raw_preload_bad
  .p2align 8
  .type raw_preload_bad,@function
raw_preload_bad:
.Lraw_preload_bad_start:
  s_endpgm
.Lraw_preload_bad_end:
  .size raw_preload_bad, .Lraw_preload_bad_end - raw_preload_bad

  .rodata

// Every assembler-accepted user SGPR (dispatch ptr, queue ptr, kernarg ptr, dispatch id,
// private segment size), two preloaded kernarg words from word 1, workgroup ids x/y/z, workgroup
// info, work-item ids x/y/z, a private segment, LDS, and nondefault MODE fields.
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
    .amdhsa_accum_offset 12
    .amdhsa_float_round_mode_32 1
    .amdhsa_float_round_mode_16_64 2
    .amdhsa_float_denorm_mode_32 0
    .amdhsa_float_denorm_mode_16_64 1
    .amdhsa_dx10_clamp 0
    .amdhsa_ieee_mode 0
    .amdhsa_fp16_overflow 1
  .end_amdhsa_kernel

// A 200-item workgroup: four waves, the last with 8 lanes; workgroup info, ids x only.
  .p2align 6
  .amdhsa_kernel multiwave
    .amdhsa_kernarg_size 16
    .amdhsa_user_sgpr_kernarg_segment_ptr 1
    .amdhsa_system_sgpr_workgroup_id_x 1
    .amdhsa_system_sgpr_workgroup_info 1
    .amdhsa_system_vgpr_workitem_id 0
    .amdhsa_next_free_vgpr 64
    .amdhsa_next_free_sgpr 96
    .amdhsa_accum_offset 64
  .end_amdhsa_kernel

// The whole 160 KiB of LDS (128 granules of 1280 bytes).
  .p2align 6
  .amdhsa_kernel lds_full
    .amdhsa_group_segment_fixed_size 163840
    .amdhsa_kernarg_size 8
    .amdhsa_user_sgpr_kernarg_segment_ptr 1
    .amdhsa_system_sgpr_workgroup_id_x 1
    .amdhsa_next_free_vgpr 8
    .amdhsa_next_free_sgpr 8
    .amdhsa_accum_offset 4
  .end_amdhsa_kernel

// One byte more than fits: admission rejects the packet (LdsCapacityExceeded).
  .p2align 6
  .amdhsa_kernel lds_over
    .amdhsa_group_segment_fixed_size 163841
    .amdhsa_kernarg_size 8
    .amdhsa_user_sgpr_kernarg_segment_ptr 1
    .amdhsa_next_free_vgpr 8
    .amdhsa_next_free_sgpr 8
    .amdhsa_accum_offset 4
  .end_amdhsa_kernel

// Workgroup id x only: with y and z disabled the x SGPR holds the flat workgroup id.
  .p2align 6
  .amdhsa_kernel wgid_x_only
    .amdhsa_kernarg_size 8
    .amdhsa_user_sgpr_kernarg_segment_ptr 1
    .amdhsa_system_sgpr_workgroup_id_x 1
    .amdhsa_system_vgpr_workitem_id 1
    .amdhsa_next_free_vgpr 8
    .amdhsa_next_free_sgpr 16
    .amdhsa_accum_offset 4
  .end_amdhsa_kernel

// Hand-written descriptors (kernel_descriptor_t, 64 bytes).
//   COMPUTE_PGM_RSRC1: VGPR granule [5:0], SGPR granule [9:6], modes [19:12], DX10 21, IEEE 23
//   COMPUTE_PGM_RSRC2: private segment 0, USER_SGPR_COUNT [5:1], wg id x/y/z 7/8/9, info 10,
//                      work-item id [12:11]
//   KERNEL_CODE_PROPERTIES: PSB 0, dispatch ptr 1, queue ptr 2, kernarg ptr 3, dispatch id 4,
//                           FLAT_SCRATCH_INIT 5, private segment size 6

// All seven user SGPRs (4 + 2 + 2 + 2 + 2 + 2 + 1 = 15), a 32-byte private segment, ids x and y,
// workgroup info, work-item ids x and y; 48 SGPRs, 16 VGPRs.
  .p2align 6
  .globl raw_psb.kd
  .type raw_psb.kd,@object
raw_psb.kd:
  .long 0
  .long 32
  .long 16
  .long 0
  .quad .Lraw_psb_start - . + 16
  .zero 20
  .long 3
  .long (1 | (5 << 6) | (3 << 16) | (3 << 18) | (1 << 21) | (1 << 23))
  .long (1 | (15 << 1) | (1 << 7) | (1 << 8) | (1 << 10) | (1 << 11))
  .short 0x7f
  .short 0
  .zero 4
  .size raw_psb.kd, 64

// KERNEL_CODE_PROPERTIES 0: the kernarg pointer goes to s[0:1] whatever USER_SGPR_COUNT says.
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
  .long (0 | (1 << 6))
  .long ((2 << 1) | (1 << 7))
  .short 0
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
  .long (0 | (1 << 6))
  .long ((4 << 1) | (1 << 7))
  .short 0x8
  .short 4
  .zero 4
  .size raw_preload_bad.kd, 64
