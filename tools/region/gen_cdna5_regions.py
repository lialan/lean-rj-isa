# SPDX-License-Identifier: MIT
"""The gfx1250 O2 region corpus (docs/machine.md, "O2 region oracle, cdna5"): regions of gfx1250
assembly and their cases (`gen.py --arch cdna5`).

A region is assembled once (`gen.py --arch cdna5 assemble`, llvm-mc -mcpu=gfx1250) and placed at
the recorder's code PC (0x100000); a trap handler region is placed at TBA (0x200000). A case gives
the pre-state overrides on the seed's background (registers, MODE, wait counters, sleep), the
memory setup (overrides, injected VM outcomes), the counter releases before a step, the cluster
(placement and multicast delivery steps), the step budget and whether a trap handler is
installed. The full corpus runs every case with SEEDS seeds; the fixtures run the first seed.

The wave is wave32: VGPR values are lists of 32 lanes; EXEC and VCC are 64-bit raw values whose
low half is the lane mask. VGPR-MSB banks: MODE[19:12] holds a two-bit bank per operand role
(dst@12, src0@14, src1@16, src2@18); `s_set_vgpr_msb` takes the same selectors as a byte (src0
1:0, src1 3:2, src2 5:4, dst 7:6). Physical VGPR = encoded register + 256 x bank, continuing
linearly for tuples. A MODE setreg on gfx1250 takes the banks from the unshifted source bits
19:12 whatever the field (hwreg.cpp:1126-1136); S_SETREG_IMM32_B32 also arms the setreg hazard
latch, which drops an S_SET_VGPR_MSB that issues next.

Wait counters (record order): vmcnt (LOADcnt), lgkmcnt, expcnt, vscnt (STOREcnt), dscnt,
kmcnt, tensorcnt, asynccnt, samplecnt, bvhcnt. DScnt and KMcnt are also counted in lgkmcnt
(wait_counters.h:123-134), so a pre-state keeps lgkmcnt >= dscnt + kmcnt.

Cross-check (`gen.py --arch cdna5 crosscheck`): every case also runs on rj_region_run (the
RegionExecutor). A case is compared unless it or its region names an `xcheck` reason, a
feature the executor does not model (the XC_* texts; a case's own `xcheck` wins, "" compares
it); a compared case must agree on every register, the frame and the memory it wrote.

Address space (oracle/region/rec/cdna5/rec.h): global pages at G = 0x1_0000_0000 (page 9
unmapped, page 13 read-only), scratch at 0x2_0000_0000 (swizzled by dword for 32 lanes), LDS 64
KiB, code/TBA pages rx, TMA page r.
"""

G = 0x100000000
HOLE = G + 9 * 4096
RO = G + 13 * 4096
SHARED = 0x100000000000
SCRATCH = 0x200000000
LANES = 32

SEEDS = [0x5EED0001, 0x5EED0002, 0x5EED0003, 0x5EED0004, 0x5EED0005, 0x5EED0006]

# MODE default: round to nearest even, f32/f64/f16 denormals kept (MODE[7:4] = 0xf), banks 0.
MODE = 0x000000F0

XC_BANK = ("VGPR banks 1-3 or the setreg latch: v256..v1023 and the latch are outside the "
           "executor's MachineState (v0..v255)")
XC_TRAP = ("trap handler entry: the executor installs no trap handler (TBA/TMA), so s_trap does "
           "not enter one")
XC_TRAPCTRL = "TRAP_CTRL (the exception trap enables) is outside the executor's MachineState"
XC_VM = ("VM faults or injected outcomes: the executor's memory has no VM (every address is "
         "backed, no retries)")
XC_LDSDMA = ("LDS-DMA (async, cluster or tensor transfers): the executor's memory model does not "
             "deliver them into its LDS")
XC_WAIT = ("counters released from outside the wave: the executor has no releases (a wait stops "
           "it with WAVE_STATE_CHANGED; at s_endpgm it keeps the count)")
XC_STATE = ("s_sleep/s_sethalt: the executor neither counts sleep down nor halts (it issues every "
            "instruction once)")
XC_APERTURE = ("FLAT apertures: the executor configures none (an LDS-aperture FLAT address is a "
               "global one there)")
XC_DECODE = "a word that does not decode: rj_region_run rejects the region"
XC_PC = "the region writes the PC (s_swap_pc/s_set_pc): the executor stops (PC_WRITTEN)"
XC_SEM = ("arithmetic semantics other than Compatibility: rj_region_run always runs "
          "Compatibility")


def lanes(f):
    return [f(l) & 0xFFFFFFFF for l in range(LANES)]


LANE4 = lanes(lambda l: 4 * l)
LANE = lanes(lambda l: l)


def gbase(s0=0, s1=1):
    """SGPR pair s[0:1] = the global base (low, high)."""
    return {0: s0 + (G & 0xFFFFFFFF), 1: s1}


def case(name, **kw):
    kw["name"] = name
    return kw


def srd(base, num_records=0x100000, stride=0):
    """A CDNA5 buffer descriptor (V#): base[56:0], NUM_RECORDS[44:0], STRIDE[25:12] of word 3,
    TYPE 0 (buffer)."""
    return [base & 0xFFFFFFFF,
            ((base >> 32) & 0x01FFFFFF) | ((num_records & 0x7F) << 25),
            (num_records >> 7) & 0xFFFFFFFF,
            ((num_records >> 39) & 0x3F) | ((stride & 0x3FFF) << 12)]


def tensor_d(gaddr, lds_off, data_size, dim0, dim1, tile0, tile1, stride0):
    """A dense 2D tensor tile (CDNA5 ISA 10.11.4): D0 (4 SGPRs) and D1 (8 SGPRs), D2/D3 NULL.
    The gfx1250 O1 memory recorder's layout (oracle/isarec/mem/cdna5/gen.cpp, build_tensor)."""
    d0 = [1, lds_off, gaddr & 0xFFFFFFFF, (gaddr >> 32) & 0x01FFFFFF]
    d1 = [0] * 8

    def put(bit, n, x):
        for i in range(n):
            if x >> i & 1:
                d1[(bit + i) // 32] |= 1 << ((bit + i) % 32)
    put(16, 2, data_size)
    put(48, 32, dim0)
    put(80, 32, dim1)
    put(112, 16, tile0)
    put(128, 16, tile1)
    put(160, 48, stride0)
    return d0, d1


def sgprs_from(base, words):
    return {base + i: w for i, w in enumerate(words)}


BUF = srd(G)
T_D0, T_D1 = tensor_d(G + 0x2000, 0x400, 2, 8, 4, 8, 4, 8)

HANDLERS = {
    # Return past the s_trap: the saved PC is TTMP0 and TTMP1[24:0] (the gfx1250 57-bit PC; the
    # trap id is TTMP1[31:28], compute_unit.cpp:899-910).
    "rfe_skip": """
        s_mov_b32 ttmp2, 0x7ea
        s_add_co_u32 ttmp0, ttmp0, 4
        s_add_co_ci_u32 ttmp1, ttmp1, 0
        s_and_b32 ttmp1, ttmp1, 0x1ffffff
        s_rfe_i64 ttmp[0:1]
    """,
    # End the program inside the handler.
    "end": """
        s_mov_b32 ttmp3, 0xdead
        s_endpgm
    """,
    # An s_trap inside the handler does not enter it again (it only advances the PC).
    "nested": """
        s_trap 9
        s_add_co_u32 ttmp0, ttmp0, 4
        s_add_co_ci_u32 ttmp1, ttmp1, 0
        s_and_b32 ttmp1, ttmp1, 0x1ffffff
        s_rfe_i64 ttmp[0:1]
    """,
}

REGIONS = [
    # ---- straight-line ALU (SALU, VINT, VFP) ----
    {
        "name": "alu_straight",
        "asm": """
            s_mov_b32 s2, 0x1234
            s_add_co_u32 s3, s2, s4
            s_add_co_ci_u32 s5, s6, s7
            s_mul_i32 s8, s3, s9
            s_lshl_b32 s10, s8, 3
            s_xor_b32 s11, s10, s2
            s_add_nc_u64 s[12:13], s[14:15], s[16:17]
            v_mov_b32 v1, s3
            v_add_nc_u32 v2, v1, v3
            v_mul_lo_u32 v4, v2, v5
            v_xor_b32 v6, v4, v7
            v_cmp_gt_u32 vcc_lo, v6, v8
            v_cndmask_b32 v9, v6, v8, vcc_lo
            v_lshlrev_b32 v10, 2, v9
            v_add_nc_u64 v[12:13], v[14:15], v[16:17]
            v_mad_u32 v11, v2, v3, v4
            v_add_f32 v18, v19, v20
            v_fma_f32 v21, v22, v23, v24
            v_cvt_f32_f16 v25, v26
            v_pk_add_f16 v27, v28, v29
            s_endpgm
        """,
        "cases": [case("base"), case("exec_upper", exec=0xFFFF0000),
                  case("exec_zero", exec=0), case("rtz", mode=0x000000F3)],
    },
    # ---- branches and loops ----
    {
        "name": "branch_scc",
        "asm": """
            s_cmp_eq_u32 s2, s3
            s_cbranch_scc1 taken
            s_add_co_u32 s4, s4, 1
            v_add_nc_u32 v1, 1, v1
        taken:
            s_add_co_u32 s5, s5, 2
            s_endpgm
        """,
        "cases": [case("taken", s={2: 7, 3: 7}), case("not_taken", s={2: 7, 3: 8})],
    },
    {
        "name": "branch_vcc_exec",
        "asm": """
            v_cmp_lt_u32 vcc_lo, v0, v1
            s_cbranch_vccz novcc
            v_add_nc_u32 v2, v2, 1
        novcc:
            s_and_saveexec_b32 s4, vcc_lo
            s_cbranch_execz skip
            v_mov_b32 v3, 0x55
        skip:
            s_or_b32 exec_lo, exec_lo, s4
            s_endpgm
        """,
        "cases": [case("some", v={0: LANE, 1: lanes(lambda l: 9)}),
                  case("none", v={0: LANE, 1: lanes(lambda l: 0)}),
                  case("all", v={0: LANE, 1: lanes(lambda l: 100)}),
                  case("upper", v={0: lanes(lambda l: 31 - l), 1: lanes(lambda l: 16)})],
    },
    {
        "name": "loop_count",
        "asm": """
            s_mov_b32 s3, 0
        loop:
            v_add_nc_u32 v1, v1, v2
            s_add_co_u32 s3, s3, s2
            s_sub_co_u32 s4, s4, 1
            s_cmp_lg_u32 s4, 0
            s_cbranch_scc1 loop
            s_endpgm
        """,
        "cases": [case("n1", s={4: 1}), case("n5", s={4: 5}), case("n17", s={4: 17})],
    },
    {
        "name": "nested_loop",
        "asm": """
            s_mov_b32 s2, 0
        outer:
            s_mov_b32 s3, 0
        inner:
            v_add_nc_u32 v1, v1, 1
            s_add_co_u32 s3, s3, 1
            s_cmp_lt_u32 s3, s5
            s_cbranch_scc1 inner
            v_add_nc_u32 v2, v2, v1
            s_add_co_u32 s2, s2, 1
            s_cmp_lt_u32 s2, s4
            s_cbranch_scc1 outer
            s_endpgm
        """,
        "cases": [case("3x4", s={4: 3, 5: 4})],
    },
    {
        "name": "pc_ops",
        "asm": """
            s_get_pc_i64 s[2:3]
        after_getpc:
            s_add_co_u32 s2, s2, sub - after_getpc
            s_add_co_ci_u32 s3, s3, 0
            s_swap_pc_i64 s[6:7], s[2:3]
            s_mov_b32 s8, 1
            s_set_pc_i64 s[10:11]
        sub:
            s_mov_b32 s9, 7
            s_set_pc_i64 s[6:7]
        """,
        "comment": "a call and return, then s_set_pc_i64 to 0: rocjitsu's null-PC return sentinel "
                   "ends the wave like s_endpgm (compute_unit.cpp:3748-3752), as cdna4 pc_ops",
        "cases": [case("end_by_null", s={10: 0, 11: 0})],
        "xcheck": XC_PC,
    },
    # ---- wave32 lanes ----
    {
        "name": "wave32_lanes",
        "asm": """
            v_readfirstlane_b32 s2, v1
            v_readlane_b32 s3, v1, 21
            v_writelane_b32 v2, s3, 27
            v_permlanex16_b32 v3, v1, s4, s5
            v_permlane16_b32 v4, v1, s4, s5
            v_mov_b32_dpp v5, v1 row_share:3 row_mask:0xf bank_mask:0xf
            v_mov_b32_dpp v6, v1 row_xmask:1 row_mask:0xf bank_mask:0xf
            s_bcnt1_i32_b32 s6, exec_lo
            v_mbcnt_lo_u32_b32 v7, -1, 0
            v_cmp_lt_u32 s7, v0, 24
            v_cndmask_b32 v8, v1, v2, s7
            s_endpgm
        """,
        "cases": [case("base", v={0: LANE}, s={4: 0x76543210, 5: 0xFEDCBA98}),
                  case("exec_upper", v={0: LANE}, s={4: 0x01234567, 5: 0x89ABCDEF},
                       exec=0xFFFF0000),
                  case("exec_sparse", v={0: LANE}, s={4: 0x76543210, 5: 0xFEDCBA98},
                       exec=0x89ABCDEF)],
    },
    # ---- VOPD and WMMA ----
    {
        "name": "vopd",
        "asm": """
            v_dual_add_f32 v1, v2, v3 :: v_dual_mov_b32 v4, v5
            v_dual_fmac_f32 v6, v7, v8 :: v_dual_cndmask_b32 v9, v10, v11
            v_dual_add_nc_u32 v12, v13, v14 :: v_dual_lshlrev_b32 v15, v16, v17
            s_endpgm
        """,
        "cases": [case("base", vcc=0x5555AAAA), case("exec_upper", vcc=0xF0F00F0F,
                                                    exec=0xFFFF0000)],
    },
    {
        "name": "wmma",
        "asm": """
            v_wmma_f32_16x16x32_f16 v[0:7], v[8:15], v[16:23], v[0:7]
            v_wmma_i32_16x16x64_iu8 v[24:31], v[32:39], v[40:47], v[24:31]
            v_add_nc_u32 v48, v0, v24
            s_endpgm
        """,
        "cases": [case("base"),
                  case("ones", v={**{r: lanes(lambda l: 0x3C003C00) for r in range(8, 24)},
                                  **{r: lanes(lambda l: 0x01010101) for r in range(32, 48)}})],
    },
    # ---- VGPR-MSB banks and MODE setreg ----
    {
        "name": "vgpr_bank",
        "asm": """
            v_add_nc_u32 v20, v21, v22
            s_set_vgpr_msb 0x55
            v_add_nc_u32 v1, v2, v3
            v_fma_f32 v4, v5, v6, v7
            s_set_vgpr_msb 0xe4
            v_fma_f32 v8, v9, v10, v11
            s_set_vgpr_msb 0x80
            v_wmma_f32_16x16x32_f16 v[16:23], v[24:31], v[32:39], v[16:23]
            s_set_vgpr_msb 0x00
            global_load_b128 v[252:255], v0, s[0:1]
            .long 0xee05c000, 0x000000fe, 0x00000000
            s_wait_loadcnt 0
            s_set_vgpr_msb 0x41
            v_mov_b32 v9, v1
            v_add_nc_u32 v10, v0, v2
            s_set_vgpr_msb 0x04
            ds_store_b32 v0, v1
            s_wait_dscnt 0
            s_set_vgpr_msb 0
            s_endpgm
        """,
        "comment": "the .long is global_load_b128 v[254:257], v0, s[0:1]: a tuple crossing from "
                   "bank 0 into bank 1; preset_banks enters with MODE[19:12] = 0xc9 (dst 1, "
                   "src0 2, src1 0, src2 3) for the first instruction",
        "cases": [case("base", s=gbase(), v={0: LANE4}),
                  case("preset_banks", s=gbase(), v={0: LANE4}, mode=MODE | (0xC9 << 12))],
        "xcheck": XC_BANK,
    },
    {
        "name": "setreg_banks",
        "asm": """
            s_setreg_imm32_b32 hwreg(HW_REG_MODE, 0, 4), 0x55003
            s_nop 0
            v_add_nc_u32 v1, v2, v3
            s_setreg_b32 hwreg(HW_REG_MODE, 12, 8), s2
            v_fma_f32 v4, v5, v6, v7
            s_getreg_b32 s3, hwreg(HW_REG_MODE)
            s_setreg_b32 hwreg(HW_REG_MODE, 4, 4), s4
            v_add_nc_u32 v8, v9, v10
            s_set_vgpr_msb 0
            v_mov_b32 v11, v1
            s_getreg_b32 s5, hwreg(HW_REG_MODE)
            s_endpgm
        """,
        "cases": [case("base", s={2: 0x000E4000, 4: 0x0002A0F0})],
        "xcheck": XC_BANK,
    },
    {
        "name": "setreg_hazard",
        "asm": """
            s_setreg_imm32_b32 hwreg(HW_REG_MODE, 12, 8), 0x55000
            s_set_vgpr_msb 0xaa
            v_add_nc_u32 v1, v2, v3
            s_setreg_imm32_b32 hwreg(HW_REG_MODE, 0, 4), 0xaa003
            s_setreg_imm32_b32 hwreg(HW_REG_MODE, 4, 4), 0xff0f0
            v_add_nc_u32 v4, v5, v6
            s_set_vgpr_msb 0
            v_add_nc_u32 v7, v8, v9
            s_setreg_imm32_b32 hwreg(HW_REG_MODE, 12, 8), 0x00000
            s_setreg_b32 hwreg(HW_REG_MODE, 12, 8), s2
            v_add_nc_u32 v10, v11, v12
            s_getreg_b32 s3, hwreg(HW_REG_MODE)
            s_endpgm
        """,
        "cases": [case("base", s={2: 0x00055000})],
        "xcheck": XC_BANK,
    },
    {
        "name": "setreg_hazard_entry",
        "asm": """
            s_set_vgpr_msb 0x55
            v_add_nc_u32 v1, v2, v3
            s_set_vgpr_msb 0x55
            v_add_nc_u32 v4, v5, v6
            s_set_vgpr_msb 0
            s_endpgm
        """,
        "comment": "the latch armed at entry (an S_SETREG_IMM32_B32 just before the region) drops "
                   "the first s_set_vgpr_msb only",
        "cases": [case("clear"), case("armed", hazard=True)],
        "xcheck": XC_BANK,
    },
    {
        "name": "setreg_mode_bank0",
        "asm": """
            s_setreg_imm32_b32 hwreg(HW_REG_MODE, 0, 4), 0x00003
            s_setreg_imm32_b32 hwreg(HW_REG_MODE, 4, 4), 0x00000
            v_add_f32 v1, v2, v3
            s_setreg_b32 hwreg(HW_REG_MODE, 0, 8), s2
            v_mul_f32 v4, v5, v6
            s_getreg_b32 s3, hwreg(HW_REG_MODE)
            s_endpgm
        """,
        "cases": [case("base", s={2: 0x000000F0},
                       v={2: lanes(lambda l: 0x00000100 + l), 3: lanes(lambda l: 0x3F800001),
                          5: lanes(lambda l: 0x00400000 | l), 6: lanes(lambda l: 0x40000000)})],
    },
    # ---- memory ----
    {
        "name": "global_rw",
        "asm": """
            global_load_b32 v1, v0, s[0:1]
            global_load_b64 v[2:3], v0, s[0:1] offset:512
            s_wait_loadcnt 0
            v_add_nc_u32 v4, v1, v2
            global_store_b32 v0, v4, s[0:1] offset:1024
            global_store_b64 v0, v[2:3], s[0:1] offset:2048
            global_store_b16 v0, v1, s[0:1] offset:3072
            s_wait_storecnt 0
            s_endpgm
        """,
        "cases": [case("base", s=gbase(), v={0: LANE4}),
                  case("exec_odd", s=gbase(), v={0: LANE4}, exec=0xAAAAAAAA),
                  case("exec_upper", s=gbase(), v={0: LANE4}, exec=0xFFFF0000)],
    },
    {
        "name": "global_atomic",
        "asm": """
            global_atomic_add_u32 v3, v0, v1, s[0:1] th:TH_ATOMIC_RETURN
            global_atomic_max_u32 v0, v1, s[0:1] offset:256
            global_atomic_cmpswap_b32 v4, v0, v[6:7], s[0:1] offset:512 th:TH_ATOMIC_RETURN
            s_wait_loadcnt 0
            s_wait_storecnt 0
            s_endpgm
        """,
        "cases": [case("base", s=gbase(), v={0: LANE4})],
    },
    {
        "name": "flat_rw",
        "asm": """
            flat_load_b32 v2, v[4:5]
            s_wait_loadcnt 0
            s_wait_dscnt 0
            v_add_nc_u32 v2, v2, 1
            flat_store_b32 v[4:5], v2 offset:256
            flat_load_b32 v3, v[6:7]
            s_wait_loadcnt 0
            s_wait_dscnt 0
            s_wait_storecnt 0
            s_endpgm
        """,
        "cases": [case("global_lds", v={4: lanes(lambda l: (G & 0xFFFFFFFF) + 4 * l),
                                        5: lanes(lambda l: G >> 32),
                                        6: lanes(lambda l: 64 + 4 * l),
                                        7: lanes(lambda l: SHARED >> 32)})],
        "xcheck": XC_APERTURE,
    },
    {
        "name": "flat_global",
        "asm": """
            flat_load_b32 v2, v[4:5]
            s_wait_loadcnt 0
            v_add_nc_u32 v2, v2, 1
            flat_store_b32 v[4:5], v2 offset:256
            s_wait_storecnt 0
            s_endpgm
        """,
        "cases": [case("base", v={4: lanes(lambda l: (G & 0xFFFFFFFF) + 4 * l),
                                  5: lanes(lambda l: G >> 32)})],
    },
    {
        "name": "lds",
        "asm": """
            ds_store_b32 v0, v1
            ds_load_b32 v2, v0
            ds_add_rtn_u32 v3, v0, v1 offset:1024
            ds_store_b64 v0, v[4:5] offset:4096
            ds_load_2addr_b32 v[6:7], v0 offset1:1
            ds_bpermute_b32 v8, v9, v1
            s_wait_dscnt 0
            s_endpgm
        """,
        "cases": [case("base", v={0: LANE4, 9: lanes(lambda l: 4 * (31 - l))}),
                  case("high", v={0: lanes(lambda l: 0x8000 + 8 * l),
                                  9: lanes(lambda l: 4 * ((l + 16) % 32))}, exec=0xFFFF0000)],
    },
    {
        "name": "smem",
        "asm": """
            s_load_b64 s[4:5], s[0:1], 0x10
            s_load_b32 s6, s[0:1], 0x40
            s_wait_kmcnt 0
            s_add_co_u32 s7, s4, s6
            s_load_b128 s[8:11], s[0:1], 0x100
            s_wait_kmcnt 0
            s_xor_b32 s12, s8, s11
            s_endpgm
        """,
        "cases": [case("base", s=gbase())],
    },
    {
        "name": "scratch",
        "asm": """
            scratch_store_b32 v0, v1, off
            scratch_load_b32 v2, v0, off
            s_wait_loadcnt 0
            v_add_nc_u32 v3, v2, 1
            scratch_store_b32 v0, v3, off offset:64
            s_wait_storecnt 0
            s_endpgm
        """,
        "cases": [case("base", v={0: lanes(lambda l: 0)}, flat_scratch=SCRATCH)],
    },
    {
        "name": "buffer",
        "asm": """
            buffer_load_b32 v1, v0, s[8:11], null offen
            buffer_load_b64 v[2:3], v0, s[8:11], s12 offen offset:64
            s_wait_loadcnt 0
            v_add_nc_u32 v4, v1, v2
            buffer_store_b32 v4, v0, s[8:11], null offen offset:1024
            s_wait_storecnt 0
            s_endpgm
        """,
        "cases": [case("base", s={**sgprs_from(8, BUF), 12: 0x20}, v={0: LANE4})],
    },
    {
        "name": "async_lds",
        "asm": """
            global_load_async_to_lds_b32 v1, v0, s[0:1]
            s_wait_asynccnt 0
            ds_load_b32 v2, v1
            s_wait_dscnt 0
            ds_store_b32 v1, v3 offset:512
            s_wait_dscnt 0
            global_store_async_from_lds_b32 v0, v1, s[0:1] offset:1024
            s_wait_asynccnt 0
            s_endpgm
        """,
        "cases": [case("base", s=gbase(), v={0: LANE4, 1: lanes(lambda l: 0x200 + 4 * l)}),
                  case("exec_upper", s=gbase(), v={0: LANE4, 1: lanes(lambda l: 0x200 + 4 * l)},
                       exec=0xFFFF0000)],
        "xcheck": XC_LDSDMA,
    },
    {
        "name": "cluster_deferred",
        "asm": """
            cluster_load_async_to_lds_b32 v1, v0, s[0:1]
            s_wait_asynccnt 0
            ds_load_b32 v2, v1
            s_wait_dscnt 0
            s_endpgm
        """,
        "cases": [case("delivered", s=gbase(), m0=0x00000002,
                       v={0: LANE4, 1: lanes(lambda l: 0x300 + 4 * l)},
                       cluster={"rank": 1, "size": 4, "deliver": [4]}),
                  case("not_selected", s=gbase(), m0=0x0000000B,
                       v={0: LANE4, 1: lanes(lambda l: 0x300 + 4 * l)},
                       cluster={"rank": 2, "size": 4, "deliver": [3]}),
                  case("never", s=gbase(), m0=0x00000003,
                       v={0: LANE4, 1: lanes(lambda l: 0x300 + 4 * l)},
                       cluster={"rank": 0, "size": 2, "deliver": []}, budget=16),
                  case("size1", s=gbase(), m0=0x00000001,
                       v={0: LANE4, 1: lanes(lambda l: 0x300 + 4 * l)},
                       cluster={"rank": 0, "size": 1, "deliver": []})],
        "xcheck": XC_LDSDMA,
    },
    {
        "name": "tensor",
        "asm": """
            tensor_load_to_lds s[40:43], s[48:55]
            s_wait_tensorcnt 0
            ds_load_b32 v1, v0 offset:1024
            s_wait_dscnt 0
            s_endpgm
        """,
        "cases": [case("base", s={**sgprs_from(40, T_D0), **sgprs_from(48, T_D1)}, v={0: LANE4})],
        "xcheck": XC_LDSDMA,
    },
    {
        "name": "loop_mem",
        "asm": """
            s_mov_b32 s6, 0
        loop:
            global_load_b32 v2, v0, s[0:1]
            s_wait_loadcnt 0
            v_add_nc_u32 v2, v2, v3
            global_store_b32 v0, v2, s[0:1] offset:2048
            s_add_co_u32 s0, s0, 0x100
            s_add_co_ci_u32 s1, s1, 0
            s_add_co_u32 s6, s6, 1
            s_cmp_lt_u32 s6, s7
            s_cbranch_scc1 loop
            s_wait_storecnt 0
            s_endpgm
        """,
        "cases": [case("n3", s={**gbase(), 7: 3}, v={0: LANE4})],
    },
    {
        "name": "kernel_saxpy",
        "asm": """
            v_lshlrev_b32 v1, 2, v0
            s_mov_b32 s6, 0
        loop:
            global_load_b32 v2, v1, s[0:1]
            global_load_b32 v3, v1, s[2:3]
            s_wait_loadcnt 0
            v_mad_u32_u24 v4, v2, s4, v3
            global_store_b32 v1, v4, s[2:3]
            v_add_nc_u32 v1, 0x80, v1
            s_add_co_u32 s6, s6, 1
            s_cmp_lt_u32 s6, s5
            s_cbranch_scc1 loop
            ds_store_b32 v1, v4
            s_wait_dscnt 0
            s_wait_storecnt 0
            s_endpgm
        """,
        "cases": [case("n4", s={**gbase(), 2: (G + 0x4000) & 0xFFFFFFFF, 3: G >> 32, 4: 3, 5: 4},
                       v={0: LANE}),
                  case("n4_retry", s={**gbase(), 2: (G + 0x4000) & 0xFFFFFFFF, 3: G >> 32, 4: 3,
                                      5: 4},
                       v={0: LANE}, script=[(1, "unavailable"), (5, "unavailable"),
                                            (6, "unavailable")], xcheck=XC_VM)],
    },
    # ---- faults and retries ----
    {
        "name": "mem_fault",
        "asm": """
            s_mov_b32 s9, 1
            global_load_b32 v1, v0, s[0:1]
            s_wait_loadcnt 0
            s_mov_b32 s9, 2
            s_endpgm
        """,
        "cases": [case("hole", s=gbase(HOLE & 0xFFFFFFFF), v={0: LANE4}, xcheck=XC_VM),
                  case("in_bounds", s=gbase(), v={0: LANE4})],
    },
    {
        "name": "store_fault",
        "asm": """
            global_store_b32 v0, v1, s[0:1]
            s_wait_storecnt 0
            s_endpgm
        """,
        "cases": [case("read_only", s=gbase(RO & 0xFFFFFFFF), v={0: LANE4})],
        "xcheck": XC_VM,
    },
    {
        "name": "vm_retry",
        "asm": """
            global_load_b32 v1, v0, s[0:1]
            v_add_nc_u32 v2, v2, 1
            s_wait_loadcnt 0
            v_add_nc_u32 v3, v1, v2
            s_endpgm
        """,
        "cases": [case("once", s=gbase(), v={0: LANE4}, script=[(0, "unavailable")]),
                  case("then_fault", s=gbase(), v={0: LANE4},
                       script=[(0, "unavailable"), (1, "faulted")])],
        "xcheck": XC_VM,
    },
    {
        "name": "smem_retry",
        "asm": """
            s_load_b128 s[4:7], s[0:1], 0x20
            s_mov_b32 s8, 1
            s_wait_kmcnt 0
            s_add_co_u32 s9, s4, s7
            s_endpgm
        """,
        "cases": [case("load", s=gbase(), script=[(0, "unavailable")])],
        "xcheck": XC_VM,
    },
    {
        "name": "fetch_fault",
        "asm": """
            s_mov_b32 s2, 1
            s_setpc_b64 s[4:5]
        """,
        "cases": [case("unmapped", s={4: 0x00500000, 5: 0}),
                  case("data_page", s={4: G & 0xFFFFFFFF, 5: G >> 32}),
                  case("page_tail", s={4: 0x00100FF8, 5: 0})],
        "xcheck": XC_PC,
    },
    {
        "name": "smem_fault",
        "asm": """
            s_load_b32 s4, s[0:1], 0x0
            s_wait_kmcnt 0
            s_endpgm
        """,
        "cases": [case("hole", s=gbase(HOLE & 0xFFFFFFFF))],
        "xcheck": XC_VM,
    },
    {
        "name": "atomic_fault",
        "asm": """
            global_atomic_add_u32 v3, v0, v1, s[0:1] th:TH_ATOMIC_RETURN
            s_wait_loadcnt 0
            s_endpgm
        """,
        "cases": [case("read_only", s=gbase(RO & 0xFFFFFFFF), v={0: LANE4})],
        "xcheck": XC_VM,
    },
    {
        "name": "store_retry",
        "asm": """
            global_store_b64 v0, v[2:3], s[0:1] offset:128
            v_add_nc_u32 v4, v4, 1
            s_wait_storecnt 0
            s_endpgm
        """,
        "cases": [case("twice", s=gbase(), v={0: lanes(lambda l: 8 * l)},
                       script=[(0, "unavailable"), (1, "unavailable")])],
        "xcheck": XC_VM,
    },
    {
        "name": "exec_error",
        "asm": """
            s_mov_b32 s2, 1
            v_rcp_f32 v1, v2
            s_mov_b32 s3, 2
            s_endpgm
        """,
        "cases": [case("strict_fp_status", sem=3, v={2: lanes(lambda l: 0)})],
        "xcheck": XC_SEM,
    },
    {
        "name": "decode_failure",
        "asm": """
            s_mov_b32 s2, 1
            .long 0xffffffff
            s_endpgm
        """,
        "cases": [case("base")],
        "xcheck": XC_DECODE,
    },
    # ---- waits ----
    {
        "name": "waits",
        "asm": """
            s_mov_b32 s2, 1
            s_wait_loadcnt 0
            s_mov_b32 s3, 2
            s_wait_kmcnt 0
            s_mov_b32 s4, 3
            s_wait_asynccnt 0
            s_mov_b32 s5, 4
            s_endpgm
        """,
        "cases": [case("released", wait={"vmcnt": 1, "lgkmcnt": 1, "kmcnt": 1, "asynccnt": 1},
                       releases=[(3, "loadcnt"), (6, "kmcnt"), (9, "asynccnt")]),
                  case("loadcnt_twice", wait={"vmcnt": 2}, releases=[(3, "loadcnt"),
                                                                     (4, "loadcnt")]),
                  case("never", wait={"asynccnt": 1}, budget=24)],
        "xcheck": XC_WAIT,
    },
    {
        "name": "endpgm_drain",
        "asm": """
            s_mov_b32 s2, 1
            s_endpgm
        """,
        "cases": [case("storecnt", wait={"vscnt": 1}, releases=[(5, "storecnt")])],
        "xcheck": XC_WAIT,
    },
    # ---- traps ----
    {
        "name": "trap",
        "asm": """
            s_mov_b32 s2, 1
            s_trap 3
            s_mov_b32 s3, 2
            s_endpgm
        """,
        "cases": [case("rfe", handler="rfe_skip"), case("end", handler="end"),
                  case("no_handler", trap_handler=False, xcheck=""),
                  case("wait_first", handler="rfe_skip", wait={"vmcnt": 1},
                       releases=[(4, "loadcnt")])],
        "xcheck": XC_TRAP,
    },
    {
        "name": "trap_loop",
        "asm": """
            s_mov_b32 s2, 0
        loop:
            s_trap 4
            s_add_co_u32 s2, s2, 1
            s_cmp_lt_u32 s2, 3
            s_cbranch_scc1 loop
            s_endpgm
        """,
        "cases": [case("rfe", handler="rfe_skip"), case("nested", handler="nested")],
        "xcheck": XC_TRAP,
    },
    {
        "name": "alu_exception",
        "asm": """
            v_mul_f32 v1, v2, v2
            v_add_nc_u32 v3, v3, 1
            s_endpgm
        """,
        "comment": "the recorder's ALU-exception handler is offered the overflow when TRAP_CTRL "
                   "enables it and declines (effects.alu_exceptions); TRAPSTS keeps the causes",
        "cases": [case("overflow_enabled", trap_ctrl=0x7F, handler="rfe_skip",
                       v={2: lanes(lambda l: 0x7F7FFFFF)}, xcheck=XC_TRAPCTRL),
                  case("overflow_disabled", v={2: lanes(lambda l: 0x7F7FFFFF)})],
    },
    # ---- scalar control, barriers ----
    {
        "name": "msgs_clock",
        "asm": """
            s_mov_b32 m0, 0x42
            s_sendmsg sendmsg(MSG_INTERRUPT)
            s_get_shader_cycles_u64 s[2:3]
            s_nop 3
            s_get_shader_cycles_u64 s[4:5]
            s_endpgm
        """,
        "comment": "the recorder's sendmsg handler records and declines; the shader cycle counter "
                   "is the engine's global time, 0 on a standalone CU",
        "cases": [case("base")],
    },
    {
        "name": "cache_ops",
        "asm": """
            s_mov_b32 s2, 1
            s_dcache_inv
            s_mov_b32 s3, 2
            global_wb scope:SCOPE_SYS
            s_mov_b32 s4, 3
            global_inv scope:SCOPE_DEV
            s_mov_b32 s5, 4
            global_wbinv scope:SCOPE_SYS
            s_wait_loadcnt 0
            s_wait_storecnt 0
            s_mov_b32 s6, 5
            s_endpgm
        """,
        "cases": [case("base")],
    },
    {
        "name": "mode_ops",
        "asm": """
            s_round_mode 0x1
            s_denorm_mode 0x3
            v_add_f32 v1, v2, v3
            s_getreg_b32 s2, hwreg(HW_REG_MODE)
            s_round_mode 0x0
            s_denorm_mode 0xf
            v_add_f32 v4, v2, v3
            s_getreg_b32 s3, hwreg(HW_REG_MODE)
            s_endpgm
        """,
        "comment": "MODE written without a setreg: the VGPR-MSB banks stay as they are",
        "cases": [case("base", v={2: lanes(lambda l: 0x00000100 + l),
                                  3: lanes(lambda l: 0x3F800001 + l)}),
                  case("banks", mode=MODE | (0x55 << 12), xcheck=XC_BANK)],
    },
    {
        "name": "sctrl_misc",
        "asm": """
            s_nop 3
            s_setprio 2
            s_mov_b32 s2, 1
            s_icache_inv
            s_getreg_b32 s3, hwreg(HW_REG_MODE)
            s_cmov_b32 s4, s2
            s_wait_idle
            s_mov_b32 s5, 2
            s_endpgm
        """,
        "cases": [case("base")],
    },
    {
        "name": "sleep_halt",
        "asm": """
            s_mov_b32 s2, 1
            s_sleep 1
            s_mov_b32 s3, 2
            s_sethalt 1
            s_mov_b32 s4, 3
            s_endpgm
        """,
        "cases": [case("base"), case("preset", sleep=5)],
        "xcheck": XC_STATE,
    },
    {
        "name": "barrier",
        "asm": """
            s_mov_b32 s2, 1
            s_barrier_signal -1
            s_barrier_wait -1
            s_get_barrier_state s3, -1
            s_mov_b32 s4, 2
            s_endpgm
        """,
        "comment": "one wave: the workgroup barrier completes at the signal",
        "cases": [case("base")],
    },
]
