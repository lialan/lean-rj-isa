# SPDX-License-Identifier: MIT
"""The O2 region corpus (docs/machine.md, "O2 region oracle"): regions of gfx950 assembly and
their cases.

A region is assembled once (`gen.py assemble`, llvm-mc) and placed at the recorder's code PC
(0x100000); a trap handler region is placed at TBA (0x200000). A case gives the pre-state
overrides on the seed's background (registers, wait counters, sleep), the memory setup
(overrides, injected VM outcomes), the counter releases before a step, the step budget and
whether a trap handler is installed. The full corpus runs every case with SEEDS seeds; the
fixtures run the first seed.

Address space (oracle/region/rec/rec.h): global pages at G = 0x1_0000_0000 (page 9 unmapped,
page 13 read-only), LDS 64 KiB, code/TBA pages rx, TMA page r.
"""

G = 0x100000000
HOLE = G + 9 * 4096
RO = G + 13 * 4096
SHARED = 0x100000000000

SEEDS = [0x5EED0001, 0x5EED0002, 0x5EED0003, 0x5EED0004, 0x5EED0005, 0x5EED0006]


def lanes(f):
    return [f(l) & 0xFFFFFFFF for l in range(64)]


LANE4 = lanes(lambda l: 4 * l)
LANE = lanes(lambda l: l)


def gbase(s0=0, s1=1):
    """SGPR pair s[0:1] = the global base (low, high)."""
    return {0: s0 + (G & 0xFFFFFFFF), 1: s1}


def case(name, **kw):
    kw["name"] = name
    return kw


HANDLERS = {
    # Return past the s_trap: the saved PC (TTMP0/1, trap id in TTMP1[23:16]) is the trap's.
    "rfe_skip": """
        s_mov_b32 ttmp2, 0x7ea
        s_add_u32 ttmp0, ttmp0, 4
        s_addc_u32 ttmp1, ttmp1, 0
        s_and_b32 ttmp1, ttmp1, 0xffff
        s_rfe_b64 ttmp[0:1]
    """,
    # End the program inside the handler.
    "end": """
        s_mov_b32 ttmp3, 0xdead
        s_endpgm
    """,
    # An s_trap inside the handler does not enter it again (it only advances the PC).
    "nested": """
        s_trap 9
        s_add_u32 ttmp0, ttmp0, 4
        s_addc_u32 ttmp1, ttmp1, 0
        s_and_b32 ttmp1, ttmp1, 0xffff
        s_rfe_b64 ttmp[0:1]
    """,
}

REGIONS = [
    {
        "name": "alu_straight",
        "asm": """
            s_mov_b32 s2, 0x1234
            s_add_u32 s3, s2, s4
            s_addc_u32 s5, s6, s7
            s_mul_i32 s8, s3, s9
            s_lshl_b32 s10, s8, 3
            s_xor_b32 s11, s10, s2
            v_mov_b32 v1, s3
            v_add_u32 v2, v1, v3
            v_mul_lo_u32 v4, v2, v5
            v_xor_b32 v6, v4, v7
            v_cmp_gt_u32 vcc, v6, v8
            v_cndmask_b32 v9, v6, v8, vcc
            v_lshlrev_b32 v10, 2, v9
            s_endpgm
        """,
        "cases": [case("base"), case("exec_half", exec=0x00000000FFFFFFFF),
                  case("exec_zero", exec=0)],
    },
    {
        "name": "branch_scc",
        "asm": """
            s_cmp_eq_u32 s2, s3
            s_cbranch_scc1 taken
            s_add_u32 s4, s4, 1
            v_add_u32 v1, 1, v1
        taken:
            s_add_u32 s5, s5, 2
            s_endpgm
        """,
        "cases": [case("taken", s={2: 7, 3: 7}), case("not_taken", s={2: 7, 3: 8})],
    },
    {
        "name": "branch_vcc_exec",
        "asm": """
            v_cmp_lt_u32 vcc, v0, v1
            s_cbranch_vccz novcc
            v_add_u32 v2, v2, 1
        novcc:
            s_and_saveexec_b64 s[4:5], vcc
            s_cbranch_execz skip
            v_mov_b32 v3, 0x55
        skip:
            s_or_b64 exec, exec, s[4:5]
            s_endpgm
        """,
        "cases": [case("some", v={0: LANE, 1: lanes(lambda l: 32)}),
                  case("none", v={0: LANE, 1: lanes(lambda l: 0)}),
                  case("all", v={0: LANE, 1: lanes(lambda l: 100)})],
    },
    {
        "name": "loop_count",
        "asm": """
            s_mov_b32 s3, 0
        loop:
            v_add_u32 v1, v1, v2
            s_add_u32 s3, s3, s2
            s_sub_u32 s4, s4, 1
            s_cmp_lg_u32 s4, 0
            s_cbranch_scc1 loop
            s_endpgm
        """,
        "cases": [case("n1", s={4: 1}), case("n5", s={4: 5}), case("n17", s={4: 17})],
    },
    {
        "name": "loop_mem",
        "asm": """
            s_mov_b32 s6, 0
        loop:
            global_load_dword v2, v0, s[0:1]
            s_waitcnt vmcnt(0)
            v_add_u32 v2, v2, v3
            global_store_dword v0, v2, s[0:1] offset:2048
            s_add_u32 s0, s0, 0x100
            s_addc_u32 s1, s1, 0
            s_add_u32 s6, s6, 1
            s_cmp_lt_u32 s6, s7
            s_cbranch_scc1 loop
            s_waitcnt vmcnt(0)
            s_endpgm
        """,
        "cases": [case("n3", s={**gbase(), 7: 3}, v={0: LANE4})],
    },
    {
        "name": "global_rw",
        "asm": """
            global_load_dword v1, v0, s[0:1]
            global_load_dwordx2 v[2:3], v0, s[0:1] offset:512
            s_waitcnt vmcnt(0)
            v_add_u32 v4, v1, v2
            global_store_dword v0, v4, s[0:1] offset:1024
            global_store_dwordx2 v0, v[2:3], s[0:1] offset:2048
            global_store_short v0, v1, s[0:1] offset:3072
            s_waitcnt vmcnt(0)
            s_endpgm
        """,
        "cases": [case("base", s=gbase(), v={0: LANE4}),
                  case("exec_odd", s=gbase(), v={0: LANE4}, exec=0xAAAAAAAAAAAAAAAA)],
    },
    {
        "name": "global_atomic",
        "asm": """
            global_atomic_add v3, v0, v1, s[0:1] sc0
            global_atomic_umax v0, v1, s[0:1] offset:256
            global_atomic_cmpswap v4, v0, v[6:7], s[0:1] offset:512 sc0
            s_waitcnt vmcnt(0)
            s_endpgm
        """,
        "cases": [case("base", s=gbase(), v={0: LANE4})],
    },
    {
        "name": "flat_rw",
        "asm": """
            flat_load_dword v2, v[4:5]
            s_waitcnt vmcnt(0) lgkmcnt(0)
            v_add_u32 v2, v2, 1
            flat_store_dword v[4:5], v2 offset:256
            flat_load_dword v3, v[6:7]
            s_waitcnt vmcnt(0) lgkmcnt(0)
            s_endpgm
        """,
        "cases": [case("global_lds", v={4: lanes(lambda l: (G & 0xFFFFFFFF) + 4 * l),
                                        5: lanes(lambda l: G >> 32),
                                        6: lanes(lambda l: 64 + 4 * l),
                                        7: lanes(lambda l: SHARED >> 32)})],
    },
    {
        "name": "lds",
        "asm": """
            ds_write_b32 v0, v1
            ds_read_b32 v2, v0
            ds_add_rtn_u32 v3, v0, v1 offset:1024
            ds_write_b64 v0, v[4:5] offset:4096
            ds_read2_b32 v[6:7], v0 offset1:1
            s_waitcnt lgkmcnt(0)
            s_endpgm
        """,
        "cases": [case("base", v={0: LANE4}),
                  case("high", v={0: lanes(lambda l: 0x8000 + 8 * l)}, exec=0xFFFF0000FFFF0000)],
    },
    {
        "name": "smem",
        "asm": """
            s_load_dwordx2 s[4:5], s[0:1], 0x10
            s_load_dword s6, s[0:1], 0x40
            s_waitcnt lgkmcnt(0)
            s_add_u32 s7, s4, s6
            s_store_dword s7, s[0:1], 0x80
            s_waitcnt lgkmcnt(0)
            s_endpgm
        """,
        "cases": [case("base", s=gbase())],
    },
    {
        "name": "mem_fault",
        "asm": """
            s_mov_b32 s9, 1
            global_load_dword v1, v0, s[0:1]
            s_waitcnt vmcnt(0)
            s_mov_b32 s9, 2
            s_endpgm
        """,
        "cases": [case("hole", s=gbase(HOLE & 0xFFFFFFFF), v={0: LANE4}),
                  case("in_bounds", s=gbase(), v={0: LANE4})],
    },
    {
        "name": "store_fault",
        "asm": """
            global_store_dword v0, v1, s[0:1]
            s_waitcnt vmcnt(0)
            s_endpgm
        """,
        "cases": [case("read_only", s=gbase(RO & 0xFFFFFFFF), v={0: LANE4}),
                  case("straddle", s=gbase((HOLE - 128) & 0xFFFFFFFF), v={0: LANE4})],
    },
    {
        "name": "smem_fault",
        "asm": """
            s_load_dword s4, s[0:1], 0x0
            s_waitcnt lgkmcnt(0)
            s_endpgm
        """,
        "cases": [case("hole", s=gbase(HOLE & 0xFFFFFFFF))],
    },
    {
        "name": "vm_retry",
        "asm": """
            global_load_dword v1, v0, s[0:1]
            v_add_u32 v2, v2, 1
            s_waitcnt vmcnt(0)
            v_add_u32 v3, v1, v2
            s_endpgm
        """,
        "cases": [case("once", s=gbase(), v={0: LANE4}, script=[(0, "unavailable")]),
                  case("thrice", s=gbase(), v={0: LANE4},
                       script=[(0, "unavailable"), (1, "unavailable"), (2, "unavailable")]),
                  case("then_fault", s=gbase(), v={0: LANE4},
                       script=[(0, "unavailable"), (1, "faulted")])],
    },
    {
        "name": "waitcnt_stall",
        "asm": """
            s_mov_b32 s2, 1
            s_waitcnt vmcnt(0)
            s_mov_b32 s3, 2
            s_waitcnt lgkmcnt(0)
            s_mov_b32 s4, 3
            s_endpgm
        """,
        "cases": [case("vm_release", wait={"vmcnt": 1}, releases=[(5, "vmcnt")]),
                  case("both", wait={"vmcnt": 2, "lgkmcnt": 1},
                       releases=[(3, "vmcnt"), (4, "vmcnt"), (9, "lgkmcnt")]),
                  case("never", wait={"vmcnt": 1}, budget=24)],
    },
    {
        "name": "sleep",
        "asm": """
            s_mov_b32 s2, 1
            s_sleep 1
            s_mov_b32 s3, 2
            s_sleep 0
            s_mov_b32 s4, 3
            s_endpgm
        """,
        "cases": [case("base"), case("preset", sleep=5)],
    },
    {
        "name": "endpgm_drain",
        "asm": """
            s_mov_b32 s2, 1
            s_endpgm
        """,
        "cases": [case("lgkm", wait={"lgkmcnt": 1}, releases=[(6, "lgkmcnt")]),
                  case("never", wait={"vmcnt": 1}, budget=16)],
    },
    {
        "name": "trap",
        "asm": """
            s_mov_b32 s2, 1
            s_trap 3
            s_mov_b32 s3, 2
            s_endpgm
        """,
        "cases": [case("rfe", handler="rfe_skip"), case("end", handler="end"),
                  case("no_handler", trap_handler=False),
                  case("wait_first", handler="rfe_skip", wait={"vmcnt": 1},
                       releases=[(4, "vmcnt")])],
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
    },
    {
        "name": "decode_failure",
        "asm": """
            s_mov_b32 s2, 1
            .long 0xffffffff
            s_endpgm
        """,
        "cases": [case("base")],
    },
    {
        "name": "pc_ops",
        "asm": """
            s_getpc_b64 s[2:3]
        after_getpc:
            s_add_u32 s2, s2, sub - after_getpc
            s_addc_u32 s3, s3, 0
            s_swappc_b64 s[6:7], s[2:3]
            s_mov_b32 s8, 1
            s_setpc_b64 s[10:11]
        sub:
            s_mov_b32 s9, 7
            s_setpc_b64 s[6:7]
        """,
        "cases": [case("end_by_null", s={10: 0, 11: 0})],
    },
    {
        "name": "clocks_msgs",
        "asm": """
            s_memtime s[2:3]
            s_memrealtime s[4:5]
            s_waitcnt lgkmcnt(0)
            s_mov_b32 m0, 0x42
            s_sendmsg sendmsg(MSG_INTERRUPT)
            s_nop 3
            s_memtime s[6:7]
            s_waitcnt lgkmcnt(0)
            s_endpgm
        """,
        "cases": [case("base")],
    },
    {
        "name": "vskip",
        "asm": """
            s_setvskip 1, 0
            v_add_u32 v1, v1, 1
            s_add_u32 s2, s2, 1
            s_setvskip 0, 0
            v_add_u32 v2, v2, 1
            s_endpgm
        """,
        "cases": [case("base")],
    },
    {
        "name": "barrier_icache",
        "asm": """
            s_mov_b32 s2, 1
            s_barrier
            s_mov_b32 s3, 2
            s_icache_inv
            s_mov_b32 s4, 3
            s_endpgm
        """,
        "cases": [case("base")],
    },
    {
        "name": "alu_exception",
        "asm": """
            v_mul_f32 v1, v2, v2
            v_add_u32 v3, v3, 1
            s_endpgm
        """,
        "cases": [case("overflow_enabled", mode=0x000003F0 | (0x7F << 12),
                       v={2: lanes(lambda l: 0x7F7FFFFF)}),
                  case("overflow_disabled", mode=0x000003F0, v={2: lanes(lambda l: 0x7F7FFFFF)})],
    },
    {
        "name": "exec_error",
        "asm": """
            s_mov_b32 s2, 1
            v_rcp_f32 v1, v2
            s_mov_b32 s3, 2
            s_endpgm
        """,
        "cases": [case("unsupported_operand", sem=3, v={2: lanes(lambda l: 0)})],
    },
    {
        "name": "kernel_saxpy",
        "asm": """
            v_lshlrev_b32 v1, 2, v0
            s_mov_b32 s6, 0
        loop:
            global_load_dword v2, v1, s[0:1]
            global_load_dword v3, v1, s[2:3]
            s_waitcnt vmcnt(0)
            v_mad_u32_u24 v4, v2, s4, v3
            global_store_dword v1, v4, s[2:3]
            v_add_u32 v1, 0x100, v1
            s_add_u32 s6, s6, 1
            s_cmp_lt_u32 s6, s5
            s_cbranch_scc1 loop
            ds_write_b32 v1, v4
            s_waitcnt lgkmcnt(0) vmcnt(0)
            s_endpgm
        """,
        "cases": [case("n4", s={**gbase(), 2: (G + 0x4000) & 0xFFFFFFFF, 3: G >> 32, 4: 3, 5: 4},
                       v={0: LANE}),
                  case("n4_retry", s={**gbase(), 2: (G + 0x4000) & 0xFFFFFFFF, 3: G >> 32, 4: 3,
                                      5: 4},
                       v={0: LANE}, script=[(1, "unavailable"), (5, "unavailable"),
                                            (6, "unavailable")])],
    },
    {
        "name": "cache_ops",
        "asm": """
            s_mov_b32 s2, 1
            s_dcache_wb
            s_dcache_inv
            s_mov_b32 s3, 2
            buffer_wbl2
            s_mov_b32 s4, 3
            buffer_inv
            s_mov_b32 s5, 4
            buffer_wbl2 sc1
            s_mov_b32 s6, 5
            buffer_inv sc1
            s_mov_b32 s7, 6
            s_endpgm
        """,
        "cases": [case("base")],
    },
    {
        "name": "nested_loop",
        "asm": """
            s_mov_b32 s2, 0
        outer:
            s_mov_b32 s3, 0
        inner:
            v_add_u32 v1, v1, 1
            s_add_u32 s3, s3, 1
            s_cmp_lt_u32 s3, s5
            s_cbranch_scc1 inner
            v_add_u32 v2, v2, v1
            s_add_u32 s2, s2, 1
            s_cmp_lt_u32 s2, s4
            s_cbranch_scc1 outer
            s_endpgm
        """,
        "cases": [case("3x4", s={4: 3, 5: 4})],
    },
    {
        "name": "scratch",
        "asm": """
            scratch_store_dword v0, v1, off
            scratch_load_dword v2, v0, off
            s_waitcnt vmcnt(0)
            v_add_u32 v3, v2, 1
            scratch_store_dword v0, v3, off offset:64
            s_waitcnt vmcnt(0)
            s_endpgm
        """,
        "cases": [case("base", v={0: lanes(lambda l: 0)}, flat_scratch=0x200000000)],
    },
    {
        "name": "atomic_fault",
        "asm": """
            global_atomic_add v3, v0, v1, s[0:1] sc0
            s_waitcnt vmcnt(0)
            s_endpgm
        """,
        "cases": [case("read_only", s=gbase(RO & 0xFFFFFFFF), v={0: LANE4})],
    },
    {
        "name": "smem_retry",
        "asm": """
            s_load_dwordx4 s[4:7], s[0:1], 0x20
            s_mov_b32 s8, 1
            s_waitcnt lgkmcnt(0)
            s_store_dword s4, s[0:1], 0x100
            s_waitcnt lgkmcnt(0)
            s_endpgm
        """,
        "cases": [case("load", s=gbase(), script=[(0, "unavailable")]),
                  case("store", s=gbase(), script=[(4, "unavailable"), (5, "unavailable")])],
    },
    {
        "name": "store_retry",
        "asm": """
            global_store_dwordx2 v0, v[2:3], s[0:1] offset:128
            v_add_u32 v4, v4, 1
            s_waitcnt vmcnt(0)
            s_endpgm
        """,
        "cases": [case("twice", s=gbase(), v={0: lanes(lambda l: 8 * l)},
                       script=[(0, "unavailable"), (1, "unavailable")])],
    },
    {
        "name": "trap_loop",
        "asm": """
            s_mov_b32 s2, 0
        loop:
            s_trap 4
            s_add_u32 s2, s2, 1
            s_cmp_lt_u32 s2, 3
            s_cbranch_scc1 loop
            s_endpgm
        """,
        "cases": [case("rfe", handler="rfe_skip"), case("nested", handler="nested")],
    },
    {
        "name": "halt",
        "asm": """
            s_mov_b32 s2, 1
            s_sethalt 1
            s_mov_b32 s3, 2
            s_endpgm
        """,
        "cases": [case("base")],
    },
    {
        "name": "lane_ops",
        "asm": """
            v_readfirstlane_b32 s2, v1
            v_readlane_b32 s3, v1, 5
            v_writelane_b32 v2, s3, 7
            v_mov_b32_dpp v3, v1 quad_perm:[1,0,3,2] row_mask:0xf bank_mask:0xf
            s_bcnt1_i32_b64 s4, exec
            v_mbcnt_lo_u32_b32 v4, -1, 0
            v_mbcnt_hi_u32_b32 v4, -1, v4
            s_endpgm
        """,
        "cases": [case("base"), case("exec_sparse", exec=0x0123456789ABCDEF)],
    },
]
