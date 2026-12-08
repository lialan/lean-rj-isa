// SPDX-License-Identifier: MIT
//
// lean-rj-isa Phase 1 pilot fixture (issue P9): one gfx950 kernel that executes
// the four pilot forms many times with varied inputs:
//
//   s_add_u32      SOP2  cdna4 class 127
//   v_mov_b32_e32  VOP1  cdna4 class 265
//   v_add_f32_e32  VOP2  cdna4 class 551
//   v_add_f32_e64  VOP3  cdna4 class 805
//
// The forms are inline asm, so the compiler cannot fold, contract or re-encode
// them. oracle/baseline/harness/native_launch.cpp runs the kernel unchanged:
// the kernarg is {const float *A, const float *B, float *C, unsigned N} and the
// harness fills A[i] = (i % 17) * 0.1f, B[i] = (i % 13) * 0.1f.
//
// Launch (oracle/pilot/manifest.json): N = 80, grid 192, workgroup 64, so
// there are 3 waves. Thread gid < N writes the NRES = 80 results of the table
// below to C[gid * NRES + k], which covers C (N * N floats) exactly. Wave 0 is
// fully in bounds, wave 1 has 16 lanes in bounds (partial EXEC) and wave 2
// leaves through s_cbranch_execz.
//
// Operands of thread gid:
//   a = A[gid], b = B[gid]                    normal values, a or b is +0.0 on some lanes
//   x = kSpecial[gid & 15]                    special values, see the table
//   yJ = kSpecial[((gid >> 4) + 4 * J) & 15]  J = 0..3; in wave 0, (x, y0..y3)
//                                             covers all 256 ordered pairs
//   sf = wg + 0x3f800000 (s_add_u32)          1.0f in wave 0, 1.0f + 1 ulp in wave 1
//
// Slots k of C[gid * NRES + k] (MODE is the dispatched MODE unless stated):
//   0-9    v_add_f32_e32: a+b, x+y0..y3, 0x40490fdb (literal)+a, -4.0+x,
//          sf (SGPR)+x, x+a, 0.15915494 (inline 1/(2pi))+y1
//   10-28  v_add_f32_e64: x+y0, -x+y1, x+-y2, |x|+y3, x+|y0|, -|x|+|y1|,
//          |x|+-|y2|, -x+-y3, x+y0 clamp, -x+|y1| clamp, a+b mul:2,
//          x+y2 mul:4, x+y3 div:2, -a+b clamp mul:2, 0.5+-x, sf (SGPR)+|x|,
//          x+-x (one register), a+x clamp div:2, -|x|+a mul:2
//   29-33  round toward zero: e32 a+b, e32 x+y0, e64 a+-b, e64 x+y1 clamp,
//          e64 x+y2 mul:2
//   34-36  round toward +inf: e32 a+b, e32 x+y3, e64 x+-y0
//   37-40  round toward -inf: e32 a+b, e32 x+y1, e64 x+-x, e64 -|a|+|b|
//   41-44  f32 denormals flushed (in and out): e32 x+y0, e32 x+y2,
//          e64 x+y3 mul:2, e64 |x|+-y1
//   45-46  f32 denormal inputs kept, outputs flushed: e32 x+y1, e64 x+-y2
//   47-48  f32 denormal inputs flushed, outputs kept: e32 x+y3, e64 -x+y0
//   49-50  DX10_CLAMP off: e64 x+y0 clamp, e64 x+y1 clamp mul:2
//   51-52  IEEE off: e32 x+y2, e64 x+y3
//   53-55  round toward zero and denormals flushed: e32 x+y0, e64 -x+y1 div:2,
//          e32 a+b
//   56     v_mov_b32_e32 of MODE[9:0] as dispatched (s_getreg_b32)
//   57-62  v_mov_b32_e32: copy of slot 39, literal 0x7fc0dead, inline
//          0.15915494, inline -16, exec_lo, exec_hi
//   63-73  s_add_u32 results through v_mov_b32_e32 (SGPR source):
//          63/64 wg + 0xffffffff and its carry (SCC set in waves 1 and 2)
//          65/66 N + 0xffffffb0 and its carry (wraps to 0, carry 1)
//          67/68 N + 0x7fffffff and its carry (no carry)
//          69/70 slot 63 + slot 67 and its carry (carry in wave 0 only)
//          71/72 N + -16 (inline constant) and its carry (carry 1)
//          73    wg + 64 (inline constant)
//   74     x, then v_add_f32_e64 x+-y0 only when wg + 0xffffffff carries
//          (s_cbranch_scc0 on the s_add_u32 SCC skips the add in wave 0)
//   75     divergent if/else, (gid & 3) == 1: e64 x+-a, else e32 y0+b
//   76-78  EXEC = 0: v_add_f32_e32, v_add_f32_e64 clamp and v_mov_b32_e32
//          leave their destinations (x, y0, a) unchanged
//   79     e32 x+x (one register)

#include <hip/hip_runtime.h>
#include <stdint.h>

#define NRES 80

// Special f32 operands (bit patterns).
static __device__ const uint32_t kSpecial[16] = {
    0x00000000u, //  0 +0
    0x80000000u, //  1 -0
    0x00000001u, //  2 +smallest denormal (2^-149)
    0x807fffffu, //  3 -largest denormal
    0x00800000u, //  4 +smallest normal (2^-126)
    0x80800001u, //  5 -(2^-126 + 2^-149)
    0x7f7fffffu, //  6 +largest finite
    0xff7fffffu, //  7 -largest finite
    0x7f800000u, //  8 +inf
    0xff800000u, //  9 -inf
    0x7fc00000u, // 10 quiet NaN
    0xffc12345u, // 11 negative quiet NaN with payload
    0x7f800001u, // 12 signaling NaN
    0x3f800000u, // 13 1.0
    0xbf7fffffu, // 14 -(1 - 2^-24)
    0x33800000u, // 15 2^-24
};

#define E32(k, s0, s1)                                                                             \
  do {                                                                                             \
    float r_;                                                                                      \
    asm volatile("v_add_f32_e32 %0, %1, %2" : "=v"(r_) : "v"(s0), "v"(s1));                       \
    out[k] = r_;                                                                                   \
  } while (0)

// MOD is the operand text after the destination, for example "-%1, |%2| clamp".
#define E64(k, MOD, s0, s1)                                                                        \
  do {                                                                                             \
    float r_;                                                                                      \
    asm volatile("v_add_f32_e64 %0, " MOD : "=v"(r_) : "v"(s0), "v"(s1));                         \
    out[k] = r_;                                                                                   \
  } while (0)

// Stores an SGPR through v_mov_b32_e32.
#define MOVS(k, sv)                                                                                \
  do {                                                                                             \
    float r_;                                                                                      \
    asm volatile("v_mov_b32_e32 %0, %1" : "=v"(r_) : "s"(sv));                                     \
    out[k] = r_;                                                                                   \
  } while (0)

// Bracket each MODE section (one asm block): save MODE[9:0] (round, denorm,
// DX10_CLAMP, IEEE) in the SGPR operand %[sv], and restore it afterwards.
#define MODE_SAVE "s_getreg_b32 %[sv], hwreg(HW_REG_MODE, 0, 10)\n\t"
#define MODE_RESTORE "s_setreg_b32 hwreg(HW_REG_MODE, 0, 10), %[sv]\n\ts_nop 1"

extern "C" __global__ void pilot_alu(const float *__restrict__ A, const float *__restrict__ B,
                                     float *__restrict__ C, unsigned N) {
  constexpr unsigned BLOCK_SIZE = 64;
  const unsigned wg = blockIdx.x;
  const unsigned gid = wg * BLOCK_SIZE + threadIdx.x;

  // Runs in every wave, also the one that is entirely out of bounds.
  unsigned lo1, c1, sf;
  asm volatile("s_add_u32 %[lo1], %[wg], 0xffffffff\n\t"
               "s_cselect_b32 %[c1], 1, 0\n\t"
               "s_add_u32 %[sf], %[wg], 0x3f800000"
               : [lo1] "=&s"(lo1), [c1] "=&s"(c1), [sf] "=&s"(sf)
               : [wg] "s"(wg)
               : "scc");

  if (gid < N && NRES <= N) {
    float *out = C + gid * NRES;
    const float a = A[gid];
    const float b = B[gid];
    const unsigned j = gid >> 4;
    const float x = __uint_as_float(kSpecial[gid & 15]);
    const float y0 = __uint_as_float(kSpecial[j & 15]);
    const float y1 = __uint_as_float(kSpecial[(j + 4) & 15]);
    const float y2 = __uint_as_float(kSpecial[(j + 8) & 15]);
    const float y3 = __uint_as_float(kSpecial[(j + 12) & 15]);

    // ---- v_add_f32_e32 (VOP2) ----
    E32(0, a, b);
    E32(1, x, y0);
    E32(2, x, y1);
    E32(3, x, y2);
    E32(4, x, y3);
    {
      float r0, r1, r2, r3;
      asm volatile("v_add_f32_e32 %0, 0x40490fdb, %4\n\t"
                   "v_add_f32_e32 %1, -4.0, %5\n\t"
                   "v_add_f32_e32 %2, %6, %5\n\t"
                   "v_add_f32_e32 %3, 0.15915494, %7"
                   : "=&v"(r0), "=&v"(r1), "=&v"(r2), "=&v"(r3)
                   : "v"(a), "v"(x), "s"(sf), "v"(y1));
      out[5] = r0;
      out[6] = r1;
      out[7] = r2;
      out[9] = r3;
    }
    E32(8, x, a);

    // ---- v_add_f32_e64 (VOP3) ----
    E64(10, "%1, %2", x, y0);
    E64(11, "-%1, %2", x, y1);
    E64(12, "%1, -%2", x, y2);
    E64(13, "|%1|, %2", x, y3);
    E64(14, "%1, |%2|", x, y0);
    E64(15, "-|%1|, |%2|", x, y1);
    E64(16, "|%1|, -|%2|", x, y2);
    E64(17, "-%1, -%2", x, y3);
    E64(18, "%1, %2 clamp", x, y0);
    E64(19, "-%1, |%2| clamp", x, y1);
    E64(20, "%1, %2 mul:2", a, b);
    E64(21, "%1, %2 mul:4", x, y2);
    E64(22, "%1, %2 div:2", x, y3);
    E64(23, "-%1, %2 clamp mul:2", a, b);
    {
      float r0, r1, r2;
      asm volatile("v_add_f32_e64 %0, 0.5, -%3\n\t"
                   "v_add_f32_e64 %1, %4, |%3|\n\t"
                   "v_add_f32_e64 %2, %3, -%3"
                   : "=&v"(r0), "=&v"(r1), "=&v"(r2)
                   : "v"(x), "s"(sf));
      out[24] = r0;
      out[25] = r1;
      out[26] = r2;
    }
    E64(27, "%1, %2 clamp div:2", a, x);
    E64(28, "-|%1|, %2 mul:2", x, a);

    // ---- v_add_f32 under a different MODE ----
    unsigned mode_saved;
    {
      unsigned sv;
      float r0, r1, r2, r3, r4;
      asm volatile(MODE_SAVE "s_setreg_imm32_b32 hwreg(HW_REG_MODE, 0, 2), 3\n\t"
                             "s_nop 1\n\t"
                             "v_add_f32_e32 %[r0], %[a], %[b]\n\t"
                             "v_add_f32_e32 %[r1], %[x], %[y0]\n\t"
                             "v_add_f32_e64 %[r2], %[a], -%[b]\n\t"
                             "v_add_f32_e64 %[r3], %[x], %[y1] clamp\n\t"
                             "v_add_f32_e64 %[r4], %[x], %[y2] mul:2\n\t" MODE_RESTORE
                   : [sv] "=&s"(sv), [r0] "=&v"(r0), [r1] "=&v"(r1), [r2] "=&v"(r2),
                     [r3] "=&v"(r3), [r4] "=&v"(r4)
                   : [a] "v"(a), [b] "v"(b), [x] "v"(x), [y0] "v"(y0), [y1] "v"(y1),
                     [y2] "v"(y2));
      out[29] = r0;
      out[30] = r1;
      out[31] = r2;
      out[32] = r3;
      out[33] = r4;
    }
    {
      unsigned sv;
      float r0, r1, r2;
      asm volatile(MODE_SAVE "s_setreg_imm32_b32 hwreg(HW_REG_MODE, 0, 2), 1\n\t"
                             "s_nop 1\n\t"
                             "v_add_f32_e32 %[r0], %[a], %[b]\n\t"
                             "v_add_f32_e32 %[r1], %[x], %[y3]\n\t"
                             "v_add_f32_e64 %[r2], %[x], -%[y0]\n\t" MODE_RESTORE
                   : [sv] "=&s"(sv), [r0] "=&v"(r0), [r1] "=&v"(r1), [r2] "=&v"(r2)
                   : [a] "v"(a), [b] "v"(b), [x] "v"(x), [y0] "v"(y0), [y3] "v"(y3));
      out[34] = r0;
      out[35] = r1;
      out[36] = r2;
    }
    float rd_x_minus_x;
    {
      unsigned sv;
      float r0, r1, r3;
      asm volatile(MODE_SAVE "s_setreg_imm32_b32 hwreg(HW_REG_MODE, 0, 2), 2\n\t"
                             "s_nop 1\n\t"
                             "v_add_f32_e32 %[r0], %[a], %[b]\n\t"
                             "v_add_f32_e32 %[r1], %[x], %[y1]\n\t"
                             "v_add_f32_e64 %[r2], %[x], -%[x]\n\t"
                             "v_add_f32_e64 %[r3], -|%[a]|, |%[b]|\n\t" MODE_RESTORE
                   : [sv] "=&s"(sv), [r0] "=&v"(r0), [r1] "=&v"(r1),
                     [r2] "=&v"(rd_x_minus_x), [r3] "=&v"(r3)
                   : [a] "v"(a), [b] "v"(b), [x] "v"(x), [y1] "v"(y1));
      out[37] = r0;
      out[38] = r1;
      out[39] = rd_x_minus_x;
      out[40] = r3;
    }
    {
      unsigned sv;
      float r0, r1, r2, r3;
      asm volatile(MODE_SAVE "s_setreg_imm32_b32 hwreg(HW_REG_MODE, 4, 2), 0\n\t"
                             "s_nop 1\n\t"
                             "v_add_f32_e32 %[r0], %[x], %[y0]\n\t"
                             "v_add_f32_e32 %[r1], %[x], %[y2]\n\t"
                             "v_add_f32_e64 %[r2], %[x], %[y3] mul:2\n\t"
                             "v_add_f32_e64 %[r3], |%[x]|, -%[y1]\n\t" MODE_RESTORE
                   : [sv] "=&s"(sv), [r0] "=&v"(r0), [r1] "=&v"(r1), [r2] "=&v"(r2),
                     [r3] "=&v"(r3)
                   : [x] "v"(x), [y0] "v"(y0), [y1] "v"(y1), [y2] "v"(y2), [y3] "v"(y3));
      out[41] = r0;
      out[42] = r1;
      out[43] = r2;
      out[44] = r3;
    }
    {
      unsigned sv;
      float r0, r1;
      asm volatile(MODE_SAVE "s_setreg_imm32_b32 hwreg(HW_REG_MODE, 4, 2), 1\n\t"
                             "s_nop 1\n\t"
                             "v_add_f32_e32 %[r0], %[x], %[y1]\n\t"
                             "v_add_f32_e64 %[r1], %[x], -%[y2]\n\t" MODE_RESTORE
                   : [sv] "=&s"(sv), [r0] "=&v"(r0), [r1] "=&v"(r1)
                   : [x] "v"(x), [y1] "v"(y1), [y2] "v"(y2));
      out[45] = r0;
      out[46] = r1;
    }
    {
      unsigned sv;
      float r0, r1;
      asm volatile(MODE_SAVE "s_setreg_imm32_b32 hwreg(HW_REG_MODE, 4, 2), 2\n\t"
                             "s_nop 1\n\t"
                             "v_add_f32_e32 %[r0], %[x], %[y3]\n\t"
                             "v_add_f32_e64 %[r1], -%[x], %[y0]\n\t" MODE_RESTORE
                   : [sv] "=&s"(sv), [r0] "=&v"(r0), [r1] "=&v"(r1)
                   : [x] "v"(x), [y0] "v"(y0), [y3] "v"(y3));
      out[47] = r0;
      out[48] = r1;
    }
    {
      unsigned sv;
      float r0, r1;
      asm volatile(MODE_SAVE "s_setreg_imm32_b32 hwreg(HW_REG_MODE, 8, 1), 0\n\t"
                             "s_nop 1\n\t"
                             "v_add_f32_e64 %[r0], %[x], %[y0] clamp\n\t"
                             "v_add_f32_e64 %[r1], %[x], %[y1] clamp mul:2\n\t" MODE_RESTORE
                   : [sv] "=&s"(sv), [r0] "=&v"(r0), [r1] "=&v"(r1)
                   : [x] "v"(x), [y0] "v"(y0), [y1] "v"(y1));
      out[49] = r0;
      out[50] = r1;
    }
    {
      unsigned sv;
      float r0, r1;
      asm volatile(MODE_SAVE "s_setreg_imm32_b32 hwreg(HW_REG_MODE, 9, 1), 0\n\t"
                             "s_nop 1\n\t"
                             "v_add_f32_e32 %[r0], %[x], %[y2]\n\t"
                             "v_add_f32_e64 %[r1], %[x], %[y3]\n\t" MODE_RESTORE
                   : [sv] "=&s"(sv), [r0] "=&v"(r0), [r1] "=&v"(r1)
                   : [x] "v"(x), [y2] "v"(y2), [y3] "v"(y3));
      out[51] = r0;
      out[52] = r1;
    }
    {
      float r0, r1, r2;
      // MODE[5:0] = 0x03: f32 round toward zero, f64/f16 round to nearest,
      // f32 denormals flushed.
      asm volatile(MODE_SAVE "s_setreg_imm32_b32 hwreg(HW_REG_MODE, 0, 6), 3\n\t"
                             "s_nop 1\n\t"
                             "v_add_f32_e32 %[r0], %[x], %[y0]\n\t"
                             "v_add_f32_e64 %[r1], -%[x], %[y1] div:2\n\t"
                             "v_add_f32_e32 %[r2], %[a], %[b]\n\t" MODE_RESTORE
                   : [sv] "=&s"(mode_saved), [r0] "=&v"(r0), [r1] "=&v"(r1), [r2] "=&v"(r2)
                   : [a] "v"(a), [b] "v"(b), [x] "v"(x), [y0] "v"(y0), [y1] "v"(y1));
      out[53] = r0;
      out[54] = r1;
      out[55] = r2;
    }
    MOVS(56, mode_saved);

    // ---- v_mov_b32_e32 (VOP1) ----
    {
      float r0, r1, r2, r3, r4, r5;
      asm volatile("v_mov_b32_e32 %0, %6\n\t"
                   "v_mov_b32_e32 %1, 0x7fc0dead\n\t"
                   "v_mov_b32_e32 %2, 0.15915494\n\t"
                   "v_mov_b32_e32 %3, -16\n\t"
                   "v_mov_b32_e32 %4, exec_lo\n\t"
                   "v_mov_b32_e32 %5, exec_hi"
                   : "=&v"(r0), "=&v"(r1), "=&v"(r2), "=&v"(r3), "=&v"(r4), "=&v"(r5)
                   : "v"(rd_x_minus_x));
      out[57] = r0;
      out[58] = r1;
      out[59] = r2;
      out[60] = r3;
      out[61] = r4;
      out[62] = r5;
    }

    // ---- s_add_u32 (SOP2), observed through v_mov_b32_e32 ----
    {
      unsigned lo2, c2, lo3, c3, lo4, c4, lo5, c5, lo6;
      asm volatile("s_add_u32 %[lo2], %[n], 0xffffffb0\n\t"
                   "s_cselect_b32 %[c2], 1, 0\n\t"
                   "s_add_u32 %[lo3], %[n], 0x7fffffff\n\t"
                   "s_cselect_b32 %[c3], 1, 0\n\t"
                   "s_add_u32 %[lo4], %[lo1], %[lo3]\n\t"
                   "s_cselect_b32 %[c4], 1, 0\n\t"
                   "s_add_u32 %[lo5], %[n], -16\n\t"
                   "s_cselect_b32 %[c5], 1, 0\n\t"
                   "s_add_u32 %[lo6], %[wg], 64"
                   : [lo2] "=&s"(lo2), [c2] "=&s"(c2), [lo3] "=&s"(lo3), [c3] "=&s"(c3),
                     [lo4] "=&s"(lo4), [c4] "=&s"(c4), [lo5] "=&s"(lo5), [c5] "=&s"(c5),
                     [lo6] "=&s"(lo6)
                   : [n] "s"(N), [wg] "s"(wg), [lo1] "s"(lo1)
                   : "scc");
      MOVS(63, lo1);
      MOVS(64, c1);
      MOVS(65, lo2);
      MOVS(66, c2);
      MOVS(67, lo3);
      MOVS(68, c3);
      MOVS(69, lo4);
      MOVS(70, c4);
      MOVS(71, lo5);
      MOVS(72, c5);
      MOVS(73, lo6);
    }

    // ---- branch on the s_add_u32 carry ----
    {
      unsigned t;
      float r;
      asm volatile("v_mov_b32_e32 %[r], %[x]\n\t"
                   "s_add_u32 %[t], %[wg], 0xffffffff\n\t"
                   "s_cbranch_scc0 .Lpilot_no_carry%=\n\t"
                   "v_add_f32_e64 %[r], %[x], -%[y0]\n"
                   ".Lpilot_no_carry%=:"
                   : [r] "=&v"(r), [t] "=&s"(t)
                   : [x] "v"(x), [y0] "v"(y0), [wg] "s"(wg)
                   : "scc");
      out[74] = r;
    }

    // ---- divergent region: partial EXEC inside full waves ----
    {
      float r;
      if ((gid & 3) == 1) {
        asm volatile("v_add_f32_e64 %0, %1, -%2" : "=v"(r) : "v"(x), "v"(a));
      } else {
        asm volatile("v_add_f32_e32 %0, %1, %2" : "=v"(r) : "v"(y0), "v"(b));
      }
      out[75] = r;
    }

    // ---- EXEC = 0: no lane is written ----
    {
      uint64_t saved;
      float z0 = x, z1 = y0, z2 = a;
      asm volatile("s_mov_b64 %[sv], exec\n\t"
                   "s_mov_b64 exec, 0\n\t"
                   "v_add_f32_e32 %[z0], %[p], %[q]\n\t"
                   "v_add_f32_e64 %[z1], -%[p], |%[q]| clamp\n\t"
                   "v_mov_b32_e32 %[z2], %[q]\n\t"
                   "s_mov_b64 exec, %[sv]"
                   : [sv] "=&s"(saved), [z0] "+v"(z0), [z1] "+v"(z1), [z2] "+v"(z2)
                   : [p] "v"(y1), [q] "v"(y2));
      out[76] = z0;
      out[77] = z1;
      out[78] = z2;
    }

    {
      float r;
      asm volatile("v_add_f32_e32 %0, %1, %1" : "=v"(r) : "v"(x));
      out[79] = r;
    }
  }
}
