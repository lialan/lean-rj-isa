// SPDX-License-Identifier: MIT
// gfx1250 shadow kernel for the V6 report (docs/v5.md, "V6 on gfx1250"): executes
// V_PERMLANE16_B32 (class 842) and V_PERMLANEX16_B32 (class 843) under the rocjitsu CLI, in the
// uniform form of PR #247220 (`old` = `src0` = a kernel argument, no FI, no BOUND_CTRL), with
// per-lane operands, and with a partial EXEC. The host checks every lane against the ISA's
// selection rule; the process exits 0 only when all match. scripts/v6_kernels5.sh builds it and
// runs it in shadow mode.
#include <hip/hip_runtime.h>

#include <cstdint>
#include <cstdio>

constexpr uint32_t kLanes = 32;
constexpr uint32_t kOuts = 6;

__global__ void permlane(const uint32_t* in, uint32_t* out, uint32_t s1, uint32_t s2, uint32_t u) {
  uint32_t l = threadIdx.x;
  uint32_t v = in[l];
  uint32_t o = in[l + kLanes];
  out[l + 0 * kLanes] = __builtin_amdgcn_permlane16(u, u, s1, s2, false, false);
  out[l + 1 * kLanes] = __builtin_amdgcn_permlanex16(u, u, s1, s2, false, false);
  out[l + 2 * kLanes] = __builtin_amdgcn_permlane16(o, v, s1, s2, false, false);
  out[l + 3 * kLanes] = __builtin_amdgcn_permlanex16(o, v, s1, s2, false, false);
  uint32_t a = 0xdeadbeefu, b = 0xdeadbeefu;
  if (l % 3 != 0) {
    a = __builtin_amdgcn_permlane16(o, v, s1, s2, false, false);
    b = __builtin_amdgcn_permlanex16(o, v, s1, s2, false, false);
  }
  out[l + 4 * kLanes] = a;
  out[l + 5 * kLanes] = b;
}

// Lane l's result: the source lane is the selected lane of l's row (`cross`: of the other row);
// an inactive source lane leaves `old` (no FI, no BOUND_CTRL).
static uint32_t expect(bool cross, bool partial, const uint32_t* old, const uint32_t* src,
                       uint32_t s1, uint32_t s2, uint32_t l) {
  auto active = [&](uint32_t k) { return !partial || k % 3 != 0; };
  if (!active(l))
    return 0xdeadbeefu;
  uint32_t i = l % 16, row = l / 16;
  uint32_t sel = (i < 8 ? (s1 >> (4 * i)) : (s2 >> (4 * (i - 8)))) & 0xF;
  uint32_t k = (cross ? 1 - row : row) * 16 + sel;
  return active(k) ? src[k] : old[l];
}

int main() {
  const uint32_t sels[][2] = {{0x76543210u, 0xfedcba98u}, {0x89abcdefu, 0x01234567u},
                              {0x00000000u, 0xffffffffu}, {0x3f2e1d0cu, 0x7b6a5948u},
                              {0x13579bdfu, 0x02468aceu}};
  uint32_t host_in[2 * kLanes], host_out[kOuts * kLanes];
  uint32_t x = 0x9e3779b9u;
  for (uint32_t& w : host_in) {
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    w = x;
  }
  uint32_t *in = nullptr, *out = nullptr;
  if (hipMalloc(&in, sizeof host_in) != hipSuccess || hipMalloc(&out, sizeof host_out) != hipSuccess)
    return 2;
  if (hipMemcpy(in, host_in, sizeof host_in, hipMemcpyHostToDevice) != hipSuccess)
    return 2;
  int bad = 0, checked = 0;
  for (uint32_t c = 0; c < sizeof sels / sizeof sels[0]; ++c) {
    uint32_t s1 = sels[c][0], s2 = sels[c][1], u = 0x5eed0000u + c;
    hipLaunchKernelGGL(permlane, dim3(1), dim3(kLanes), 0, 0, in, out, s1, s2, u);
    if (hipDeviceSynchronize() != hipSuccess ||
        hipMemcpy(host_out, out, sizeof host_out, hipMemcpyDeviceToHost) != hipSuccess)
      return 2;
    uint32_t us[kLanes];
    for (uint32_t& w : us)
      w = u;
    for (uint32_t l = 0; l < kLanes; ++l) {
      const uint32_t want[kOuts] = {
          expect(false, false, us, us, s1, s2, l),
          expect(true, false, us, us, s1, s2, l),
          expect(false, false, host_in + kLanes, host_in, s1, s2, l),
          expect(true, false, host_in + kLanes, host_in, s1, s2, l),
          expect(false, true, host_in + kLanes, host_in, s1, s2, l),
          expect(true, true, host_in + kLanes, host_in, s1, s2, l)};
      for (uint32_t k = 0; k < kOuts; ++k) {
        ++checked;
        if (host_out[l + k * kLanes] != want[k]) {
          if (bad < 8)
            std::printf("mismatch: selectors %u output %u lane %u: got 0x%08x want 0x%08x\n", c, k,
                        l, host_out[l + k * kLanes], want[k]);
          ++bad;
        }
      }
    }
  }
  std::printf("permlane16: %d of %d lane results differ from the ISA rule\n", bad, checked);
  hipFree(in);
  hipFree(out);
  return bad ? 1 : 0;
}
