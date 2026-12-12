#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""V6 kernels of the generated gfx1250 proofs (docs/auto.md, "V6 without hand-written kernels").

For every entry of oracle/isadiff/cdna5/auto/manifest.json that oracle/isadiff/cdna5/auto/
status.json lists as PROVED, write oracle/v6/cdna5/auto/<Module>.hip: a gfx1250 HIP kernel that

* loads per-lane values into the region's VGPRs (the contract's live-in, written and live-out
  VGPRs) and uniform values into its live-in SGPRs s0-s29 (and VCC_LO / M0 when live-in),
* ANDs EXEC_LO with a mask (full, every third lane off, one lane, ...; never zero: the contract's
  exec_nonzero), runs the side's words as inline asm `.long` (clobbering every register it sets
  or the contract lets the side write), restores EXEC_LO,
* does that for the old side and then, from the same inputs, for the new side, and stores every
  lane of the contract's live-out VGPRs of both, and the written live-out scalars (SGPRs s0-s29,
  VCC_LO, VCC_HI; SCC through S_CSELECT_B32), read after an S_WAIT_ALU 0.

The host runs 24 input rounds and exits 0 only when the two sides agree on every lane of every
live-out VGPR (inactive lanes included: both keep the loaded value) and on every written live-out
scalar. scripts/v6_kernels5.sh
builds and runs the kernels in native and shadow mode next to the hand-written ones;
`tools/v6_report.py --arch cdna5 --refresh-auto` stores their shadow counters in
oracle/v6/cdna5/auto/v6_shadow.json, and the report registers the PROVED entries' theorems.

  auto5_v6.py [--check]    write the kernels and remove stale ones; --check compares instead
"""

import argparse
import json
import re
import sys
import textwrap
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parent))
import export_lean  # noqa: E402

MANIFEST = ROOT / "oracle/isadiff/cdna5/auto/manifest.json"
STATUS = ROOT / "oracle/isadiff/cdna5/auto/status.json"
OUT = ROOT / "oracle/v6/cdna5/auto"
LANES = 32
MASKS = [0xFFFFFFFF, sum(1 << lane for lane in range(LANES) if lane % 3), 0x00000001,
         0x80000000, 0x0000FFFF, 0xFFFF0000, 0x5A5A5A5A, 0x00010000]


class Refused(Exception):
    pass


def names(text):
    return [x for x in (text or "").split(",") if x]


def scalar_outs(c, writes):
    """The written live-out scalars of the contract: SGPRs s0-s29, VCC_LO, VCC_HI, SCC."""
    out = []
    for r in names(c.get("observable")):
        if r not in writes:
            continue
        m = re.fullmatch(r"s(\d+)", r)
        if not ((m and int(m.group(1)) < 30) or r in ("vcc_lo", "vcc_hi", "scc")):
            raise Refused(f"written live-out {r} outside s0-s29, VCC and SCC")
        out.append(r)
    return out


def regs(contract):
    """(VGPRs to load, live-out VGPRs, uniform inputs, clobbered SGPRs, written live-out
    scalars)."""
    c = contract
    vg = set()
    for f in ("vgpr_entry_equal", "vgpr_writes_old", "vgpr_writes_new", "vgpr_observable"):
        for r in names(c.get(f)):
            m = re.fullmatch(r"v(\d+)", r)
            if not m:
                raise Refused(f"{f} names {r!r}, not a single VGPR")
            vg.add(int(m.group(1)))
    outs = sorted(int(r[1:]) for r in names(c.get("vgpr_observable")))
    uni = []
    for r in names(c.get("entry_equal")):
        m = re.fullmatch(r"s(\d+)", r)
        if (m and int(m.group(1)) < 30) or r in ("vcc_lo", "m0"):
            uni.append(r)
    writes = set()
    for f in ("declared_writes_old", "declared_writes_new"):
        writes.update(names(c.get(f)))
    if any(w.startswith("exec") for w in writes):
        raise Refused("a side writes EXEC")
    souts = scalar_outs(c, writes)
    if not outs and not souts:
        raise Refused("no live-out VGPR and no written live-out SGPR, VCC or SCC")
    return sorted(vg), outs, uni, writes, souts


def save_reg(used):
    for n in range(29, 3, -1):
        if f"s{n}" not in used:
            return f"s{n}"
    raise Refused("no free SGPR to save EXEC_LO in")


def clobber_name(r):
    return "vcc" if r in ("vcc_lo", "vcc_hi") else r


def asm_block(side, words_lines, vg, outs, uni, save, clobbers, souts=()):
    """The inline asm statement of one side."""
    out = []
    for r in vg:
        out.append(f'"v_mov_b32 v{r}, %[i{r}]\\n\\t"')
    for r in uni:
        out.append(f'"s_mov_b32 {r}, %[u_{r}]\\n\\t"')
    out.append(f'"s_mov_b32 {save}, exec_lo\\n\\t"')
    out.append('"s_and_b32 exec_lo, exec_lo, %[mask]\\n\\t"')
    for _pc, wtext, text in words_lines:
        ws = ", ".join(f"0x{w}" for w in wtext.split())
        out.append(f'".long {ws}\\n\\t"  // {text}')
    out.append(f'"s_mov_b32 exec_lo, {save}\\n\\t"')
    if souts:
        out.append('"s_wait_alu 0\\n\\t"')
    for r in souts:
        out.append(f'"s_cselect_b32 %[q_{r}], 1, 0\\n\\t"' if r == "scc" else
                   f'"s_mov_b32 %[q_{r}], {r}\\n\\t"')
    out += [f'"v_mov_b32 %[o{r}], v{r}\\n\\t"' for r in outs]
    out[-1] = out[-1][:-len('\\n\\t"')] + '"'
    o = ", ".join([f'[o{r}] "=&v"({side}{r})' for r in outs]
                  + [f'[q_{r}] "=&s"({side}_{r})' for r in souts])
    i = ", ".join([f'[i{r}] "v"(i{r})' for r in vg] + [f'[u_{r}] "s"(u_{r})' for r in uni]
                  + ['[mask] "s"(mask)'])
    cl = ", ".join(f'"{x}"' for x in clobbers)
    body = "\n".join(f"      {x}" for x in out)
    decl = [f"{side}{r}" for r in outs] + [f"{side}_{r}" for r in souts]
    return (f"  uint32_t {', '.join(decl)};\n"
            f"  asm volatile(\n{body}\n      : {o}\n      : {i}\n      : {cl});\n")


def kernel(e, g, contract):
    mod = e["module"]
    vg, outs, uni, writes, souts = regs(contract)
    used = {f"v{r}" for r in vg} | set(uni) | writes
    save = save_reg(used)
    order = lambda r: (r[0], int(r[1:]) if r[1:].isdigit() else -1, r)  # noqa: E731
    clob = []
    for x in [f"v{r}" for r in vg] + sorted(set(uni) | writes, key=order) + [save, "vcc", "scc",
                                                                             "memory"]:
        x = clobber_name(x)
        if x not in clob:
            clob.append(x)
    kv, ko, ku = len(vg), len(outs) + len(souts), len(uni)
    loads = "".join(f"  uint32_t i{r} = in[l + {j}u * kLanes];\n" for j, r in enumerate(vg))
    uloads = "".join(f"  uint32_t u_{r} = u[{j}];\n" for j, r in enumerate(uni))
    res = [(f"old{r}", f"new{r}") for r in outs] + [(f"old_{r}", f"new_{r}") for r in souts]
    stores = "".join(f"  out[l + {k}u * kLanes] = {a};\n  out[l + {ko + k}u * kLanes] = "
                     f"{b};\n" for k, (a, b) in enumerate(res))
    half = len(MASKS) // 2
    masks = (", ".join(f"0x{m:08x}u" for m in MASKS[:half]) + ",\n" + " " * 31
             + ", ".join(f"0x{m:08x}u" for m in MASKS[half:]))
    old_asm = asm_block("old", g["old"][2], vg, outs, uni, save, clob, souts)
    new_asm = asm_block("new", g["new"][2], vg, outs, uni, save, clob, souts)
    old_txt = "; ".join(t for _, _, t in g["old"][2])
    new_txt = "; ".join(t for _, _, t in g["new"][2])
    regs_txt = ", ".join([f"v{r}" for r in vg] + uni)
    agree = f"every lane of {', '.join(f'v{r}' for r in outs)}" if outs else ""
    if souts:
        sc = ", ".join(r.upper() if r in ("vcc_lo", "vcc_hi", "scc") else r for r in souts)
        agree += (" and on " if agree else "") + f"the written live-out scalars {sc}"
    about = (f"Generated by tools/isadiff/auto5_v6.py from {e['case']} (region "
             f"{e.get('region', 'r0')}); do not edit. gfx1250 V6 kernel of "
             f"RjIsa.Logic.Export.Cdna5.Auto.{mod} (docs/auto.md): loads {regs_txt} per input "
             "round, ANDs EXEC_LO with a partial mask, runs each side's words and checks that the "
             f"two sides agree on {agree}.")
    head = [f"// {x}" for x in textwrap.wrap(about, 97, break_long_words=False)]
    for tag, txt in (("old", old_txt), ("new", new_txt)):
        head += [("//   " if j == 0 else "//        ") + x for j, x in enumerate(
            textwrap.wrap(f"{tag}: {txt}", 88, break_long_words=False))]
    head = "\n".join(head)
    return f"""// SPDX-License-Identifier: MIT
{head}
#include <hip/hip_runtime.h>

#include <cstdint>
#include <cstdio>

constexpr uint32_t kLanes = {LANES};
constexpr uint32_t kV = {kv};
constexpr uint32_t kU = {ku};
constexpr uint32_t kO = {ko};
constexpr uint32_t kRounds = 24;
constexpr uint32_t kMasks[] = {{{masks}}};

__global__ void region(const uint32_t* in, const uint32_t* u, uint32_t* out) {{
  uint32_t l = threadIdx.x;
{loads}{uloads}  uint32_t mask = u[kU];
{old_asm}{new_asm}{stores}}}

int main() {{
  uint32_t host_in[kV * kLanes + 1], host_u[kU + 1], host_out[2 * kO * kLanes];
  uint32_t x = 0x9e3779b9u;
  auto next = [&x] {{
    x ^= x << 13;
    x ^= x >> 17;
    x ^= x << 5;
    return x;
  }};
  uint32_t *in = nullptr, *u = nullptr, *out = nullptr;
  if (hipMalloc(&in, sizeof host_in) != hipSuccess || hipMalloc(&u, sizeof host_u) != hipSuccess ||
      hipMalloc(&out, sizeof host_out) != hipSuccess)
    return 2;
  int bad = 0, checked = 0;
  for (uint32_t r = 0; r < kRounds; ++r) {{
    for (uint32_t& w : host_in)
      w = next();
    for (uint32_t j = 0; j < kU; ++j)
      host_u[j] = r == 0 ? 0u : r == 1 ? 0xffffffffu : next();
    host_u[kU] = kMasks[r % (sizeof kMasks / sizeof kMasks[0])];
    if (hipMemcpy(in, host_in, sizeof host_in, hipMemcpyHostToDevice) != hipSuccess ||
        hipMemcpy(u, host_u, sizeof host_u, hipMemcpyHostToDevice) != hipSuccess)
      return 2;
    hipLaunchKernelGGL(region, dim3(1), dim3(kLanes), 0, 0, in, u, out);
    if (hipDeviceSynchronize() != hipSuccess ||
        hipMemcpy(host_out, out, sizeof host_out, hipMemcpyDeviceToHost) != hipSuccess)
      return 2;
    for (uint32_t k = 0; k < kO; ++k)
      for (uint32_t l = 0; l < kLanes; ++l) {{
        ++checked;
        uint32_t a = host_out[l + k * kLanes], b = host_out[l + (kO + k) * kLanes];
        if (a != b) {{
          if (bad < 8)
            std::printf("mismatch: round %u live-out %u lane %u: old 0x%08x new 0x%08x\\n", r, k, l,
                        a, b);
          ++bad;
        }}
      }}
  }}
  std::printf("{mod}: %d of %d lane results differ between the sides\\n",
              bad, checked);
  (void)hipFree(in);
  (void)hipFree(u);
  (void)hipFree(out);
  return bad ? 1 : 0;
}}
"""


def proved(root=ROOT):
    """The manifest entries the status file lists as PROVED, but the memory goals (kind
    "mem": their theorem is `goal_holds` on the wave machine with memory, no `equiv`/`machine`
    theorem to replay) and the refinements over undefined inactive lanes (kind "undef": their
    theorem is `goal_holds` of `goalU`, and the two sides' native results differ on lanes that
    read undefined inputs)."""
    entries = json.loads((root / "oracle/isadiff/cdna5/auto/manifest.json").read_text())["entries"]
    sp = root / "oracle/isadiff/cdna5/auto/status.json"
    status = json.loads(sp.read_text()) if sp.exists() else {}
    return [e for e in entries if status.get(e["module"], {}).get("status") == "PROVED"
            and status[e["module"]].get("kind") not in ("mem", "undef")]


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args(argv)
    want = {}
    for e in proved():
        case, results = export_lean.load(ROOT / e["case"])
        rid = export_lean.entry_region(e, case, results)
        g = export_lean.plan(case, results, rid, "cdna5")
        reg = next(r for r in export_lean.all_regions(case) if r.get("id") == rid)
        try:
            want[OUT / f"{e['module']}.hip"] = kernel(e, g, reg.get("contract") or {})
        except Refused as ex:
            print(f"auto5_v6: {e['module']}: no kernel: {ex}")
    have = set(OUT.glob("*.hip")) if OUT.exists() else set()
    bad = sorted(str(p.relative_to(ROOT)) for p in have - set(want))
    for p, text in want.items():
        if a.check:
            if not p.exists() or p.read_text() != text:
                bad.append(str(p.relative_to(ROOT)))
        else:
            OUT.mkdir(parents=True, exist_ok=True)
            p.write_text(text)
    if not a.check:
        for p in have - set(want):
            p.unlink()
        bad = []
    if bad:
        print("auto5_v6 --check: differs from a regeneration:\n  " + "\n  ".join(bad))
        return 1
    print(f"auto5_v6{' --check' if a.check else ''}: {len(want)} kernel(s) ok")
    return 0


if __name__ == "__main__":
    sys.exit(main())
