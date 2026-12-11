#!/usr/bin/env python3
"""rj_isa_diff analyze + test for every gfx1250 function of the sweep whose body differs.

Usage: regions.py SWEEP_DIR TOOL LLVM_BIN OUT_DIR [--context N] [--only NAME ...]
LLVM_BIN must hold llc, llvm-mc and ld.lld: without llc, rj_isa_diff silently uses
/opt/rocm/llvm/bin instead (llvm/llvm_frontend.cpp Toolchain::discover). Here it holds the PR
base's llc and llvm-mc and ROCm's ld.lld.
For each differing (selector, file, function) of SWEEP_DIR/diff.json (gfx1250), the case name is
the function, with `_gisel` for GlobalISel. A function of the same name and selector in a second
file must have the same before/after bodies; it is listed as an alias of the first.
Each case gets a standalone listing of the function (before.s, after.s; a kernel is tested as
its body, as rj_isa_diff_pr does), then
  rj_isa_diff analyze --target gfx1250 --wave-size 32 --calling-convention c
    --return-vgprs R --entry-vgprs 1 --entry-sgprs E --function-mode M --context N
  rj_isa_diff test --case case --seed 1
with R = 1, E = 0 for the i32 (i32) functions and R = 0, E = 24 for kernels (their user and
system SGPRs; v0 holds the packed workitem IDs), as rj_isa_diff_pr derives them.
Writes OUT/<case>/{before.s,after.s,analyze.log,test.log,case/} and OUT/regions.json.

Context: --context 0 (default) keeps the region to the changed instruction. With --context 1 the
tool adds the instruction before it, which is the `s_wait_kmcnt` of the prologue in every case
here (a wait is not a plain ALU issue). The GlobalISel `s_or_b32 s3, 59 | 27, s3` window writes
different `s3` values, which the next instruction `s_bfe_* s2, s2, s3` reads: a region that ends
at the `s_or_b32` has `s3` live-out and mismatches. The tool resolves it with its expansion
variant `r0.ctx-b0f1` (`s_delay_alu; s_or_b32; s_bfe_*`, NO_MISMATCH_FOUND), but variants are
not case regions, so that window is cut as the manual region `m0` (MANUAL below: instruction
indices 8-11 of both sides; its contract is ASSUMED and has no entry constraint on `s3`).

Kernels: the gfx1250 kernel prologue issues `global_prefetch_b8 v0, s[64:65]` (no destination),
which is still in flight at the region entry, so the contract has pending_effects DISJOINT and
tools/isadiff/export_lean.py refuses the region. Each kernel case therefore also gets a
`<case>_noprefetch` variant: the same listings with that one line deleted on both sides. Its
region has the same words and the same contract except pending_effects NONE.

MODE: M = 0xf0 for the functions (the caller's MODE, as in docs/v5.md). The kernels' prologue
runs `s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, 1), 1` (REPLAY_MODE, LLVM
SIInsertWaitcnts.cpp) before every region, and rj_isa_diff starts the isolated region run from
the entry MODE (`mode_old`, region_planner.cpp `initial_mode`), not from the MODE the common
prefix leaves. So the kernels are analyzed with M = 0x020000f0, the MODE at their region entry
(tools/isadiff/auto5.py takes any MODE whose VGPR-MSB field MODE[19:12] is 0).

The kernel cases in the tree are no longer these: inflight.py re-cuts them from the same
listings, prefetch kept, with an rj_isa_diff that gives the MODE at the region entry and the
widened region itself, and export_lean.py takes the prefetch in flight. add_entries.py skips the
kernel rows, so the `_noprefetch` variants and MANUAL regions here are unused.
"""

KERNEL_MODE = "0x020000f0"

import argparse
import json
import re
import subprocess
from pathlib import Path

NOPREFETCH = "global_prefetch_b8"

MANUAL = {
    "bfe_i32_arg_imm_arg_gisel": "old:8-11,new:8-11",
    "bfe_u32_arg_imm_arg_gisel": "old:8-11,new:8-11",
    "bfe_i32_arg_imm_arg_gisel_noprefetch": "old:7-10,new:7-10",
    "bfe_u32_arg_imm_arg_gisel_noprefetch": "old:7-10,new:7-10",
}


def function_text(s_text, name):
    """The lines of function `name` in an llc listing, from its label to .Lfunc_end."""
    out, on = [], False
    for line in s_text.splitlines():
        if not on:
            if line.startswith(f"{name}:"):
                on = True
            continue
        if re.match(r"^\.Lfunc_end\d+:", line):
            break
        out.append(line)
    return out


def standalone(name, body):
    lines = ["\t.text", f"\t.globl\t{name}", "\t.p2align\t8", f"\t.type\t{name},@function",
             f"{name}:"]
    lines += body
    lines += [".Lrj_func_end:", f"\t.size\t{name}, .Lrj_func_end-{name}"]
    return "\n".join(lines) + "\n"


def code(body):
    return [l.split(";", 1)[0].strip() for l in body if l.split(";", 1)[0].strip()]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("sweep")
    ap.add_argument("tool")
    ap.add_argument("llvm_bin")
    ap.add_argument("out")
    ap.add_argument("--context", default="0")
    ap.add_argument("--only", nargs="*")
    a = ap.parse_args()
    sweep, out = Path(a.sweep), Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    diff = json.load(open(sweep / "diff.json"))
    cases = {}
    for sel in ("sdag", "gisel"):
        for fname, v in diff[f"gfx1250/{sel}"].items():
            stem = fname[:-3]
            ir = (sweep / "ir" / fname).read_text()
            for fn in v["differ"]:
                case = fn + ("_gisel" if sel == "gisel" else "")
                sides = {}
                for side in ("before", "after"):
                    s = (sweep / "asm" / "gfx1250" / sel / side / f"{stem}.s").read_text()
                    sides[side] = function_text(s, fn)
                kernel = re.search(rf"^define\s+amdgpu_kernel\b[^@]*@{re.escape(fn)}\(", ir,
                                   re.M) is not None
                src = {"selector": sel, "file": fname, "function": fn}
                if case in cases:
                    c = cases[case]
                    same = all(code(c["sides"][x]) == code(sides[x]) for x in sides)
                    c["aliases"].append({**src, "identical": same})
                    continue
                cases[case] = {**src, "kernel": kernel, "sides": sides, "aliases": []}
                if kernel:
                    # The same listing without the prologue's prefetch (see NOPREFETCH).
                    cases[case + "_noprefetch"] = {
                        **src, "kernel": kernel, "aliases": [], "noprefetch": True,
                        "base": case,
                        "sides": {x: [l for l in sides[x] if NOPREFETCH not in l]
                                  for x in sides}}
    for case, c in cases.items():
        if c.get("noprefetch"):
            c["aliases"] = cases[c["base"]]["aliases"]
    rows = {}
    for case, c in cases.items():
        if a.only and case not in a.only:
            continue
        d = out / case
        d.mkdir(parents=True, exist_ok=True)
        for side in ("before", "after"):
            (d / f"{side}.s").write_text(standalone(c["function"], c["sides"][side]))
        rv, es, mode = (("0", "24", KERNEL_MODE) if c["kernel"] else ("1", "0", "0xf0"))
        argv = [a.tool, "analyze", "--old", "before.s", "--new", "after.s", "--kernel",
                c["function"], "--out", "case", "--llvm-bin", a.llvm_bin, "--target", "gfx1250",
                "--wave-size", "32", "--calling-convention", "c", "--return-vgprs", rv,
                "--entry-vgprs", "1", "--entry-sgprs", es, "--function-mode", mode]
        argv += (["--manual-region", MANUAL[case]] if case in MANUAL
                 else ["--context", a.context])
        subprocess.run(["rm", "-rf", str(d / "case")])
        p = subprocess.run(argv, cwd=d, capture_output=True, text=True)
        (d / "analyze.log").write_text(" ".join(argv[1:]) + "\n" + p.stdout + p.stderr)
        rc_t, t_out = None, ""
        if (d / "case" / "case.json").exists():
            q = subprocess.run([a.tool, "test", "--case", "case", "--seed", "1"], cwd=d,
                               capture_output=True, text=True)
            rc_t, t_out = q.returncode, q.stdout + q.stderr
            (d / "test.log").write_text(t_out)
        rows[case] = {k: c[k] for k in ("selector", "file", "function", "kernel", "aliases")}
        rows[case]["noprefetch"] = bool(c.get("noprefetch"))
        rows[case]["base"] = c.get("base", case)
        rows[case]["mode"] = mode
        if case in MANUAL:
            # The tool's own window: --context 1, whose r0 mismatches and whose expansion
            # variant r0.ctx-b0f1 is m0's window; m0's contract against the variant's.
            e = d / "ctx1"
            e.mkdir(exist_ok=True)
            for side in ("before", "after"):
                (e / f"{side}.s").write_text((d / f"{side}.s").read_text())
            subprocess.run(["rm", "-rf", str(e / "case")])
            argv1 = argv[:argv.index("--manual-region")] + ["--context", "1"]
            p1 = subprocess.run(argv1, cwd=e, capture_output=True, text=True)
            (e / "analyze.log").write_text(" ".join(argv1[1:]) + "\n" + p1.stdout + p1.stderr)
            q1 = subprocess.run([a.tool, "test", "--case", "case", "--seed", "1"], cwd=e,
                                capture_output=True, text=True)
            (e / "test.log").write_text(q1.stdout + q1.stderr)
            v = json.load(open(e / "case" / "case.json"))
            res = json.load(open(e / "case" / "results.json"))
            var = next(x for x in v["expansion_variants"] if x["id"] == "r0.ctx-b0f1")
            m0 = json.load(open(d / "case" / "case.json"))["regions"][0]
            words = lambda r, x: [i["words"] for i in r[x]["insts"]]
            vk, mk = var["contract"], m0["contract"]
            rows[case]["ctx1"] = {
                "r0": [i["asm"] for i in v["regions"][0]["old"]["insts"]],
                "r0_test": res["regions"][0]["test_status"],
                "expansion": res["regions"][0].get("expansion"),
                "variant_words_equal_m0": all(words(var, x) == words(m0, x)
                                              for x in ("old", "new")),
                "variant_status": vk.get("status"),
                "contract_diff_vs_m0": {k: [vk.get(k), mk.get(k)] for k in sorted(set(vk) | set(mk))
                                        if vk.get(k) != mk.get(k) and k != "sources"},
            }
        if c.get("noprefetch") and (d / "case" / "case.json").exists():
            # Against the faithful case: the region words, and the contract fields that differ.
            f = json.load(open(out / c["base"] / "case" / "case.json"))
            n = json.load(open(d / "case" / "case.json"))
            fr, nr = f["regions"][0], n["regions"][0]
            words = lambda r, x: [i["words"] for i in r[x]["insts"]]
            rows[case]["words_identical"] = all(words(fr, x) == words(nr, x)
                                                for x in ("old", "new"))
            fk, nk = fr["contract"], nr["contract"]
            rows[case]["contract_diff"] = sorted(k for k in set(fk) | set(nk)
                                                 if fk.get(k) != nk.get(k))
        rows[case].update({"analyze_rc": p.returncode, "test_rc": rc_t,
                           "argv": argv[1:],
                           "regions": re.findall(r"^\s+([rm]\d+ .*)$", p.stdout, re.M),
                           "overall": re.findall(r"^([rm]\d+: .*|overall: .*)$", t_out, re.M)})
        print(case, rows[case]["analyze_rc"], rows[case]["test_rc"], rows[case]["regions"],
              rows[case]["overall"], flush=True)
    prev = {}
    if (out / "regions.json").exists():
        prev = json.load(open(out / "regions.json"))
    prev.update(rows)
    (out / "regions.json").write_text(json.dumps(prev, indent=1) + "\n")


main()
