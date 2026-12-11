#!/usr/bin/env python3
"""Re-cut the PR #251310 kernel cases from their listings, prefetch kept, and list them in the
auto5 manifest.

Usage (repository root):
  inflight.py run TOOL LLVM_BIN OUT   rj_isa_diff analyze and test of each kernel case, into
                                      OUT/<case>/{before.s,after.s,analyze.log,test.log,case/}
  inflight.py apply OUT               copy OUT/<case>/case/{case,results}.json beside the
                                      listings, rewrite the cases' manifest entries, and remove
                                      the `_noprefetch` copies (entries, cases, generated files)
                                      and the `ctx1/` runs

The kernel cases are the `kernel` rows of regions.json (regions.py) other than the `_noprefetch`
copies. Their listings are the ones in the tree (oracle/isadiff/cdna5/pr251310/<case>/
{before,after}.s), with the prologue's `global_prefetch_b8` kept. TOOL is an rj_isa_diff that
reports the MODE at the region entry, the structured pending state and widened regions (rocjitsu
1e8824e185a6, rocm-systems fork branch users/lialan/rj/isa-diff-prove). LLVM_BIN is the one
regions.py uses. Every case runs with the same flags, regions.py's for a kernel except the MODE:
  rj_isa_diff analyze --old before.s --new after.s --kernel F --out case --llvm-bin LLVM_BIN
    --target gfx1250 --wave-size 32 --calling-convention c --return-vgprs 0 --entry-vgprs 1
    --entry-sgprs 24 --function-mode 0xf0 --context 0
  rj_isa_diff test --case case --seed 1
* MODE: --function-mode is the MODE at dispatch, as for the functions. The tool derives the MODE
  at the region entry (contract mode_old/mode_new) from the prologue's s_setreg_imm32_b32.
* Region: no --manual-region. In the GlobalISel `s_or_b32` cases the tool's r0 is LOCAL_MISMATCH
  and `test` adds its widened region. The entries name no region, so export_lean.py proves the
  one its rule picks (region_to_prove).
* Prefetch: the regions are entered with it in flight (pending_effects DISJOINT), which
  export_lean.py accepts (docs/auto.md, "Memory in flight at the entry").
`apply` checks each of these facts before it writes the provenance that states it.
"""

import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path.cwd()
sys.path.insert(0, str(ROOT / "tools/isadiff"))
import export_lean  # noqa: E402

MANIFEST = ROOT / "oracle/isadiff/cdna5/auto/manifest.json"
DEST = ROOT / "oracle/isadiff/cdna5/pr251310"
REV = "1e8824e185a6"
DISPATCH_MODE = "0xf0"
ENTRY_MODE = "0x020000f0"
SETREG = "s_setreg_imm32_b32 1601, 0x1"
PREFETCH = "global_prefetch_b8 v0, s[64:65] scope:SCOPE_SE"
FLAGS = ["--target", "gfx1250", "--wave-size", "32", "--calling-convention", "c",
         "--return-vgprs", "0", "--entry-vgprs", "1", "--entry-sgprs", "24",
         "--function-mode", DISPATCH_MODE, "--context", "0"]
# Files a manifest entry has beside its case (written by auto5.py and auto5_v6.py).
GENERATED = ["RjIsa/Logic/Export/Cdna5/Auto/{}.lean",
             "RjIsa/Logic/Export/Cdna5/Auto/Gen/{}.lean", "oracle/v6/cdna5/auto/{}.hip"]


def kernel_cases():
    rows = json.loads((DEST / "regions.json").read_text())
    return {c: r for c, r in rows.items() if r["kernel"] and not r.get("noprefetch")}


def cmd_run(tool, llvm_bin, out):
    rc = 0
    for case, r in kernel_cases().items():
        d = Path(out) / case
        if d.exists():
            shutil.rmtree(d)
        d.mkdir(parents=True)
        for f in ("before.s", "after.s"):
            shutil.copy(DEST / case / f, d / f)
        argv = [tool, "analyze", "--old", "before.s", "--new", "after.s", "--kernel",
                r["function"], "--out", "case", "--llvm-bin", llvm_bin, *FLAGS]
        with open(d / "analyze.log", "w") as log:
            a = subprocess.run(argv, cwd=d, stdout=log, stderr=subprocess.STDOUT).returncode
        t = None
        if a == 0:
            with open(d / "test.log", "w") as log:
                t = subprocess.run([tool, "test", "--case", "case", "--seed", "1"], cwd=d,
                                   stdout=log, stderr=subprocess.STDOUT).returncode
        print(f"{case}: analyze rc {a}, test rc {t}")
        rc |= a != 0 or t != 0
    return int(rc)


def sha256(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def code(region, side):
    return "; ".join(i["asm"] for i in region[side]["insts"])


def change(region):
    old, new = code(region, "old"), code(region, "new")
    return f"`{old}` → `{new}`" if old != new else f"`{old}`"


def provenance(case, cj, res, rid, old):
    regs = {r["id"]: r for r in cj["regions"]}
    reg = regs[rid]
    c = reg["contract"]
    inputs = old["provenance"][0].split(" Inputs: ", 1)[1]
    prov = [f"rj_isa_diff (rocjitsu {REV}, rocm-systems fork branch "
            f"users/lialan/rj/isa-diff-prove): analyze {' '.join(FLAGS)}, then test --seed 1. "
            f"Inputs: {inputs}"]
    w = reg.get("widening")
    if w is None:
        assert rid == "r0" and len(reg["old"]["insts"]) == 1
        prov.append(f"--context 0: the tool's region {rid} is the changed instruction "
                    f"({change(reg)}), NO_MISMATCH_FOUND.")
    else:
        n = regs[reg["widens"]]
        assert w["test_status"] == "NO_MISMATCH_FOUND" and w["contract_status"] == "ESTABLISHED"
        cons = "; ".join(f"{k['loc']} " + ", ".join(f"{f} {k[f]}" for f in k
                                                    if f not in ("loc", "source"))
                         + f" ({k['source']})" for k in c["constraints"])
        prov.append(
            f"--context 0: the tool's {n['id']} ({change(n)}) is {w['region_test_status']} "
            f"({w['region_first_mismatch']}); `test` widens it to {rid} ({change(reg)}): "
            f"{w['test_status']} with {w['valid_pairs']} valid pairs (seed {w['seed']}, "
            f"{w['cases']} cases), contract {w['contract_status']}, coverage "
            f"{w['coverage_scope']}" + (f", entry constraint {cons}" if cons else "") + ". "
            "The entry names no region: export_lean.py proves the widened region "
            "(region_to_prove).")
    prov.append(
        f"MODE {ENTRY_MODE} at the region entry is the tool's (contract mode_old and mode_new): "
        f"the dispatch MODE {DISPATCH_MODE} and the prologue's s_setreg_imm32_b32 "
        "hwreg(HW_REG_WAVE_MODE, 25, 1), 1, which sets MODE bit 25 (REPLAY_MODE). Its VGPR-MSB "
        "field MODE[19:12] is 0 (msb_of_mode).")
    counters = sorted({p["counter"] for s in ("pending_old", "pending_new") for p in c[s]})
    prov.append(
        f"In flight at the region entry, on both sides: the gfx1250 entry prologue's "
        f"'{PREFETCH}' (no destination), on {len(counters)} counters ({', '.join(counters)}; "
        "contract pending_effects DISJOINT, pending_old and pending_new). The goal's "
        "precondition is PreInflight and the module proves machineRel (docs/auto.md, \"Memory "
        "in flight at the entry\").")
    prov += [p for p in old["provenance"] if p.startswith("The same function of ")]
    return prov


def check(case, cj, res):
    """The facts the provenance states, or AssertionError. Returns the region to prove."""
    for side, f in (("old", "before.s"), ("new", "after.s")):
        pv = cj["provenance"][side]
        assert pv["input"] == f and pv["input_sha256"] == sha256(DEST / case / f), (case, f)
        assert pv["commands"][0]["argv"][0].endswith("/p9-pr251310-llc/bin/llvm-mc")
    assert cj["identity"]["rocjitsu_revision"].startswith(REV)
    assert res["identity"]["rocjitsu_revision"].startswith(REV)
    assert cj["command"]["argv"].endswith(" " + " ".join(FLAGS)), cj["command"]["argv"]
    assert res["overall"]["test_status"] == "NO_MISMATCH_FOUND"
    rid = export_lean.region_to_prove(cj, res)
    c = {r["id"]: r for r in cj["regions"]}[rid]["contract"]
    assert c["mode_old"] == c["mode_new"] == ENTRY_MODE
    mode_src = [s["what"] for s in c["sources"] if s["what"].startswith("mode_old/mode_new")]
    assert len(mode_src) == 1 and mode_src[0].count(SETREG) == 2, mode_src
    assert c["pending_effects"] == "DISJOINT"
    for s in ("pending_old", "pending_new"):
        assert c[s] and all(o["asm"] == PREFETCH for p in c[s] for o in p["ops"]), (case, s)
    return rid


def cmd_apply(out):
    m = json.loads(MANIFEST.read_text())
    entries = {e["module"]: e for e in m["entries"]}
    drop = set()
    for case in kernel_cases():
        src = Path(out) / case / "case"
        cj = json.loads((src / "case.json").read_text())
        res = json.loads((src / "results.json").read_text())
        rid = check(case, cj, res)
        mod = f"Pr251310_{case}"
        old = entries[mod]
        e = {k: v for k, v in old.items() if k != "region"}
        e["provenance"] = provenance(case, cj, res, rid, old)
        e["expect"] = "PROVED"
        entries[mod] = e
        for f in ("case.json", "results.json"):
            shutil.copy(src / f, DEST / case / f)
        if (DEST / case / "ctx1").exists():
            shutil.rmtree(DEST / case / "ctx1")
        drop.add(f"{mod}_noprefetch")
        nd = DEST / f"{case}_noprefetch"
        if nd.exists():
            shutil.rmtree(nd)
        print(f"{mod}: region {rid}")
    m["entries"] = [entries[e["module"]] for e in m["entries"] if e["module"] not in drop]
    MANIFEST.write_text(json.dumps(m, indent=1) + "\n")
    for mod in sorted(drop):
        for g in GENERATED:
            p = ROOT / g.format(mod)
            if p.exists():
                p.unlink()
                print(f"removed {p.relative_to(ROOT)}")


def main():
    if sys.argv[1:2] == ["run"] and len(sys.argv) == 5:
        return cmd_run(*sys.argv[2:])
    if sys.argv[1:2] == ["apply"] and len(sys.argv) == 3:
        return cmd_apply(sys.argv[2])
    sys.exit(__doc__)


sys.exit(main())
