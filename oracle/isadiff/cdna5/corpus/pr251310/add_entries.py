#!/usr/bin/env python3
"""Copy the PR #251310 rj_isa_diff cases into the tree and list them in the auto5 manifest.

Usage (repository root): add_entries.py ISADIFF_DIR

The kernel rows are skipped: inflight.py re-cuts the kernel cases from the listings this script
copied (the prologue's prefetch kept) and writes their entries; the `_noprefetch` copies are
gone.
"""
import json
import shutil
import sys
from pathlib import Path

ROOT = Path.cwd()
MANIFEST = ROOT / "oracle/isadiff/cdna5/auto/manifest.json"
DEST = "oracle/isadiff/cdna5/pr251310"
IR = {
    "sbfe.ll": "oracle/isadiff/cdna5/corpus/pr251310/llvm.amdgcn.sbfe.ll",
    "ubfe.ll": "oracle/isadiff/cdna5/corpus/pr251310/llvm.amdgcn.ubfe.ll",
    "gisel_sbfe.ll": "oracle/isadiff/cdna5/corpus/pr251310/GlobalISel/llvm.amdgcn.sbfe.ll",
    "gisel_ubfe.ll": "oracle/isadiff/cdna5/corpus/pr251310/GlobalISel/llvm.amdgcn.ubfe.ll",
}
SEL = {"sdag": "SelectionDAG", "gisel": "GlobalISel (-global-isel)"}


def main():
    src = Path(sys.argv[1])
    rows = json.load(open(src / "regions.json"))
    m = json.loads(MANIFEST.read_text())
    have = {e["module"] for e in m["entries"]}
    for case, r in rows.items():
        if r["kernel"]:
            continue
        d = ROOT / DEST / case
        d.mkdir(parents=True, exist_ok=True)
        for f in ("case/case.json", "case/results.json", "before.s", "after.s"):
            shutil.copy(src / case / f, d / Path(f).name)
        argv = r["argv"]
        # The assembler the tool ran is the PR base's llvm-mc, not a fallback toolchain.
        pv = json.load(open(src / case / "case/case.json"))["provenance"]
        for s in ("old", "new"):
            assert pv[s]["commands"][0]["argv"][0].endswith("/p9-pr251310-llc/bin/llvm-mc")
        opts = " ".join(argv[argv.index("--target"):])
        manual = "--manual-region" in argv
        region = "m0" if manual else "r0"
        kind = (f"kernel {r['function']} (tested as its body, as rj_isa_diff_pr does)"
                if r["kernel"] else f"function {r['function']}")
        filtered = (" (the SelectionDAG input drops the functions llc rejects at base and head:"
                    " i64 amdgcn.[su]bfe, amdgpu_ps on HSA; functions.txt)"
                    if r["selector"] == "sdag" and r["file"].startswith("gisel_") else "")
        prov = [
            f"rj_isa_diff (rocjitsu 7ceeff9ddc86, isadiff-bot tool build d5fbd6abb014): analyze "
            f"{opts}, then test --seed 1. Inputs: the {kind} of {IR[r['file']]}"
            f"{filtered}, compiled by llc -mtriple=amdgcn-amd-amdhsa -mcpu=gfx1250"
            f"{' -global-isel' if r['selector'] == 'gisel' else ''} at llvm/llvm-project "
            f"46df0d77dc50 (old) and eaacf8826750 (new, head of PR #251310), "
            f"{SEL[r['selector']]}, as a standalone listing (before.s/after.s beside the case; "
            f"assembled by llvm-mc of 46df0d77dc50, linked by ROCm 7.2.3's ld.lld).",
        ]
        if manual:
            # The lines after the s_bfe, to s_endpgm, in both listings (the same line numbers).
            after_bfe = []
            for side in ("before.s", "after.s"):
                ls = (src / case / side).read_text().splitlines()
                k = next(i for i, l in enumerate(ls) if l.strip().startswith("s_bfe_"))
                e = next(i for i, l in enumerate(ls) if l.strip().startswith("s_endpgm"))
                after_bfe.append([(i + 1, ls[i].split(";", 1)[0].strip())
                                  for i in range(k + 1, e + 1)])
            assert after_bfe[0] == after_bfe[1]
            assert not any("s3" in t or "scc" in t for _, t in after_bfe[0])
            lines = f"lines {after_bfe[0][0][0]}-{after_bfe[0][-1][0]}"
            texts = ", ".join(t for _, t in after_bfe[0])
            x = r["ctx1"]
            assert x["variant_words_equal_m0"] and x["r0_test"] == "LOCAL_MISMATCH"
            assert set(x["contract_diff_vs_m0"]) == {"composition", "constraints", "status"}
            prov.append(
                f"Region m0 is the manual region {argv[argv.index('--manual-region') + 1]} "
                "(s_delay_alu; s_or_b32; s_bfe_*); its contract is the tool's (build_region, as "
                "for every region), status ASSUMED because the boundaries are chosen by hand and "
                "the entry relation is not checked by composition (region_planner.cpp "
                "plan_manual_region). With --context 1 the tool's r0 (s_delay_alu; s_or_b32) is "
                "LOCAL_MISMATCH on s3, which the s_bfe reads; the tool resolves it with its "
                "expansion variant r0.ctx-b0f1, whose words are m0's and whose contract equals "
                "m0's except status ESTABLISHED, composition HOLDS and the entry constraint s3 "
                "known_zero 0x0000ffff (common_prefix_analysis); export_lean.py reads case "
                "regions only. s3 is not live after the s_bfe: the instructions after it "
                f"(before.s/after.s {lines}: {texts}) do not read s3 or SCC; the "
                "observable set is s0,s1,s2,exec_lo.")
        else:
            prov.append("--context 0: the region is the changed instruction (--context 1 adds "
                        "the prologue's s_wait_kmcnt, which is not a plain ALU issue).")
        if r["kernel"]:
            assert r["mode"] == "0x020000f0"
            prov.append(
                "MODE 0x020000f0: the prologue's s_setreg_imm32_b32 hwreg(HW_REG_WAVE_MODE, 25, "
                "1), 1 sets MODE bit 25 (REPLAY_MODE) before the region, and the isolated run "
                "starts from --function-mode (mode_old), so the MODE at the region entry is "
                "given there. Its VGPR-MSB field MODE[19:12] is 0 (msb_of_mode).")
        if r.get("noprefetch"):
            assert r["words_identical"]
            assert set(r["contract_diff"]) == {"pending_effects", "sources"}
            prov.append(
                "The listings are the kernel's with the one line 'global_prefetch_b8 v0, "
                "s[64:65] scope:SCOPE_SE' (the gfx1250 entry prologue, no destination) deleted "
                "on both sides. In the full listing that prefetch is in flight at the region "
                "entry, so the contract has pending_effects DISJOINT and export_lean.py refuses "
                f"it (Pr251310_{r['base']}). Here the region words are byte-identical to that "
                "case's and the contract differs only in pending_effects (NONE) and its sources "
                "text (checked). The theorem assumes nothing is in flight at the region entry, "
                "as the tester's isolated run does.")
        elif r["kernel"]:
            prov.append(
                "Expected FAILED: the gfx1250 entry prologue's 'global_prefetch_b8 v0, s[64:65] "
                "scope:SCOPE_SE' is in flight at the region entry (pending_effects DISJOINT, no "
                "destination), and export_lean.py refuses pending effects. The same window is "
                f"proved as Pr251310_{case}_noprefetch.")
        for a in r["aliases"]:
            prov.append(f"The same function of {IR[a['file']]} has the same before/after "
                        f"listing ({'checked identical' if a['identical'] else 'DIFFERENT'}).")
        mod = f"Pr251310_{case}"
        sel = "SelectionDAG" if r["selector"] == "sdag" else "GlobalISel"
        note = (", kernel without its prologue prefetch" if r.get("noprefetch")
                else ", kernel" if r["kernel"] else "")
        entry = {
            "case": f"{DEST}/{case}",
            "region": region,
            "module": mod,
            "title": f"PR #251310 {r['function']} (gfx1250, {sel}{note})",
            "provenance": prov,
            "expect": "FAILED" if r["kernel"] and not r.get("noprefetch") else "PROVED",
            "pr": 251310,
        }
        if mod in have:
            m["entries"] = [entry if e["module"] == mod else e for e in m["entries"]]
        else:
            m["entries"].append(entry)
    MANIFEST.write_text(json.dumps(m, indent=1) + "\n")


main()
