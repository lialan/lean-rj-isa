#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""V6 status of the V5 case studies (docs/v5.md): does each equivalence apply to rocjitsu?

  v6_report.py [--root DIR] [--ffi-root DIR] [--out FILE] [--check]

For every V5 theorem (`THEOREMS`) the report lists the instruction forms its two regions use
(class id and execution path) with

* the O1 status of the form: the rows of `inventory/isa/cdna4/evidence/*.jsonl` for the class and
  path (passing when there are rows and every row passes), or the verdict of
  `inventory/isa/cdna4/o1_mem_verdicts.json` for a memory class;
* its shadow comparisons: the per-class `shadow_compared` / `shadow_mismatched` counters of the
  production shadow reports (`PRODUCTION`, the runs of `scripts/run_ffi_rocjitsu.sh` on the
  production library, including the events and DPP/SDWA kernels of tools/ffi/ffi_kernels.py)
  under `FFI_ROOT/ffi-runs*/runs/`. The counters are per class (report schema v4): a DPP path
  counts the class's `served_dpp` calls (served calls with a DPP word, each compared in shadow
  mode), `execute_impl` the compared calls without a DPP or SDWA word; mismatches are the
  class's (not attributable to a path).

A theorem applies to rocjitsu when every form it uses is O1-passing and shadow-compared with
zero mismatches; otherwise it is Lean-only and the report names the missing pieces.

Writes `reports/v6.md` (or --out). --check recomputes the verdicts and fails (exit 1) when a
theorem's Lean file lacks the theorem or one of its class ids, a form has no O1 evidence, or the
committed report's verdicts differ from the recomputed ones. Counts may drift between FFI runs
without failing the check; verdicts may not.
"""

import argparse
import glob
import json
import os
import re
import sys

E = "execute_impl"
DPP = "modifier:dpp"

# (module file, theorem, PR, title, before forms, after forms); a form is (class id, path).
THEOREMS = [
    ("RjIsa/Logic/Examples/V5/Pr243196.lean", "RjIsa.Logic.Examples.V5.Pr243196.equiv",
     243196, "`or_sext_bool_uniform_cond`: `OR` of a sign-extended SGPR boolean to `SELECT`",
     [(60, E), (137, E), (570, E)], [(61, E), (138, E), (550, E)]),
    ("RjIsa/Logic/Examples/V5/Pr230701.lean", "RjIsa.Logic.Examples.V5.Pr230701.equiv",
     230701, "`and_anyext_bool_uniform_cond`: `AND` of an any-extended SGPR boolean to `SELECT`",
     [(60, E), (137, E), (566, E), (569, E)], [(60, E), (566, E), (138, E), (550, E)]),
    ("RjIsa/Logic/Examples/V5/Pr243098.lean", "RjIsa.Logic.Examples.V5.Pr243098.equiv126",
     243098, "`test_126`: `(a ^ b) | (a ^ c)` as one `V_BITOP3`",
     [(571, E), (570, E)], [(924, E)]),
    ("RjIsa/Logic/Examples/V5/Pr243098.lean", "RjIsa.Logic.Examples.V5.Pr243098.equiv12",
     243098, "`test_12`: `~a & b` as `V_BFI` instead of `V_BITOP3`",
     [(924, E)], [(864, E)]),
    ("RjIsa/Logic/Examples/V5/Pr241946.lean", "RjIsa.Logic.Examples.V5.Pr241946.equiv",
     241946, "`s_select_inc_icmp`: a conditional increment as `S_ADDC_U32`",
     [(129, E), (63, E), (137, E), (265, E)], [(63, E), (131, E), (265, E)]),
    ("RjIsa/Logic/Examples/V5/Pr248230.lean", "RjIsa.Logic.Examples.V5.Pr248230.equiv",
     248230, "`update_dpp_row_mask_zero`: `update.dpp` with a zero row mask is `old`",
     [(265, DPP)], []),
]

# The production shadow runs of scripts/run_ffi_rocjitsu.sh (production library, no
# RJISA_STUB_INJECT); the other shadow reports seed differences on the test library.
PRODUCTION = ["shadow-pilot", "config-shadow", "pilot-shadow", "loose-shadow", "mem_pair/shadow",
              "kernels/ffi_events-shadow", "kernels/ffi_modifiers-shadow"]


def load_forms(root):
    names = {}
    with open(os.path.join(root, "inventory/isa/cdna4/forms.jsonl")) as f:
        for line in f:
            r = json.loads(line)
            names[r["id"]] = r["mnemonic"]
    return names


def load_o1(root):
    ev = {}
    for p in sorted(glob.glob(os.path.join(root, "inventory/isa/cdna4/evidence/*.jsonl"))):
        with open(p) as f:
            for line in f:
                r = json.loads(line)
                ev.setdefault((r["class_id"], r["path"]), []).append((os.path.basename(p), r))
    mem = {}
    mp = os.path.join(root, "inventory/isa/cdna4/o1_mem_verdicts.json")
    if os.path.exists(mp):
        with open(mp) as f:
            mem = {int(k): v for k, v in json.load(f).get("classes", {}).items()}
    return ev, mem


def o1_status(ev, mem, form):
    """(passing, text) of a form."""
    cls, path = form
    if cls in mem:
        v = mem[cls]
        ok = v.get("callback") == "pass" and v.get("issue") == "pass"
        return ok, f"o1_mem_verdicts.json: callback {v.get('callback')}, issue {v.get('issue')}"
    rows = ev.get(form, [])
    if not rows:
        return False, "no O1 evidence"
    files = sorted({f for f, _ in rows})
    statuses = sorted({r["status"] for _, r in rows})
    modes = sorted({r["mode"] for _, r in rows})
    recs = sum(r.get("records", 0) for _, r in rows)
    ok = statuses == ["passing"]
    return ok, (f"{'/'.join(statuses)} ({', '.join(files)}; modes "
                f"{','.join(map(str, modes))}; {recs} records)")


def load_shadow(ffi_root):
    """class id -> [compared, mismatched, reports, DPP calls, SDWA calls]; the list of reports
    read."""
    tot, used = {}, []
    for d in sorted(glob.glob(os.path.join(ffi_root, "ffi-runs*", ""))):
        for n in PRODUCTION:
            p = os.path.join(d, "runs", n + ".report.json")
            if not os.path.exists(p):
                continue
            with open(p) as f:
                r = json.load(f)
            if "shadow" not in r.get("modes", []):
                continue
            used.append(os.path.relpath(p, ffi_root))
            for row in r.get("per_class", []):
                t = tot.setdefault(row["class_id"], [0, 0, 0, 0, 0])
                t[0] += row.get("shadow_compared", 0)
                t[1] += row.get("shadow_mismatched", 0)
                t[2] += 1
                t[3] += row.get("served_dpp", 0)
                t[4] += row.get("served_sdwa", 0)
    return tot, used


def evaluate(root, ffi_root):
    names = load_forms(root)
    ev, mem = load_o1(root)
    shadow, used = load_shadow(ffi_root)
    out = []
    for (path, thm, pr, title, before, after) in THEOREMS:
        forms = []
        for fm in before + after:
            if fm not in forms:
                forms.append(fm)
        rows, missing = [], []
        for fm in forms:
            cls, p = fm
            ok, o1 = o1_status(ev, mem, fm)
            comp, mis, n, dpp, sdwa = shadow.get(cls, [0, 0, 0, 0, 0])
            note = f"{n} reports" if n else "class in no production shadow report"
            if p == E:
                comp -= dpp + sdwa
            elif p == DPP:
                comp = dpp
                note += "; DPP calls (served_dpp), mismatches of the class"
            else:
                comp = 0
                note += f"; path {p} not attributable"
            name = names.get(cls, "?")
            if not ok:
                missing.append(f"class {cls} {name} ({p}) not O1-passing")
            if comp == 0:
                missing.append(f"class {cls} {name} ({p}) never shadow-compared")
            if mis:
                missing.append(f"class {cls} {name} ({p}) has {mis} shadow mismatches")
            rows.append((cls, name, p, o1, comp, mis, note))
        out.append({"path": path, "thm": thm, "pr": pr, "title": title, "before": before,
                    "after": after, "rows": rows, "missing": missing,
                    "verdict": "applies to rocjitsu" if not missing else "Lean-only"})
    return out, used


def render(res, used, ffi_root):
    lines = ["# V6: do the V5 equivalences apply to rocjitsu?", "",
             "Generated by `tools/v6_report.py`; see `docs/v5.md` for the theorems. A theorem applies "
             "to rocjitsu when every form its regions use is O1-passing and shadow-compared with "
             "zero mismatches; otherwise it is Lean-only.", "",
             f"Shadow counters: the production shadow reports under "
             f"`{ffi_root.replace(os.path.expanduser('~'), '~')}` "
             f"({len(used)} reports: " + ", ".join(sorted({u.split('/')[0] for u in used}))
             + "), summed per class.", ""]
    for t in res:
        lines += [f"## PR #{t['pr']}: {t['title']}", "",
                  f"`{t['thm']}` (`{t['path']}`)", "",
                  "| class | mnemonic | path | O1 | shadow compared | mismatched | note |",
                  "|---|---|---|---|---|---|---|"]
        for (cls, name, p, o1, comp, mis, note) in t["rows"]:
            lines.append(f"| {cls} | {name} | {p} | {o1} | {comp} | {mis} | {note} |")
        lines += ["", f"**Verdict:** {t['verdict']}", ""]
        if t["missing"]:
            lines += ["Missing:", ""] + [f"* {m}" for m in t["missing"]] + [""]
    return "\n".join(lines)


def verdicts_of(text):
    """theorem -> verdict, from a rendered report."""
    out, cur = {}, None
    for line in text.splitlines():
        m = re.match(r"^`([\w.]+)` \(", line)
        if m:
            cur = m.group(1)
        m = re.match(r"^\*\*Verdict:\*\* (.+)$", line)
        if m and cur:
            out[cur] = m.group(1)
    return out


def check(root, res, report):
    bad = []
    for t in res:
        p = os.path.join(root, t["path"])
        if not os.path.exists(p):
            bad.append(f"{t['path']}: missing")
            continue
        with open(p) as f:
            src = f.read()
        short = t["thm"].rsplit(".", 1)[1]
        if not re.search(rf"^theorem {re.escape(short)}\b", src, re.M):
            bad.append(f"{t['path']}: no theorem {short}")
        for (cls, _, _, o1, _, _, _) in t["rows"]:
            if not re.search(rf"\bclass {cls}\b", src):
                bad.append(f"{t['path']}: class {cls} not named in the doc comment")
            if o1 == "no O1 evidence":
                bad.append(f"{t['thm']}: class {cls} has no O1 evidence")
    rp = os.path.join(root, report)
    if not os.path.exists(rp):
        bad.append(f"{report}: missing")
    else:
        with open(rp) as f:
            old = verdicts_of(f.read())
        new = {t["thm"]: t["verdict"] for t in res}
        if old != new:
            bad.append(f"{report}: verdicts {old} differ from the recomputed {new}")
    for b in bad:
        print("v6_report:", b, file=sys.stderr)
    return not bad


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default=".")
    ap.add_argument("--ffi-root", default=os.path.expanduser("~/rjisa-builds"))
    ap.add_argument("--out", default="reports/v6.md")
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args()
    res, used = evaluate(a.root, a.ffi_root)
    for t in res:
        print(f"{t['thm']}: {t['verdict']}" + (f" ({len(t['missing'])} missing)"
                                                if t["missing"] else ""))
    if a.check:
        ok = check(a.root, res, a.out)
        print("v6_report: check", "ok" if ok else "FAILED")
        sys.exit(0 if ok else 1)
    with open(os.path.join(a.root, a.out), "w") as f:
        f.write(render(res, used, a.ffi_root))
    print("v6_report: wrote", a.out)


if __name__ == "__main__":
    main()
