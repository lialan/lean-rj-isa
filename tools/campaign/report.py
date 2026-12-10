#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Campaign counts, acceptance and report (plan §4 Phase 5 items 3 and "Done when";
docs/campaign.md).

  report.py build [--out DIR] [--check]   OUT's verdicts and adapter reports ->
                                          inventory/isa/cdna4/campaign.json (--check: compare)
  report.py render [--check]              campaign.json -> reports/campaign.md (--check: compare)
  report.py verify                        the committed campaign.json's invariants
  report.py gate [--out DIR]              exit 1 unless every "done when" item holds

Counts per suite and mode (lean, shadow): issue attempts (where the harness counts them),
pre-callback exits (attempts minus adapter callbacks over the counted units), eligible
callbacks (every adapter callback), Lean results by status, native fallback by reason, actual
comparisons, mismatches, Lean-served / eligible and Lean-served / dynamic instructions. Every
eligible callback falls in exactly one class: served (applied in lean mode, compared in shadow
mode) or a fallback (guard, not covered, model gap, unsupported effect); `verify` checks the
partition per run and class.
"""

import argparse
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import adapter_check  # noqa: E402
import runner  # noqa: E402
import suites  # noqa: E402

ROOT = suites.ROOT
JSON = "inventory/isa/cdna4/campaign.json"
MD = "reports/campaign.md"
APPROVED = "tools/campaign/approved.json"
TRIAGE = "tools/campaign/triage.json"
SCHEMA = "lean-rj-isa/campaign/v1"
SUITE_ORDER = ("simd", "kernels", "fuzz", "isadiff", "hip", "cts")
COUNTERS = ("calls", "guard", "not_covered", "model_gap", "served", "effect_unsupported",
            "effect_memory", "served_allowance", "served_memory", "served_events", "served_dpp",
            "served_sdwa", "shadow_compared", "shadow_mismatched", "shadow_allowed",
            "shadow_allowed_words", "shadow_events_uncompared", "ub_lean", "shadow_ub_native",
            "shadow_ub_differ", "batch_miss", "shadow_clock_allowed")
FALLBACKS = ("guard", "not_covered", "model_gap", "effect_unsupported")
# The fallback reason of each kind of the adapter's per-detail histogram (`fallback_details`).
DETAIL_REASON = {"model_gap": "model_gap", "batch_miss": "model_gap",
                 "effect_unsupported": "effect_unsupported"}
SERVED_TARGET = 0.99
MAX_LISTED = 200


def ratio(n, d):
    return None if not d else round(n / d, 6)


def pct(r):
    return "n/a" if r is None else f"{100 * r:.3f}%"


def load(rel):
    return json.load(open(os.path.join(ROOT, rel)))


def approved_reason(approved, u):
    """The approval of unserved path u: its class is the entry's `class` (or one of `classes`;
    "*" is any), its reason the entry's `reason`, its detail contains `detail` and matches the
    whole of `detail_regex`, and with `batch_miss` every call of the path is a batch miss."""
    detail = u["detail"] or ""
    for a in approved:
        classes = a.get("classes") or [a["class"]]
        if ("*" not in classes and u["class"] not in classes) or a["reason"] != u["reason"]:
            continue
        if a.get("detail") and a["detail"] not in detail:
            continue
        if a.get("detail_regex") and not re.fullmatch(a["detail_regex"], detail):
            continue
        if a.get("batch_miss") and not (u["count"] and u.get("batch_miss") == u["count"]):
            continue
        return a
    return None


def fallback_paths(row, reason, calls):
    """(detail, calls, batch-miss calls) of the `calls` fallbacks of `reason` in a report row.
    Model gaps and unsupported effects split by the adapter's per-detail histogram
    (`fallback_details`, report v6); the calls beyond its bound form a path with detail None. A
    report without the histogram gives one path with the row's first model-gap detail."""
    if reason not in DETAIL_REASON.values():
        return [(None, calls, 0)]
    misses = row.get("batch_miss", 0) if reason == "model_gap" else 0
    if "fallback_details" not in row:
        return [(row.get("first_model_gap"), calls, misses)]
    paths = {}
    for d in row["fallback_details"]:
        if DETAIL_REASON.get(d["kind"]) != reason:
            continue
        p = paths.setdefault(d["detail"], [0, 0])
        p[0] += d["calls"]
        p[1] += d["calls"] if d["kind"] == "batch_miss" else 0
    out = [(detail, n, m) for detail, (n, m) in paths.items()]
    listed = sum(n for _d, n, _m in out)
    if calls > listed:
        out.append((None, calls - listed, misses - sum(m for _d, _n, m in out)))
    return out


def triage_of(triage, m):
    for t in triage:
        classes = t.get("classes") or [t["class"]]
        if "*" not in classes and m["class"] not in classes:
            continue
        if t.get("what") and t["what"] not in m["what"]:
            continue
        if t.get("words") and t["words"] != m["words"]:
            continue
        return t
    return None


REQUEST_HEX = 4096


def hex_words(h):
    """A shadow-log encoding (hex of the little-endian bytes) as 32-bit words."""
    if not isinstance(h, str) or not h or len(h) % 8:
        return str(h)
    return " ".join("0x%08x" % int.from_bytes(bytes.fromhex(h[i:i + 8]), "little")
                    for i in range(0, len(h), 8))


def repro_of(out, suite, uid, cls):
    """The triage.py reproducer of (suite, unit, class), if one was made."""
    rel = os.path.join("triage", suite, runner.safe(cls), runner.safe(uid), "repro.json")
    j = runner.read_json(os.path.join(out, rel))
    if not j:
        return None
    recs = j["records"]
    statuses = {}
    for r in recs:
        statuses[r["lean"]] = statuses.get(r["lean"], 0) + 1
    odd = [r for r in recs if r["lean"] != "served"]
    ex = (odd or recs or [None])[0]
    if ex is not None:
        ex = dict(ex)
        full = len(ex["request"])
        if full > REQUEST_HEX:
            ex["request"] = ex["request"][:REQUEST_HEX]
            ex["request_truncated_from_hex_chars"] = full
    return {"file": rel, "unit": uid, "captured": j.get("captured"), "looked_at": j.get("looked_at"),
            "records": len(recs), "lean_statuses": statuses,
            "example": ex, "report_row": j.get("report_row"),
            "shadow_log": [{"event": x.get("event"), "words": x.get("words"),
                            "details": x.get("details", [])[:4]} for x in j.get("shadow_log", [])[:2]]}


def shadow_records(path):
    out = []
    try:
        lines = open(path).read().splitlines()
    except OSError:
        return out
    for line in lines:
        try:
            out.append(json.loads(line))
        except ValueError:
            pass
    return out


def build(out):
    status = load("inventory/isa/cdna4/isa_status.json")
    fam = {c["id"]: c["family"] for c in status["classes"]}
    names = {c["id"]: c["class"] for c in status["classes"]}
    paths = {c["id"]: [p["path"] for p in c["paths"]] for c in status["classes"]}
    approved = load(APPROVED)["approved"]
    triage = load(TRIAGE)["triage"]
    ident = runner.read_json(os.path.join(out, "identity.json"), {})
    ctx = {"out": out, "build": ident.get("build", {}).get("dir", ""), "rj": "", "rjb": "", "jobs": 1}
    doc = {"schema": SCHEMA, "generated_by": "tools/campaign/report.py build", "identity": ident,
           "cpu": {"rule": "RJ_FORCE_SCALAR=1 in every run: ArithmeticExecution::flags() drops the "
                           "host CPU bits (arithmetic_policy.h:49) and force_scalar() holds "
                           "(arithmetic_policy.h:45), the flags and gate of "
                           "limit_cpu_level(RJ_CPU_BASELINE) (arithmetic_policy.cpp:68-71); the "
                           "adapter sends ComputeUnitCore::arithmetic_flags() in every request, so "
                           "Lean and native use the same flags. The O3 recorder also calls "
                           "limit_arithmetic_cpu_level(RJ_CPU_BASELINE) (--cpu-limit baseline); "
                           "fuzz inputs select CPU selector 1 (RJ_CPU_BASELINE). simd_correctness "
                           "cases that flip the scalar test seam (util::set_force_scalar_for_testing) "
                           "run their SIMD half at the detected tier.",
                   "effective": {}},
           "suites": {}, "classes": [], "unserved": [], "mismatches": [], "mismatch_calls": [],
           "classification": [],
           "static": {}, "missing_counters": MISSING_COUNTERS, "done_when": {}}
    per_class = {}
    unserved = {}
    covered_seen = set()
    for name in SUITE_ORDER:
        s = suites.SUITES[name](ctx)
        units = runner.read_json(os.path.join(out, name, "units.json"))
        verd = runner.read_json(os.path.join(out, name, "verdicts.json"))
        if units is None or verd is None:
            continue
        sd = {"title": s.title, "selection": s.selection, "counting": s.counting,
              "output_check": s.output_check, "planned_units": len(units["units"]), "modes": {},
              "failures": [], "excluded": units.get("excluded", []),
              "not_built": units.get("not_built", []), "time_boxed": [], "skipped_by_program": []}
        if name == "simd":
            sd["source_tests"] = units.get("source_tests")
        for mode in runner.MODES:
            mv = verd["modes"].get(mode)
            if mv is None:
                continue
            boxed = [r for r in mv["runs"] if r["facts"].get("time_boxed")]
            m = {"cpu": mv["cpu"], "runs": len(mv["runs"]),
                 "passed": sum(1 for r in mv["runs"] if not r["problems"] and r not in boxed),
                 "timed_out": sum(1 for r in mv["runs"] if r["timed_out"]),
                 "time_boxed": len(boxed),
                 "seconds": round(sum(r["seconds"] for r in mv["runs"]), 1)}
            for r in boxed:
                sd.setdefault("time_boxed", []).append({"unit": r["unit"], "mode": mode,
                                                        "seconds": r["seconds"]})
            for r in mv["runs"]:
                if r["problems"]:
                    sd["failures"].append({"unit": r["unit"], "mode": mode, "problems": r["problems"][:5]})
                elif mode == "shadow" and r["facts"].get("skipped"):
                    sd["skipped_by_program"].append({"unit": r["unit"], "why": r["facts"]["skipped"]})
            for r in mv["runs"]:
                for k in ("arithmetic_cpu", "arithmetic_semantics", "cu_arithmetic_flags"):
                    v = r["facts"].get(k)
                    if v is not None:
                        doc["cpu"]["effective"].setdefault(f"{name}.{k}", {}).setdefault(str(v), 0)
                        doc["cpu"]["effective"][f"{name}.{k}"][str(v)] += 1
            if mode == "native":
                # Native runs only the units with callbacks in the suites that select by shadow.
                att = [r["facts"]["issue_attempts"] for r in mv["runs"] if "issue_attempts" in r["facts"]]
                m["issue_attempts"] = sum(att) if att else None
                if name == "kernels":
                    m["native_equals_pinned"] = sum(1 for r in mv["runs"]
                                                    if r["facts"].get("native_equals_pinned_recording"))
                sd["modes"][mode] = m
                continue
            tot = {c: 0 for c in COUNTERS}
            att_total, att_calls, att_units, served_counted = 0, 0, 0, 0
            known = {}
            unit_fallback = {}
            m["units_with_callbacks"] = 0
            for r in mv["runs"]:
                d = os.path.join(out, name, mode, r["dir"])
                rep = runner.read_json(os.path.join(d, "report.json"))
                if rep is None:
                    continue
                calls = rep["totals"]["calls"]
                m["units_with_callbacks"] += calls > 0
                covered_seen.add((rep.get("classes"), rep.get("covered")))
                for c in COUNTERS:
                    tot[c] += rep["totals"].get(c, 0)
                unit_fallback[r["unit"]] = sum(rep["totals"].get(c, 0) for c in FALLBACKS)
                if "issue_attempts" in r["facts"] and calls > 0:
                    att_total += r["facts"]["issue_attempts"]
                    att_calls += calls
                    att_units += 1
                    served_counted += rep["totals"]["served"]
                    for why, k in r["facts"].get("pre_callback_known", {}).items():
                        known[why] = known.get(why, 0) + k
                for row in rep["per_class"]:
                    cid = row["class_id"]
                    pc = per_class.setdefault(cid, {})
                    slot = pc.setdefault(name, {}).setdefault(mode, {c: 0 for c in COUNTERS})
                    for c in COUNTERS:
                        slot[c] += row.get(c, 0)
                    fb = {c: row.get(c, 0) for c in FALLBACKS}
                    parts = (fb["guard"] + fb["not_covered"] + fb["model_gap"] + row["served"] +
                             (fb["effect_unsupported"] if mode == "lean" else 0))
                    ok = parts == row["calls"] and (mode == "lean" or row["served"] == row["shadow_compared"])
                    if not ok:
                        doc["classification"].append({"suite": name, "mode": mode, "unit": r["unit"],
                                                      "class": row["class"], "row": row})
                    for reason in FALLBACKS:
                        if not fb[reason]:
                            continue
                        for detail, k, misses in fallback_paths(row, reason, fb[reason]):
                            key = (cid, name, mode, reason, detail)
                            u = unserved.setdefault(key, {"class_id": cid, "class": row["class"],
                                                          "family": fam.get(cid), "suite": name,
                                                          "mode": mode, "reason": reason,
                                                          "detail": detail, "count": 0,
                                                          "batch_miss": 0, "units": []})
                            u["count"] += k
                            u["batch_miss"] += misses
                            if len(u["units"]) < 5:
                                u["units"].append(r["unit"])
                if mode == "shadow":
                    for rec in shadow_records(os.path.join(d, "shadow.log")):
                        if rec.get("event") not in ("shadow_mismatch", "shadow_ub_differ"):
                            continue
                        dets = rec.get("details", [])
                        mm = {"suite": name, "unit": r["unit"], "event": rec["event"],
                              "class_id": rec.get("class_id"), "class": rec.get("class"),
                              "mnemonic": rec.get("mnemonic"), "words": rec.get("words"),
                              "literal": rec.get("literal"), "pc": rec.get("pc"),
                              "what": ",".join(sorted({x.get("what", "") for x in dets})) or rec["event"],
                              "details": dets[:8], "mismatches": rec.get("mismatches"),
                              "ub_lean": rec.get("ub_lean"), "ub_native": rec.get("ub_native"),
                              "request": rec.get("request"), "reply": rec.get("reply"),
                              "log": os.path.join(name, mode, r["dir"], "shadow.log")}
                        t = triage_of(triage, mm)
                        mm["classification"] = t["classification"] if t else "unclassified"
                        mm["semantic"] = t.get("semantic", True) if t else True
                        mm["evidence"] = t.get("evidence") if t else None
                        doc["mismatches"].append(mm)
                    for row in rep["per_class"]:
                        if row.get("shadow_mismatched"):
                            doc["mismatch_calls"].append({"suite": name, "unit": r["unit"],
                                                          "class": row["class"],
                                                          "calls": row["shadow_mismatched"]})
            m.update({k: tot[k] for k in COUNTERS})
            m["eligible"] = tot["calls"]
            # Every class is covered (rjisa_ffi_cdna4_coverage), so Lean answers every call
            # outside the native guards.
            m["lean_results"] = tot["calls"] - tot["guard"]
            m["fallback"] = {c: tot[c] for c in FALLBACKS}
            m["fallback"]["effect_memory"] = tot["effect_memory"]
            # Wire version 4: model gaps that are reads outside the request's register batch.
            m["fallback"]["batch_miss"] = tot["batch_miss"]
            m["fallback_total"] = sum(tot[c] for c in FALLBACKS) - (
                tot["effect_unsupported"] if mode == "shadow" else 0)
            m["served_over_eligible"] = ratio(tot["served"], tot["calls"])
            m["issue_attempts"] = att_total if att_units else None
            m["issue_attempts_units"] = att_units
            m["pre_callback_exits"] = (att_total - att_calls) if att_units else None
            if att_units:
                rest = m["pre_callback_exits"] - sum(known.values())
                m["pre_callback_exits_by_reason"] = dict(known, **{
                    "execute_instruction_locked early returns and other issue-loop exits (no per-reason counter)": rest})
            m["served_over_dynamic"] = ratio(served_counted, att_total) if att_units else None
            m["fully_supported_units"] = sum(1 for v in unit_fallback.values() if v == 0)
            sd["modes"][mode] = m
        sd["failures"] = sd["failures"][:MAX_LISTED]
        doc["suites"][name] = sd
    # per class, static coverage
    for cid in sorted(per_class):
        row = {"class_id": cid, "class": names.get(cid), "family": fam.get(cid), "suites": per_class[cid]}
        doc["classes"].append(row)
    compared = {}
    for cid, pc in per_class.items():
        for sname, modes in pc.items():
            sh = modes.get("shadow")
            if not sh:
                continue
            c = compared.setdefault(cid, {"execute_impl": 0, "modifier:dpp": 0, "modifier:sdwa": 0, "calls": 0})
            c["calls"] += sh["calls"]
            c["modifier:dpp"] += sh["served_dpp"]
            c["modifier:sdwa"] += sh["served_sdwa"]
            c["execute_impl"] += sh["shadow_compared"] - sh["served_dpp"] - sh["served_sdwa"]
    by_family = {}
    path_total, path_hit = 0, 0
    for c in status["classes"]:
        f = by_family.setdefault(c["family"], {"classes": 0, "executed": 0, "compared": 0,
                                               "paths": 0, "paths_compared": 0})
        f["classes"] += 1
        cc = compared.get(c["id"])
        if cc and cc["calls"]:
            f["executed"] += 1
        if cc and (cc["execute_impl"] + cc["modifier:dpp"] + cc["modifier:sdwa"]):
            f["compared"] += 1
        for p in paths[c["id"]]:
            f["paths"] += 1
            path_total += 1
            if cc and cc.get(p, 0) > 0:
                f["paths_compared"] += 1
                path_hit += 1
    by_path = {}
    for c in status["classes"]:
        for p in paths[c["id"]]:
            b = by_path.setdefault(p, {"paths": 0, "compared": 0})
            b["paths"] += 1
            cc = compared.get(c["id"])
            if cc and cc.get(p, 0) > 0:
                b["compared"] += 1
    executed_not_compared = sorted(names[cid] for cid, cc in compared.items()
                                   if cc["calls"] and not (cc["execute_impl"] + cc["modifier:dpp"] + cc["modifier:sdwa"]))
    doc["static"] = {"classes": len(status["classes"]), "paths": path_total,
                     "classes_executed": sum(1 for cc in compared.values() if cc["calls"]),
                     "classes_compared": sum(1 for cc in compared.values()
                                             if cc["execute_impl"] + cc["modifier:dpp"] + cc["modifier:sdwa"]),
                     "paths_compared": path_hit, "by_path": by_path, "by_family": by_family,
                     "executed_not_compared": executed_not_compared}
    # unserved paths
    for u in sorted(unserved.values(), key=lambda u: (u["suite"], u["mode"], u["reason"], u["class_id"])):
        a = approved_reason(approved, u)
        u["approved"] = bool(a)
        u["approval"] = a.get("why") if a else None
        t = triage_of(triage, {"class": u["class"], "what": u["reason"] + ": " + (u["detail"] or ""),
                               "words": None})
        u["classification"] = t["classification"] if t else ("approved" if a else "unclassified")
        u["evidence"] = t.get("evidence") if t else None
        # triage.py all makes the reproducer from one of the listed units (repro_unit).
        u["repro"] = next((r for r in (repro_of(out, u["suite"], x, u["class"]) for x in u["units"]) if r),
                          None)
        doc["unserved"].append(u)
    for mm in doc["mismatches"]:
        mm["repro"] = repro_of(out, mm["suite"], mm["unit"], mm["class"])
    doc["adapter"] = adapter_check.check()
    doc["adapter"]["reports_classes_covered"] = sorted([c, v] for c, v in covered_seen)
    doc["done_when"] = done_when(doc)
    return doc


MISSING_COUNTERS = [
    {"counter": "issue attempts per callback-eligible instruction (all suites)",
     "why": "the adapter counts callbacks only; issue attempts come from each harness's own "
            "observation (O3 recorder trace, fuzz `executed`, region `executed`) and are missing "
            "for simd_correctness (direct execute_instruction calls)",
     "where": "a counter at the top of ComputeUnitCore::execute_instruction_locked "
              "(compute_unit.h:1680) and of the async MMA submission (compute_unit.cpp:3560), "
              "reported by the adapter (patch 0001 + ffi/rocjitsu)"},
    {"counter": "pre-callback exits by reason",
     "why": "derived only as attempts minus callbacks; the reason of each exit (discards_valu_result "
            "compute_unit.h:1689, s_set_vgpr_msb drop :1684, s_trap/s_code_end entry "
            "compute_unit.cpp:3666-3731, s_setpc to 0 :3755, before-execute hook failure :3652) is "
            "not observable",
     "where": "one counter per early return of execute_instruction_locked and the issue loop's "
              "pre-execute returns (patch 0001)"},
    {"counter": "effective arithmetic flags per callback",
     "why": "the request carries ComputeUnitCore::arithmetic_flags() but the report does not "
            "aggregate it; the campaign records the CPU rule and the harnesses' own reports "
            "(fuzz arithmetic_cpu, O3 cu_arithmetic_flags)",
     "where": "a per-flags-value call count in the adapter report (ffi/rocjitsu/lean_backend_cdna4.cpp)"},
]


def done_when(doc):
    out = {}
    sh = [(n, s["modes"]["shadow"]) for n, s in doc["suites"].items() if "shadow" in s["modes"]]
    ln = [(n, s["modes"]["lean"]) for n, s in doc["suites"].items() if "lean" in s["modes"]]
    compared = sum(m["shadow_compared"] for _n, m in sh)
    mism = sum(m["shadow_mismatched"] for _n, m in sh)
    unapproved_sh = [u for u in doc["unserved"] if u["mode"] == "shadow" and not u["approved"]
                     and u["reason"] != "effect_unsupported"]
    # A run's mismatching calls of a class are non-semantic when every one was logged and every
    # logged record has a triage entry with "semantic": false (a nondeterministic input).
    recs = {}
    for mm in doc["mismatches"]:
        recs.setdefault((mm["suite"], mm["unit"], mm["class"]), []).append(mm)
    non_semantic = sum(g["calls"] for g in doc.get("mismatch_calls", [])
                       if len(recs.get((g["suite"], g["unit"], g["class"]), [])) == g["calls"]
                       and not any(x["semantic"] for x in recs[(g["suite"], g["unit"], g["class"])]))
    out["shadow_zero_mismatch"] = {
        "met": compared > 0 and mism - non_semantic == 0 and not doc["classification"],
        "compared": compared, "mismatched": mism, "non_semantic": non_semantic,
        "semantic": mism - non_semantic, "mismatch_records": len(doc["mismatches"]),
        "ub_differ": sum(m["shadow_ub_differ"] for _n, m in sh),
        "clock_allowed": sum(m.get("shadow_clock_allowed", 0) for _n, m in sh)}
    # A class executed in shadow mode only on approved fallback paths (every shadow call of it an
    # approved unserved path) is outside the supported subset: it has no call to compare.
    sh_calls = {c["class"]: sum(m.get("shadow", {}).get("calls", 0) for m in c["suites"].values())
                for c in doc["classes"]}
    approved_calls = {}
    for u in doc["unserved"]:
        if u["mode"] == "shadow" and u["approved"]:
            approved_calls[u["class"]] = approved_calls.get(u["class"], 0) + u["count"]
    only_approved = [c for c in doc["static"]["executed_not_compared"]
                     if sh_calls.get(c) and approved_calls.get(c, 0) == sh_calls[c]]
    uncompared = [c for c in doc["static"]["executed_not_compared"] if c not in only_approved]
    out["shadow_supported_zero_fallback"] = {
        "met": not unapproved_sh and not uncompared,
        "unapproved_fallback_paths": len(unapproved_sh),
        "unapproved_fallback_calls": sum(u["count"] for u in unapproved_sh),
        "executed_classes": doc["static"]["classes_executed"],
        "compared_classes": doc["static"]["classes_compared"],
        "executed_not_compared": uncompared,
        "executed_only_on_approved_fallback": only_approved}
    lean_fail = [f for n, s in doc["suites"].items() for f in s["failures"] if f["mode"] == "lean"]
    unapproved_ln = [u for u in doc["unserved"] if u["mode"] == "lean" and not u["approved"]]
    out["lean_passes"] = {
        "met": bool(ln) and not lean_fail and not unapproved_ln,
        "runs": sum(m["runs"] for _n, m in ln), "passed": sum(m["passed"] for _n, m in ln),
        "failing_runs": len(lean_fail), "unapproved_fallback_paths": len(unapproved_ln),
        "fully_supported_units": sum(m["fully_supported_units"] for _n, m in ln)}
    served = sum(m["served"] for _n, m in ln)
    elig = sum(m["eligible"] for _n, m in ln)
    sh_served = sum(m["served"] for _n, m in sh)
    sh_elig = sum(m["eligible"] for _n, m in sh)
    r_lean, r_sh = ratio(served, elig), ratio(sh_served, sh_elig)
    out["served_99"] = {
        "met": r_lean is not None and r_lean >= SERVED_TARGET and r_sh is not None and r_sh >= SERVED_TARGET,
        "lean": {"served": served, "eligible": elig, "ratio": r_lean},
        "shadow": {"served": sh_served, "eligible": sh_elig, "ratio": r_sh},
        "per_suite": {n: {"lean": s["modes"].get("lean", {}).get("served_over_eligible"),
                          "shadow": s["modes"].get("shadow", {}).get("served_over_eligible"),
                          "pre_callback_exits_shadow": s["modes"].get("shadow", {}).get("pre_callback_exits")}
                      for n, s in doc["suites"].items()},
        "unserved_paths": len(doc["unserved"])}
    native_fail = [f for n, s in doc["suites"].items() for f in s["failures"] if f["mode"] == "native"]
    sh_fail = [f for n, s in doc["suites"].items() for f in s["failures"] if f["mode"] == "shadow"]
    out["runs_clean"] = {"met": not native_fail and not sh_fail and not lean_fail,
                         "native_failing": len(native_fail), "shadow_failing": len(sh_fail),
                         "lean_failing": len(lean_fail),
                         "time_boxed": sum(len(s.get("time_boxed", [])) for s in doc["suites"].values())}
    return out


# ------------------------------------------------------------------------------------------------
# rendering

def table(header, rows):
    out = ["| " + " | ".join(header) + " |", "|" + "|".join("---" for _ in header) + "|"]
    for r in rows:
        out.append("| " + " | ".join(str(x) for x in r) + " |")
    return "\n".join(out)


def n(v):
    return "n/a" if v is None else f"{v:,}"


def render(doc):
    L = ["# Campaign: rocjitsu's suites in the native, shadow and lean backends",
         "",
         f"Generated by `tools/campaign/report.py render` from `{JSON}`; do not edit. "
         "Method, suites and counting rules: `docs/campaign.md`.",
         ""]
    ident = doc.get("identity", {})
    if ident:
        L += ["## Identity", "",
              f"- lean-rj-isa `{ident.get('lean_rj_isa', {}).get('head', '?')[:12]}`"
              f"{' (dirty)' if ident.get('lean_rj_isa', {}).get('dirty') else ''}; "
              f"library sha256 `{(ident.get('library', {}).get('sha256') or '?')[:16]}`; rocm-systems "
              f"`{ident.get('rocm_systems_pin', '?')[:12]}` with `ffi/patches`.",
              f"- host: {ident.get('host', {}).get('cpu')} (avx2 {ident.get('host', {}).get('avx2')}, "
              f"avx512f {ident.get('host', {}).get('avx512f')}).",
              f"- CPU tier: {doc['cpu']['rule']}",
              ""]
        eff = doc["cpu"].get("effective") or {}
        if eff:
            L += ["Effective arithmetic settings reported by the harnesses (runs per value): " +
                  "; ".join(f"{k}: " + ", ".join(f"{v} {c}" for v, c in sorted(d.items()))
                            for k, d in sorted(eff.items())) + ".", ""]
    L += ["## Done when (plan §4 Phase 5)", ""]
    dw = doc["done_when"]
    rows = []
    s = dw.get("shadow_zero_mismatch", {})
    rows.append(["shadow: zero semantic mismatches on all compared callbacks",
                 "met" if s.get("met") else "NOT MET",
                 f"{n(s.get('compared'))} compared, {n(s.get('mismatched'))} mismatched "
                 f"({n(s.get('mismatch_records'))} logged records): {n(s.get('semantic'))} semantic, "
                 f"{n(s.get('non_semantic'))} non-semantic (triaged, listed below); "
                 f"{n(s.get('clock_allowed'))} clock allowances; "
                 f"{n(s.get('ub_differ'))} diagnostic differences"])
    s = dw.get("shadow_supported_zero_fallback", {})
    extra = ""
    if s.get("executed_only_on_approved_fallback"):
        extra += f"; executed only on approved fallback paths: {', '.join(s['executed_only_on_approved_fallback'])}"
    if s.get("executed_not_compared"):
        extra += f"; executed, never compared: {', '.join(s['executed_not_compared'])}"
    rows.append(["shadow: supported subset has zero fallback and nonzero per-form comparisons",
                 "met" if s.get("met") else "NOT MET",
                 f"{n(s.get('unapproved_fallback_calls'))} unapproved fallback calls on "
                 f"{n(s.get('unapproved_fallback_paths'))} paths; {n(s.get('compared_classes'))} of "
                 f"{n(s.get('executed_classes'))} executed classes compared{extra}"])
    s = dw.get("lean_passes", {})
    rows.append(["lean: same workloads pass their native output and event checks; fully supported "
                 "fixtures without fallback", "met" if s.get("met") else "NOT MET",
                 f"{n(s.get('passed'))} of {n(s.get('runs'))} runs pass; "
                 f"{n(s.get('unapproved_fallback_paths'))} unapproved fallback paths; "
                 f"{n(s.get('fully_supported_units'))} fully supported runs"])
    s = dw.get("served_99", {})
    rows.append(["Lean serves >= 99% of eligible dynamic callbacks", "met" if s.get("met") else "NOT MET",
                 f"lean {n(s.get('lean', {}).get('served'))} / {n(s.get('lean', {}).get('eligible'))} = "
                 f"{pct(s.get('lean', {}).get('ratio'))}; shadow {n(s.get('shadow', {}).get('served'))} / "
                 f"{n(s.get('shadow', {}).get('eligible'))} = {pct(s.get('shadow', {}).get('ratio'))}; "
                 f"{n(s.get('unserved_paths'))} unserved paths listed"])
    s = dw.get("runs_clean", {})
    rows.append(["every run passes (missing libraries, disabled fixtures and failures fail it)",
                 "met" if s.get("met") else "NOT MET",
                 f"failing runs: native {n(s.get('native_failing'))}, shadow {n(s.get('shadow_failing'))}, "
                 f"lean {n(s.get('lean_failing'))}; time-boxed runs (listed below) "
                 f"{n(s.get('time_boxed'))}"])
    L += [table(["item", "status", "numbers"], rows), ""]
    ad = doc.get("adapter")
    if ad:
        cov = ", ".join(f"{c} classes, {v} covered by Lean" for c, v in ad.get("reports_classes_covered", []))
        L += ["## Adapter completeness (item 1; `tools/campaign/adapter_check.py`)", "",
              f"- The adapter table (`ffi/rocjitsu/cdna4_adapter_table.inc`, `{ad.get('digest_line')}`) has "
              f"{n(ad['rows'])} rows for the {n(ad['classes'])} cdna4 classes, ids in class order, each with the "
              f"inventory's class, mnemonic and encoding; ExecSpec has {n(ad['execspec_impl'])} class bodies "
              f"and {n(ad['execspec_modifier'])} DPP/SDWA modifier bodies, all on table rows; the "
              f"{n(ad['memory_classes'])} memory classes are rows ({n(ad['memory_classes_in_table'])}). "
              f"Every adapter report of the campaign: {cov or 'n/a'}.",
              f"- Problems: {'; '.join(ad['problems']) if ad['problems'] else 'none'}.",
              "- Rows whose operand names (documentation only: the gather walks the instruction's own "
              "operand arrays, `lean_backend_cdna4.cpp` `gather`) miss operands the ExecSpec body uses: " +
              (", ".join(f"{d['class']} ({d['id']}: {', '.join(d['missing'])})" for d in ad["operand_differences"])
               or "none") + ".",
              "- Still maintained by hand rather than generated from ExecSpec (p6-wire4's files; not "
              "changed here):"]
        L += [f"  - `{h['where']}`: {h['what']}." for h in ad["hand_maintained"]]
        L += [""]
    L += ["## Per-suite counts", ""]
    hdr = ["suite", "mode", "runs (pass; with callbacks)", "issue attempts", "pre-callback exits", "eligible callbacks",
           "Lean results", "served", "fallback guard / not covered / model gap (batch miss) / effect",
           "compared (clock allowance)", "mismatched", "served / eligible", "served / dynamic"]
    rows = []
    for name, sd in doc["suites"].items():
        for mode in ("native", "shadow", "lean"):
            m = sd["modes"].get(mode)
            if m is None:
                continue
            if mode == "native":
                rows.append([name, mode, f"{m['runs']} ({m['passed']})", n(m.get("issue_attempts")),
                             "", "", "", "", "", "", "", "", ""])
                continue
            fb = m["fallback"]
            rows.append([name, mode, f"{m['runs']} ({m['passed']}; {m['units_with_callbacks']})",
                         n(m["issue_attempts"]) + (
                             f" ({m['issue_attempts_units']} of {m['units_with_callbacks']} runs)"
                             if m["issue_attempts"] is not None
                             and m["issue_attempts_units"] < m["units_with_callbacks"] else ""),
                         n(m["pre_callback_exits"]), n(m["eligible"]), n(m["lean_results"]),
                         n(m["served"]),
                         f"{n(fb['guard'])} / {n(fb['not_covered'])} / {n(fb['model_gap'])} "
                         f"({n(fb.get('batch_miss', 0))}) / {n(fb['effect_unsupported'])}",
                         f"{n(m['shadow_compared'])} ({n(m.get('shadow_clock_allowed', 0))})"
                         if mode == "shadow" else "",
                         n(m["shadow_mismatched"]) if mode == "shadow" else "",
                         pct(m["served_over_eligible"]), pct(m["served_over_dynamic"])])
    L += [table(hdr, rows), ""]
    L += ["Issue counting rule and selection per suite:", ""]
    for name, sd in doc["suites"].items():
        L += [f"- **{name}** ({sd['title']}, {sd['planned_units']} planned units"
              + (f", {sd['source_tests']} source test definitions" if sd.get("source_tests") else "")
              + f"): {sd['selection']}. Issue attempts: {sd['counting']}. Output check: {sd['output_check']}."]
    L += [""]
    pce = [(name, mode, m["pre_callback_exits_by_reason"]) for name, sd in doc["suites"].items()
           for mode, m in sd["modes"].items() if m.get("pre_callback_exits")]
    if pce:
        L += ["Pre-callback exits by reason (issue attempts minus callbacks over the counted runs):", ""]
        L += [f"- {name} {mode}: " + "; ".join(f"{why}: {n(k)}" for why, k in by.items()) for name, mode, by in pce]
        L += [""]
    skipped = [(name, x) for name, sd in doc["suites"].items() for x in sd.get("excluded", [])]
    unbuilt = [(name, x) for name, sd in doc["suites"].items() for x in sd.get("not_built", [])]
    if skipped or unbuilt:
        L += ["Not run, each with its declared reason:", ""]
        reasons = {}
        for name, x in skipped:
            reasons.setdefault((name, x["reason"]), []).append(x["test"])
        for name, x in unbuilt:
            reasons.setdefault((name, "defined in the sources but not in the built binary (a build "
                                      "gate: mfma_simd_exact_test.cpp needs RJ_ENABLE_EXPENSIVE_CHECKS, "
                                      "tests/CMakeLists.txt:2089-2093)"), []).append(x)
        for (name, why), tests in reasons.items():
            shown = ", ".join(f"`{t}`" for t in tests[:6]) + (f" and {len(tests) - 6} more" if len(tests) > 6 else "")
            L += [f"- **{name}**, {len(tests)}: {why}. {shown}."]
        L += [""]
    own = {}
    for name, sd in doc["suites"].items():
        for x in sd.get("skipped_by_program", []):
            own.setdefault((name, x["why"]), []).append(x["unit"])
    if own:
        L += ["Skipped by the program itself without a cdna4 callback in shadow mode (not gfx950 "
              "cases; a gfx950 case that skips fails its run):", ""]
        L += [f"- **{name}**, {len(us)}: `{why}`: " + ", ".join(f"`{u}`" for u in us[:6])
              + (f" and {len(us) - 6} more" if len(us) > 6 else "") + "."
              for (name, why), us in sorted(own.items())]
        L += [""]
    boxed = [(name, x) for name, sd in doc["suites"].items() for x in sd.get("time_boxed", [])]
    L += [f"Time-boxed (killed at the suite's time box; not completed, no counts): "
          + ("; ".join(f"{name} {x['mode']} `{x['unit']}` ({x['seconds']:,.0f} s)" for name, x in boxed)
             if boxed else "none") + ".", ""]
    rows = []
    for name, sd in doc["suites"].items():
        for mode in ("shadow", "lean"):
            m = sd["modes"].get(mode)
            if m is None:
                continue
            rows.append([name, mode, n(m["served_memory"]), n(m["served_events"]), n(m["served_dpp"]),
                         n(m["served_sdwa"]), n(m["served_allowance"]),
                         n(m["shadow_allowed"]) if mode == "shadow" else "",
                         n(m.get("shadow_clock_allowed", 0)) if mode == "shadow" else "",
                         n(m["ub_lean"]), n(m["shadow_ub_native"]) if mode == "shadow" else "",
                         n(m["shadow_events_uncompared"]) if mode == "shadow" else "",
                         f"{m['seconds']:,.0f}"])
    L += ["Served replies by effect, allowances and diagnostics (clock allowance: an s_memtime or "
          "s_memrealtime result native sampled later than the request's clock, docs/ffi.md "
          "\"Allowances\"):", "",
          table(["suite", "mode", "memory", "events", "DPP", "SDWA", "with allowance",
                 "allowed-only calls", "clock allowance", "UB (Lean)", "UB (native)",
                 "events uncompared", "seconds"], rows), ""]
    st = doc["static"]
    L += ["## Static coverage beside the dynamic counts", "",
          f"{n(st.get('classes_compared'))} of {n(st.get('classes'))} classes and "
          f"{n(st.get('paths_compared'))} of {n(st.get('paths'))} class/modifier paths "
          f"(`isa_status.json`) were compared at least once in shadow mode; "
          f"{n(st.get('classes_executed'))} classes executed.", ""]
    L += [table(["path", "paths", "compared"], [[p, n(v["paths"]), n(v["compared"])]
                                                for p, v in sorted(st.get("by_path", {}).items())]), ""]
    L += [table(["family", "classes", "executed", "compared", "paths", "paths compared"],
                [[f, n(v["classes"]), n(v["executed"]), n(v["compared"]), n(v["paths"]), n(v["paths_compared"])]
                 for f, v in sorted(st.get("by_family", {}).items())]), ""]
    if st.get("executed_not_compared"):
        L += ["Executed but never compared: " + ", ".join(f"`{c}`" for c in st["executed_not_compared"])
              + " (a class whose every shadow call is an approved fallback is outside the supported "
              "subset; see \"Done when\").", ""]
    L += ["## Unserved paths (fallback by form, mode and reason)", ""]
    if doc["unserved"]:
        L += [table(["suite", "mode", "class", "family", "reason", "calls (batch miss)", "detail",
                     "classification", "approved", "units"],
                    [[u["suite"], u["mode"], f"{u['class']} ({u['class_id']})", u["family"], u["reason"],
                      n(u["count"]) + (f" ({n(u.get('batch_miss', 0))})" if u["reason"] == "model_gap" else ""), (u["detail"] or "").replace("|", "\\|")[:160],
                      u.get("classification", ""), "yes" if u["approved"] else "no",
                      ", ".join(f"`{x}`" for x in u["units"][:2])]
                     for u in doc["unserved"][:MAX_LISTED]]), ""]
        notes = {}
        for u in doc["unserved"]:
            text = u.get("approval") or u.get("evidence")
            if text:
                notes.setdefault(text, set()).add(u["class"])
        if notes:
            L += ["Approvals and evidence:", ""]
            L += [f"- {', '.join(f'`{c}`' for c in sorted(cs))}: {text}" for text, cs in notes.items()]
            L += [""]
        L += ["Reproducers (`tools/campaign/triage.py repro`; the request is the Level B request "
              "the adapter built, docs/ffi.md, in hex; the full records are in the run outputs):", ""]
        done = set()
        for u in doc["unserved"]:
            r = u.get("repro")
            if not r or (u["suite"], u["class"]) in done:
                continue
            done.add((u["suite"], u["class"]))
            ex = r.get("example") or {}
            L += [f"- {u['suite']} `{r['unit']}`, {u['class']}: {n(r.get('captured'))} captured requests, "
                  f"{n(r.get('looked_at'))} replayed through Lean alone, kept {r['records']}: "
                  f"{r['lean_statuses']}; example words `{' '.join(ex.get('words', []))}`"
                  f" literal `{ex.get('literal')}`, Lean `{ex.get('lean')}`, request "
                  f"`{(ex.get('request') or '')[:96]}...` ({len(ex.get('request') or '') // 2} bytes"
                  f"{', truncated' if ex.get('request_truncated_from_hex_chars') else ''}); "
                  f"`{r['file']}`."]
        L += [""]
    else:
        L += ["None: every eligible callback was served.", ""]
    L += ["## Mismatches", ""]
    if doc["mismatches"]:
        L += [table(["suite", "unit", "class", "words", "what", "native vs Lean", "classification",
                     "semantic"],
                    [[m["suite"], f"`{m['unit']}`", f"{m['class']} ({m['class_id']})", f"`{hex_words(m['words'])}`",
                      m["what"], "; ".join(f"{d.get('loc')}: native {d.get('native')} lean {d.get('lean')}"
                                           for d in m["details"][:2]).replace("|", "\\|")[:200],
                      m["classification"], "yes" if m.get("semantic", True) else "no"]
                     for m in doc["mismatches"][:MAX_LISTED]]), ""]
        ev = {}
        for m in doc["mismatches"]:
            if m.get("evidence"):
                ev.setdefault(m["evidence"], set()).add(m["class"])
        L += [f"- {', '.join(f'`{c}`' for c in sorted(cs))}: {text}" for text, cs in ev.items()]
        L += ["", "Each mismatch's request and reply are in its shadow-log record (`campaign.json` "
              "`mismatches`; replay with `ffi_contract_test --replay`, docs/ffi.md).", ""]
    else:
        L += ["None.", ""]
    if doc["classification"]:
        L += ["## Callback classification violations", "",
              table(["suite", "mode", "unit", "class"],
                    [[c["suite"], c["mode"], c["unit"], c["class"]] for c in doc["classification"][:50]]), ""]
    fails = [(name, f) for name, sd in doc["suites"].items() for f in sd["failures"]]
    L += ["## Failing runs", ""]
    if fails:
        L += [table(["suite", "mode", "unit", "problems"],
                    [[name, f["mode"], f"`{f['unit']}`", "; ".join(f["problems"]).replace("|", "\\|")[:240]]
                     for name, f in fails[:MAX_LISTED]]), ""]
    else:
        L += ["None.", ""]
    L += ["## Counters the adapter does not report yet", ""]
    L += [f"- **{c['counter']}**: {c['why']}. Needs: {c['where']}." for c in doc["missing_counters"]]
    L += [""]
    return "\n".join(L)


# ------------------------------------------------------------------------------------------------

def verify(doc):
    bad = []
    if doc.get("schema") != SCHEMA:
        bad.append("schema")
    for name, sd in doc["suites"].items():
        for mode, m in sd["modes"].items():
            if mode == "native":
                continue
            fb = m["fallback"]
            parts = fb["guard"] + fb["not_covered"] + fb["model_gap"] + m["served"] + (
                fb["effect_unsupported"] if mode == "lean" else 0)
            if parts != m["calls"]:
                bad.append(f"{name} {mode}: callbacks {m['calls']} != served + fallbacks {parts}")
            if fb.get("batch_miss", 0) > fb["model_gap"]:
                bad.append(f"{name} {mode}: batch misses {fb['batch_miss']} > model gaps {fb['model_gap']}")
            if mode == "shadow" and m["served"] != m["shadow_compared"]:
                bad.append(f"{name} shadow: served {m['served']} != compared {m['shadow_compared']}")
            if m["passed"] + m.get("time_boxed", 0) > m["runs"]:
                bad.append(f"{name} {mode}: passed + time-boxed > runs")
    for c in doc["classes"]:
        for sname, modes in c["suites"].items():
            for mode, v in modes.items():
                parts = v["guard"] + v["not_covered"] + v["model_gap"] + v["served"] + (
                    v["effect_unsupported"] if mode == "lean" else 0)
                if parts != v["calls"]:
                    bad.append(f"class {c['class']} {sname} {mode}: partition")
    if doc["done_when"] != done_when(doc):
        bad.append("done_when does not follow from the counts")
    return bad


def ci_check(sub, known):
    """A subset run (scripts/ci_campaign.sh) against the committed campaign: every run passes,
    no mismatch, the callbacks partition, and every unserved path is one the committed campaign
    lists with the same classification."""
    bad = [f"{name} {f['mode']} {f['unit']}: {'; '.join(f['problems'])[:200]}"
           for name, sd in sub["suites"].items() for f in sd["failures"]]
    bad += [f"mismatch {m['suite']} {m['unit']} {m['class']} {m['what']}" for m in sub["mismatches"]]
    bad += [f"partition {c['suite']} {c['mode']} {c['unit']} {c['class']}" for c in sub["classification"]]
    bad += verify(sub)
    listed = {(u["suite"], u["mode"], u["class"], u["reason"], u["detail"]): u for u in known["unserved"]}
    for u in sub["unserved"]:
        k = (u["suite"], u["mode"], u["class"], u["reason"], u["detail"])
        if k not in listed:
            bad.append(f"new unserved path {k}")
        elif listed[k].get("classification") != u.get("classification"):
            bad.append(f"unserved path {k} classified {u.get('classification')}, committed "
                       f"{listed[k].get('classification')}")
    compared = sum(m.get("shadow_compared", 0) for sd in sub["suites"].values()
                   for mode, m in sd["modes"].items() if mode == "shadow")
    if not compared:
        bad.append("the subset compared nothing")
    return bad, compared


def dump(doc):
    return json.dumps(doc, indent=1, sort_keys=True) + "\n"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("build")
    p.add_argument("--out", default=os.environ.get("RJISA_CAMPAIGN_OUT", "~/rjisa-builds/campaign-p5"))
    p.add_argument("--json", default=os.path.join(ROOT, JSON))
    p.add_argument("--check", action="store_true")
    p = sub.add_parser("render")
    p.add_argument("--json", default=os.path.join(ROOT, JSON))
    p.add_argument("--md", default=os.path.join(ROOT, MD))
    p.add_argument("--check", action="store_true")
    p = sub.add_parser("verify")
    p.add_argument("--json", default=os.path.join(ROOT, JSON))
    p = sub.add_parser("gate")
    p.add_argument("--json", default=os.path.join(ROOT, JSON))
    p = sub.add_parser("ci")
    p.add_argument("subset", help="campaign.json of a subset run")
    p.add_argument("--json", default=os.path.join(ROOT, JSON))
    a = ap.parse_args()
    if a.cmd == "build":
        doc = build(os.path.abspath(os.path.expanduser(a.out)))
        text = dump(doc)
        if a.check:
            if open(a.json).read() != text:
                sys.exit(f"report: {a.json} differs from the runs in {a.out}")
            print(f"report: {a.json} matches the runs")
            return
        with open(a.json, "w") as f:
            f.write(text)
        print(f"report: wrote {a.json}")
    elif a.cmd == "render":
        doc = json.load(open(a.json))
        text = render(doc)
        if a.check:
            if not os.path.exists(a.md) or open(a.md).read() != text:
                sys.exit(f"report: {a.md} is stale (report.py render)")
            print(f"report: {a.md} is current")
            return
        with open(a.md, "w") as f:
            f.write(text)
        print(f"report: wrote {a.md}")
    elif a.cmd == "verify":
        doc = json.load(open(a.json))
        bad = verify(doc)
        for b in bad:
            print(f"report: {b}", file=sys.stderr)
        if bad:
            sys.exit(1)
        print(f"report: {a.json}: counts partition, done-when consistent")
    elif a.cmd == "ci":
        bad, compared = ci_check(json.load(open(a.subset)), json.load(open(a.json)))
        for b in bad:
            print(f"report: {b}", file=sys.stderr)
        if bad:
            sys.exit(1)
        print(f"report: subset passes ({compared:,} shadow comparisons, no mismatch, no new unserved path)")
    elif a.cmd == "gate":
        doc = json.load(open(a.json))
        failed = [k for k, v in doc["done_when"].items() if not v["met"]]
        for k in failed:
            print(f"report: done-when item not met: {k}: {json.dumps(doc['done_when'][k])[:400]}")
        sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
