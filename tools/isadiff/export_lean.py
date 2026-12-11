#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""export_lean.py: rj_isa_diff region pairs as Lean goals (docs/logic.md, "rj_isa_diff export").

rj_isa_diff (rocjitsu `tools/isa_diff`) writes, per compared function, `case.json` (the regions:
each side's words and PCs, and the region's contract) and `results.json` (the test result per
region). This tool turns one region pair into a Lean module that defines both regions from the
words, the contract's precondition and observation (`RjIsa.Logic.Export.Contract`), and states

    def goal : Prop := Equiv (WavePilot.machine cfg) contract.Pre contract.Obs rOld rNew

or refuses the region with a reason when the contract has a feature without a Lean counterpart
(the goal would otherwise be weaker than the contract, or not the contract at all).

Commands (run on nod, from the repository root; `--arch cdna5` before the command selects the
gfx1250 export, below):

    export CASE_DIR --module NAME [--region ID] [--source TEXT] [--out FILE]
        one region (default: the first region; --arch cdna5: rj_isa_diff's rule,
        `region_to_prove`) of CASE_DIR/case.json; prints the module or the refusal; --out writes
        the module.
    scan DIR... [--md FILE]
        every function of rj_isa_diff_pr outputs (DIR/summary.json): each region exported or
        refused, as a Markdown table.
    gen [--check]
        regenerate the modules listed in oracle/isadiff/manifest.json from the committed
        fixtures (RjIsa/Logic/Export/Gen/*.lean, the RjIsa/Logic/Export/Gen.lean index and the
        export block of RjIsa.lean's imports), check the fixtures' hashes and every listed
        refusal; --check compares byte for byte and writes nothing.
    add CASE_DIR --name DIR [--region ID] (--module NAME [--title T] | --refused PREFIX)
            [--provenance LINE]...
        copy CASE_DIR's case.json and results.json to oracle/isadiff/DIR and list them in the
        manifest, as a module to generate or as a refusal (its reason starts with PREFIX).
        Without --region the entry is for r0, or (--arch cdna5) has no `region`: the region
        rj_isa_diff's rule picks.

--arch cdna5 (default cdna4, the gfx950 export above, unchanged): gfx1250 wave32 contracts, the
vocabulary `RjIsa.Logic.Export.Cdna5` (RjIsa/Logic/Export/Cdna5/Basic.lean), goals over the
cdna5 issue machine (`Logic.Cdna5.machine`), the manifest oracle/isadiff/cdna5/manifest.json,
the modules RjIsa/Logic/Export/Cdna5/Gen/*.lean with the index RjIsa/Logic/Export/Cdna5/Gen.lean
and the export5 block of RjIsa.lean. The lane-undef contract fields are read too:
`vgpr_undef_inactive_old`/`_new` (inputs; the goal compares exactly) and `vgpr_keep_inactive`
(the `keep` clause, `KeepsInactive`). A gfx1250 region whose contract says `pending_effects`
DISJOINT (memory operations in flight at the entry) is exported when its structured pending
state (`pending_old`/`pending_new`) shows only known operations without destinations, each of a
mnemonic in `INFLIGHT_OPS`, and no region instruction waits on a counter; its goal states
`PreInflight` (RjIsa/Logic/Export/Cdna5/Inflight.lean) in place of `Pre` (docs/auto.md, "Memory
in flight at the entry"). A gfx1250 contract with `mode_unknown_old`/`_new` (MODE bits unknown
at the entry) is refused. A cdna5 manifest entry without `region` proves the region rj_isa_diff's
consumer rule picks (`region_to_prove`: the passing region, or the passing widened region of a
region that failed).
"""

import argparse
import hashlib
import json
import re
import sys
import textwrap
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = ROOT / "oracle/isadiff/manifest.json"
GEN_DIR = ROOT / "RjIsa/Logic/Export/Gen"
GEN_INDEX = ROOT / "RjIsa/Logic/Export/Gen.lean"
ROOT_MODULE = ROOT / "RjIsa.lean"
BLOCK_BEGIN = "-- export:begin (tools/isadiff/export_lean.py gen writes this block)"
BLOCK_END = "-- export:end"
FULL = 0xFFFFFFFF

# The gfx1250 (cdna5) export: its manifest, modules, index and RjIsa.lean block.
CDNA5 = {
    "manifest": ROOT / "oracle/isadiff/cdna5/manifest.json",
    "gen_dir": ROOT / "RjIsa/Logic/Export/Cdna5/Gen",
    "gen_index": ROOT / "RjIsa/Logic/Export/Cdna5/Gen.lean",
    "begin": "-- export5:begin (tools/isadiff/export_lean.py --arch cdna5 gen writes this block)",
    "end": "-- export5:end",
}


def layout(arch):
    """(manifest, module dir, index, RjIsa.lean block markers, module namespace) of `arch`."""
    if arch == "cdna5":
        return (CDNA5["manifest"], CDNA5["gen_dir"], CDNA5["gen_index"], CDNA5["begin"],
                CDNA5["end"], "RjIsa.Logic.Export.Cdna5.Gen")
    return MANIFEST, GEN_DIR, GEN_INDEX, BLOCK_BEGIN, BLOCK_END, "RjIsa.Logic.Export.Gen"

# Contract fields the exporter reads, and those it knows to carry no obligation of the goal
# (provenance and test bookkeeping). Any other field is refused: it may say something the goal
# does not.
CONTRACT_FIELDS = {
    "target", "wave", "arithmetic", "mapping", "entry_equal", "canary", "observable",
    "declared_writes_old", "declared_writes_new", "wide_reads", "constraints", "exit_mapping",
    "pending_effects", "composition", "frame_preserved", "status", "depends_on", "sources",
    "vgpr_count", "vgpr_entry_equal", "vgpr_observable", "vgpr_writes_old", "vgpr_writes_new",
    "vgpr_wide_reads", "mode_old", "mode_new", "downstream_changed", "downstream_reads",
    "vgpr_downstream_reads", "downstream_memory_reads", "vgpr_undef_old", "vgpr_undef_new",
    "exec_nonzero", "vgpr_active_lanes_only", "vgpr_exit_masks", "exit_masks", "undef_old",
    "undef_new", "vgpr_input_masks", "exits",
    # refused when present and set:
    "memory_reads", "memory_writes", "memory_dead_at_exit", "inline_asm", "entry_map",
    "exit_map",
}

# Contract fields the gfx1250 export reads besides CONTRACT_FIELDS (rj_isa_diff's lane-undef
# contracts): undefined inactive input lanes, and the VGPRs whose inactive lanes reach the caller.
CDNA5_FIELDS = {"vgpr_undef_inactive_old", "vgpr_undef_inactive_new", "vgpr_keep_inactive"}

# rj_isa_diff's structured pending state (gfx1250; reference.md "The contract", schema
# `pending_side`): per side, one object per wait counter with a nonzero bound, with the kinds,
# destinations (`dests` scalar, `vgpr_dests` VGPR/AGPR) and every operation that may still be
# outstanding on it. Present iff pending_effects is not NONE.
PENDING_SIDES = {"old": "pending_old", "new": "pending_new"}
PENDING_FIELDS = set(PENDING_SIDES.values())
PENDING_COUNTER_KEYS = {"counter", "count", "kinds", "dests", "vgpr_dests", "unknown_effects",
                        "ops_complete", "ops"}
PENDING_OP_KEYS = {"pc", "asm", "kind", "dests", "vgpr_dests", "unknown_effects"}

# The operations a region may be entered with in flight: those shown to write no register, to
# have no memory or counter effect the model tracks, and to raise no memory trap (docs/auto.md,
# "Memory in flight at the entry", with the Lean and rocjitsu file:line).
INFLIGHT_OPS = ("global_prefetch_b8", "flat_prefetch_b8")

# rj_isa_diff's MODE bits unknown at the region entry (present only when some bit is unknown).
MODE_UNKNOWN_FIELDS = {"mode_unknown_old", "mode_unknown_new"}

# The free-text pending state of older cases (rocjitsu tools/isa_diff/region_planner.cpp
# `check_pending`, DISJOINT branch, and `describe_pending`).
PENDING_TEXT = re.compile(
    r"memory operations are outstanding at the region entry, but none writes a location the "
    r"region reads or writes, so starting the isolated run with nothing pending matches the "
    r"region's view \(old:(?P<old>.*); new:(?P<new>.*)\)")
PENDING_SIDE = re.compile(r"(?P<cnt>(?: [a-z_]+<=\d+)+), destinations \{(?P<dst>[^{}]*)\}"
                          r"(?:, e\.g\. issued at 0x[0-9a-f]+)?")

# The note of an exported goal with memory in flight at the entry.
INFLIGHT_NOTE = (
    "Memory in flight at the entry (pending_effects DISJOINT; old: {old}; new: {new}; no "
    "destinations, no unknown effects): the precondition is `PreInflight`, `Pre` without "
    "`idle`, so the wait counters are arbitrary. Assumed of the in-flight operations (docs/auto.md, "
    "\"Memory in flight at the entry\"): none raises a memory trap (`noMemTrap` stays), and "
    "completing one writes no register (no destination) and no memory the region reads (the "
    "contract has no memory reads or writes in the region), so it only releases counters, on "
    "which no region instruction waits.")

# frame_preserved entries -> RjIsa.Logic.Export.FrameItem
FRAME_ITEMS = {
    "status_except_scc": ".statusExceptScc",
    "mode": ".mode",
    "trapsts": ".trapstsExceptExcp",
    "ttmp[0:15]": ".ttmp",
    "scratch_base": ".scratch",
    "wait_counters": ".wait",
    "in_trap_handler": ".inTrapHandler",
    "wave_state": ".run",
    "sleep_cycles": ".sleepCycles",
}

# SGPRs per target (rj_isa_diff Target::sgprs()); the exporter accepts gfx950 (cdna4) and
# gfx1250 (--arch cdna5).
TARGET_SGPRS = {"gfx950": 102, "gfx1250": 106}

SCALAR_CELLS = {
    "exec_lo": ".execLo", "exec_hi": ".execHi", "vcc_lo": ".vccLo", "vcc_hi": ".vccHi",
    "m0": ".m0",
}


class Refused(Exception):
    """The region has a contract feature without a Lean counterpart."""


def pending_side(lst, f):
    """The text of one side's structured pending state `lst` (field `f`): its counters, kinds and
    operations; Refused naming the field that fails the in-flight rule (every counter and every
    operation without destinations, without unknown effects, every operation known and in
    `INFLIGHT_OPS`)."""
    if not isinstance(lst, list):
        raise Refused(f"pending effects DISJOINT: {f} is not a list")
    cnts, kinds, ops = [], [], []
    for i, p in enumerate(lst):
        w = f"{f}[{i}]"
        if not isinstance(p, dict) or set(p) != PENDING_COUNTER_KEYS:
            raise Refused(f"pending effects DISJOINT: {w} has fields "
                          f"{sorted(p) if isinstance(p, dict) else p!r}, not the schema's")
        items = [(w, p)]
        if not isinstance(p["ops"], list) or not p["ops"]:
            raise Refused(f"pending effects DISJOINT: {w}.ops is empty")
        for j, op in enumerate(p["ops"]):
            if not isinstance(op, dict) or set(op) != PENDING_OP_KEYS:
                raise Refused(f"pending effects DISJOINT: {w}.ops[{j}] has fields "
                              f"{sorted(op) if isinstance(op, dict) else op!r}, not the schema's")
            items.append((f"{w}.ops[{j}]", op))
        for where, x in items:
            for k in ("dests", "vgpr_dests"):
                if x[k] != "":
                    raise Refused(f"pending effects DISJOINT: {where}.{k} = {x[k]!r}: an in-flight "
                                  "memory operation writes registers")
            if x["unknown_effects"] is not False:
                raise Refused(f"pending effects DISJOINT: {where}.unknown_effects = "
                              f"{x['unknown_effects']!r}: an in-flight operation's effects are "
                              "unknown")
        if p["ops_complete"] is not True:
            raise Refused(f"pending effects DISJOINT: {w}.ops_complete = {p['ops_complete']!r}: "
                          "not every in-flight operation is known")
        for j, op in enumerate(p["ops"]):
            mn = (str(op["asm"]).split() or [""])[0]
            if mn not in INFLIGHT_OPS:
                raise Refused(f"pending effects DISJOINT: {w}.ops[{j}] is {mn!r}: an operation "
                              "in flight at the entry is taken only when it writes no register, "
                              "has no tracked effect and raises no memory trap, shown for "
                              f"{', '.join(INFLIGHT_OPS)} (docs/auto.md)")
            op_text = f"{op['asm']} at {op['pc']}"
            if op_text not in ops:
                ops.append(op_text)
        cnts.append(f"{p['counter']}<={p['count']}")
        kinds += [k for k in p["kinds"] if k not in kinds]
    if not lst:
        return "nothing"
    return f"{' '.join(cnts)} ({', '.join(kinds)}: {'; '.join(ops)})"


def pending_inflight(c):
    """The text of the pending state per side ({"old": text, "new": text}) of a gfx1250 contract
    with pending_effects DISJOINT whose in-flight operations pass the in-flight rule
    (`pending_side`), or Refused."""
    have = PENDING_FIELDS & set(c)
    if have:
        if have != PENDING_FIELDS:
            raise Refused(f"pending effects DISJOINT: {', '.join(sorted(PENDING_FIELDS - have))} "
                          "missing")
        out = {side: pending_side(c[f], f) for side, f in PENDING_SIDES.items()}
        if out["old"] == out["new"] == "nothing":
            raise Refused("pending effects DISJOINT, but pending_old and pending_new are empty")
        return out
    # Older cases: the free text of the pending-effects analysis. It lists the in-flight
    # operations' SGPR and special-register destinations only (`describe_pending` prints
    # `all_dests()`, never `all_vdests()`), so it cannot show that none has a VGPR destination.
    texts = [s.get("what", "") for s in c.get("sources", [])
             if s.get("source") == "pending_effects_analysis"]
    m = PENDING_TEXT.fullmatch(texts[0]) if len(texts) == 1 else None
    sides = {s: m and PENDING_SIDE.fullmatch(m.group(s)) for s in ("old", "new")}
    if not all(sides.values()):
        raise Refused("pending effects DISJOINT: no structured pending state, and the "
                      "pending_effects_analysis text is not the expected one")
    for side, sm in sides.items():
        if sm.group("dst"):
            raise Refused(f"pending effects DISJOINT: in-flight memory operations write "
                          f"{{{sm.group('dst')}}} ({side}); only operations without "
                          "destinations are exported")
    raise Refused("pending effects DISJOINT: no structured pending state; the free-text pending "
                  "state lists no VGPR destinations (rocjitsu tools/isa_diff/region_planner.cpp:"
                  "166-175 prints all_dests(), never all_vdests()), so it does not show that "
                  "the in-flight operations write no register")


def locs(text):
    return [x for x in (text or "").split(",") if x]


def cell(loc):
    """A contract location (not scc) as a Lean `Cell`."""
    m = re.fullmatch(r"s(\d+)", loc)
    if m:
        return f"(.sgpr {int(m.group(1))})"
    if loc in SCALAR_CELLS:
        return SCALAR_CELLS[loc]
    raise Refused(f"location {loc!r} has no Lean cell")


def key(loc):
    return ".scc" if loc == "scc" else f"(.cell {cell(loc)})"


def vgpr(name):
    m = re.fullmatch(r"v(\d+)", name)
    if not m:
        raise Refused(f"register {name!r}: AGPRs are not mapped to the unified VGPR block "
                      "(the accumulation offset is not part of the contract)")
    return int(m.group(1))


def hex32(text):
    v = int(text, 16)
    if not 0 <= v <= FULL:
        raise Refused(f"value {text} is not 32-bit")
    return v


def bv32(v):
    return f"0x{v:08X}#32"


def region_result(results, rid):
    for r in (results or {}).get("regions", []):
        if r.get("region") == rid:
            return r
    return None


def all_regions(case):
    regs = list(case.get("regions", []))
    wf = case.get("whole_function")
    if isinstance(wf, dict) and wf.get("id"):
        regs.append(wf)
    return regs


def side_code(region, side):
    s = region.get(side) or {}
    insts = s.get("insts", [])
    words, lines = [], []
    pc0 = None
    pc = None
    for i in insts:
        if not i.get("words"):
            raise Refused(f"{side} has a comment-only inline-asm block at {i.get('pc')}: a def "
                          "block writes per-case values the Lean machine has no input for")
        p = int(i["pc"], 16)
        if pc0 is None:
            pc0 = pc = p
        if p != pc:
            raise Refused(f"{side} is not one contiguous PC range ({i['pc']} after "
                          f"{pc:#x})")
        ws = [int(w, 16) for w in i["words"]]
        words += ws
        lines.append((i["pc"], " ".join(f"{w:08x}" for w in ws), i.get("asm", "")))
        pc += 4 * len(ws)
    if pc0 is None:
        pc0 = 0
    return pc0, words, lines


def region_to_prove(case, results):
    """The region of a case to prove when a manifest entry names none: rj_isa_diff's consumer
    rule (reference.md "Widened regions"). Of `regions` (the widened ones aside), each region whose
    result is NO_MISMATCH_FOUND, or for a LOCAL_MISMATCH region with `widened_by`, that widened
    region. Exactly one must result, else Refused."""
    regs = case.get("regions", [])
    ids = {r.get("id"): r for r in regs}
    picks = []
    for r in regs:
        if r.get("widens"):
            continue
        ts = (region_result(results, r.get("id")) or {}).get("test_status")
        if ts == "NO_MISMATCH_FOUND":
            picks.append(r.get("id"))
        elif ts == "LOCAL_MISMATCH" and r.get("widened_by"):
            if ids.get(r["widened_by"], {}).get("widens") != r.get("id"):
                raise Refused(f"region {r.get('id')}: widened_by {r['widened_by']!r} is not a "
                              "region that widens it")
            picks.append(r["widened_by"])
    if len(picks) != 1:
        raise Refused(f"{len(picks)} regions to prove by rj_isa_diff's rule "
                      f"({', '.join(picks) or 'none'}): the manifest entry must name one")
    return picks[0]


def entry_region(e, case, results, arch="cdna5"):
    """The region of a manifest entry: its `region`, or (cdna5) `region_to_prove`."""
    if "region" in e or arch != "cdna5":
        return e["region"]
    return region_to_prove(case, results)


def plan(case, results, rid, arch="cdna4"):
    """The goal data of region `rid` (gfx950, or gfx1250 for `arch` cdna5), or Refused."""
    regs = {r.get("id"): r for r in all_regions(case)}
    if rid not in regs:
        raise Refused(f"no region {rid!r}")
    reg = regs[rid]
    rc = reg.get("contract") or {}
    mu = [f"{f} {rc[f]}" for f in ("mode_unknown_old", "mode_unknown_new") if f in rc]
    if arch == "cdna5" and mu:
        raise Refused(f"MODE at the region entry not fully known ({'; '.join(mu)}): the goal "
                      "needs the entry MODE")
    if reg.get("status") != "READY":
        raise Refused(f"region status {reg.get('status')}: {reg.get('reason', '')}".rstrip(": "))
    if reg.get("synthetic"):
        raise Refused("synthetic region (an injected or mutated side)")
    c = reg.get("contract") or {}
    unknown = sorted(set(c) - CONTRACT_FIELDS -
                     (CDNA5_FIELDS | PENDING_FIELDS | MODE_UNKNOWN_FIELDS if arch == "cdna5"
                      else set()))
    if unknown:
        raise Refused(f"contract fields the exporter does not know: {', '.join(unknown)}")
    if c.get("status") == "UNRESOLVED":
        raise Refused("contract UNRESOLVED")
    if arch == "cdna5":
        if c.get("target") != "gfx1250":
            raise Refused(f"target {c.get('target')}: the cdna5 export is gfx1250 only")
        if c.get("wave") != "wave32":
            raise Refused(f"{c.get('wave')}: the exported configuration is gfx1250 wave32")
    elif c.get("target") != "gfx950":
        raise Refused(f"target {c.get('target')}: the Lean instruction table is CDNA4 "
                      "(gfx950) only")
    elif c.get("wave") != "wave64":
        raise Refused(f"{c.get('wave')}: the exported configuration is gfx950 wave64")
    if c.get("arithmetic") != "default":
        raise Refused(f"arithmetic {c.get('arithmetic')}")
    if c.get("mapping") != "identity_at_common_cutpoint" or "entry_map" in c or "exit_map" in c:
        raise Refused("register map between the sides: Equiv observes one location set for "
                      "both sides")
    if c.get("mode_old") != c.get("mode_new"):
        raise Refused(f"entry MODE differs ({c.get('mode_old')} vs {c.get('mode_new')}): "
                      "Equiv runs both sides from one state")
    inflight = None
    if arch == "cdna5" and c.get("pending_effects") == "DISJOINT":
        inflight = pending_inflight(c)
    elif c.get("pending_effects") != "NONE":
        raise Refused(f"pending effects {c.get('pending_effects')}: memory in flight at the "
                      "entry")
    elif PENDING_FIELDS & set(c):
        raise Refused("pending effects NONE, but the contract has pending_old/pending_new")
    mem = [f for f in ("memory_reads", "memory_writes", "memory_dead_at_exit") if c.get(f)]
    if mem:
        raise Refused(f"memory in the region ({', '.join(mem)}): the contract's input domain "
                      "excludes inputs on which old faults and compares stored bytes over the "
                      "accessed addresses; the JSON gives neither the address set nor the "
                      "memory window, so no Lean precondition states it")
    if c.get("inline_asm"):
        raise Refused("inline-asm def blocks: per-case values written inside the region")
    exits = c.get("exits") or []
    if len(exits) > 1 or any(int(e.get("old_pc", "0"), 16) or int(e.get("new_pc", "0"), 16)
                             for e in exits):
        raise Refused(f"control flow: {len(exits)} exit pair(s) with branch targets; the "
                      "paired-exit observation is not exported yet")
    if exits:
        e = exits[0]
        if (e.get("observable", "") != c.get("observable", "")
                or e.get("vgpr_observable", "") != c.get("vgpr_observable", "")
                or e.get("vgpr_active_lanes_only", "") != c.get("vgpr_active_lanes_only", "")):
            raise Refused("the fall-through exit's live-outs differ from the region's")
    old_pc, old_words, old_lines = side_code(reg, "old")
    new_pc, new_words, new_lines = side_code(reg, "new")
    if inflight:
        for side, lines in (("old", old_lines), ("new", new_lines)):
            for p, _, asm in lines:
                mn = (asm.split() or [""])[0]
                if mn.startswith("s_wait"):
                    raise Refused(f"pending effects DISJOINT: {side} waits on a counter at {p} "
                                  f"({mn}); the goal does not model the in-flight operations' "
                                  "completion")

    res = region_result(results, rid)
    if res is None:
        raise Refused("no test result for the region (rj_isa_diff test did not run it), so "
                      "whether the exact goal or a don't-care relaxation is meant is unknown")
    widening = None
    if reg.get("widens"):
        base, wd = reg["widens"], reg.get("widening") or {}
        if (regs.get(base, {}).get("widened_by") != rid or res.get("widens") != base
                or wd.get("test_status") != "NO_MISMATCH_FOUND"):
            raise Refused(f"widened region of {base}: its base's widened_by, its result's widens "
                          "or its widening.test_status do not agree")
        widening = (f"Region `{rid}` is rj_isa_diff's widened region of `{base}`: `{base}` "
                    f"{wd.get('region_test_status')}"
                    + (f" ({wd['region_first_mismatch']})" if wd.get("region_first_mismatch")
                       else "")
                    + f", this region {wd.get('test_status')} on {wd.get('valid_pairs')} valid "
                    f"pair(s) (seed {wd.get('seed')}, {wd.get('cases')} cases); choice: "
                    f"{wd.get('choice')}.")
    if res.get("test_status") != "NO_MISMATCH_FOUND":
        raise Refused(f"test status {res.get('test_status')}: no goal for a region the tester "
                      "did not pass")
    counts = res.get("counts", {})
    if counts.get("nan_tolerated", 0):
        raise Refused(f"{counts['nan_tolerated']} case(s) equal only as NaNs of one format: the "
                      "loose NaN observation needs each output's FP format (FpTag), which "
                      "the JSON does not carry")
    if counts.get("dont_care_masked", 0):
        raise Refused(f"{counts['dont_care_masked']} case(s) equal only under the undefined-"
                      "input don't-care mask: a refinement over refills of undefined inputs, "
                      "which an observation of the exit state cannot state")

    cons = []
    for k in c.get("constraints", []):
        x = key(k["loc"])
        extra = set(k) - {"loc", "known_zero", "known_one", "umin", "umax", "equal_to", "source"}
        if extra:
            raise Refused(f"constraint fields {sorted(extra)}")
        if "known_zero" in k or "known_one" in k:
            z = hex32(k.get("known_zero", "0x0"))
            o = hex32(k.get("known_one", "0x0"))
            cons.append(f".bits {x} {bv32(z)} {bv32(o)}")
        if "umin" in k or "umax" in k:
            lo = hex32(k.get("umin", "0x0"))
            hi = hex32(k.get("umax", "0xffffffff"))
            cons.append(f".range {x} {bv32(lo)} {bv32(hi)}")
        if "equal_to" in k:
            cons.append(f".eq {x} {key(k['equal_to'])}")
        if not ({"known_zero", "known_one", "umin", "umax", "equal_to"} & set(k)):
            raise Refused(f"constraint on {k['loc']} without a relation")
    in_masks = [(vgpr(r), hex32(m)) for r, m in sorted((c.get("vgpr_input_masks") or {}).items(),
                                                       key=lambda p: vgpr(p[0]))]

    exit_masks = {l: hex32(m) for l, m in (c.get("exit_masks") or {}).items()}
    vexit_masks = {vgpr(r): hex32(m) for r, m in (c.get("vgpr_exit_masks") or {}).items()}
    items = []
    for l in locs(c.get("observable")):
        m = exit_masks.pop(l, FULL)
        if m == FULL and l != "scc":
            items.append(f".cell {cell(l)}")
        else:
            items.append(f".key {key(l)} {bv32(m)}")
    if exit_masks:
        raise Refused(f"exit masks on unobserved locations {sorted(exit_masks)}")
    active = {vgpr(r) for r in locs(c.get("vgpr_active_lanes_only"))}
    vobs = [vgpr(r) for r in locs(c.get("vgpr_observable"))]
    if not active <= set(vobs):
        raise Refused("vgpr_active_lanes_only names unobserved VGPRs")
    for r in vobs:
        items.append(f".lanes {r} {bv32(vexit_masks.pop(r, FULL))} "
                     f"{'true' if r in active else 'false'}")
    if vexit_masks:
        raise Refused(f"VGPR exit masks on unobserved VGPRs {sorted(vexit_masks)}")
    # Canaries: an independent value per side, except the SGPRs the target does not have, which
    # rj_isa_diff zeroes on both sides (differential.cpp build_initial_states).
    canary = []
    for l in locs(c.get("canary")):
        m = re.fullmatch(r"s(\d+)", l)
        if m and int(m.group(1)) >= TARGET_SGPRS[c["target"]]:
            continue
        canary.append(".scc" if l == "scc" else f".cell {cell(l)}")
    ventry = {vgpr(r) for r in locs(c.get("vgpr_entry_equal"))}
    vcanary = [r for r in range(int(c.get("vgpr_count", 0))) if r not in ventry]
    frame = []
    for f in c.get("frame_preserved", []):
        m = re.fullmatch(r"s(\d+)", f)
        if m:
            frame.append(f".sgpr {int(m.group(1))}")
        elif f in FRAME_ITEMS:
            frame.append(FRAME_ITEMS[f])
        else:
            raise Refused(f"frame item {f!r} has no Lean counterpart")
    notes = [widening] if widening else []
    if c.get("status") == "ASSUMED":
        notes.append("The contract is ASSUMED (it relies on upstream regions or an unchecked "
                     "single-entry assumption).")
    undef = [f"{n} {c[f]}" for f, n in (("undef_old", "old"), ("vgpr_undef_old", "old"),
                                        ("undef_new", "new"), ("vgpr_undef_new", "new"))
             if c.get(f)]
    if undef:
        notes.append("Undefined inputs (" + "; ".join(undef) + "): the goal compares every "
                     "live-out exactly. rj_isa_diff accepts any new value where old passes an "
                     f"undefined input through ({counts.get('undef_masked', 0)} case(s), "
                     "`undef_masked`) and no case needed its per-bit don't-care mask, so the "
                     "goal is at least as strong as the contract.")
    keep = []
    if arch == "cdna5":
        uil = [f"{n} {c[f]}" for f, n in (("vgpr_undef_inactive_old", "old"),
                                          ("vgpr_undef_inactive_new", "new")) if c.get(f)]
        if uil:
            notes.append("Undefined inactive input lanes (" + "; ".join(uil) + "): the goal "
                         "compares the observed lanes exactly whatever the inactive lanes hold "
                         f"({counts.get('undef_lane_masked', 0)} case(s) `undef_lane_masked`), "
                         "so it is at least as strong as the contract.")
        keep = [vgpr(r) for r in locs(c.get("vgpr_keep_inactive"))]
        if inflight:
            notes.append(INFLIGHT_NOTE.format(**inflight))
    return {
        "inflight": inflight,
        "region": rid,
        "old": (old_pc, old_words, old_lines),
        "new": (new_pc, new_words, new_lines),
        "mode": hex32(c["mode_old"]),
        "exec_nonzero": bool(c.get("exec_nonzero")),
        "constraints": cons,
        "in_masks": in_masks,
        "items": items,
        "canary": canary,
        "vcanary": vcanary,
        "frame": frame,
        "notes": notes,
        "status": c.get("status"),
        "valid": res.get("counts", {}).get("valid_pairs"),
        "target": c.get("target"),
        "wave": c.get("wave"),
        "keep": keep,
    }


def lean_list(xs, indent, width=100):
    """A Lean list literal, items packed into lines of at most `width` columns."""
    if not xs:
        return "[]"
    pad = " " * indent
    lines, line = [], pad
    for i, x in enumerate(xs):
        piece = x + ("," if i + 1 < len(xs) else "]")
        if line != pad and len(line) + 1 + len(piece) > width:
            lines.append(line)
            line = pad
        line += ("" if line == pad else " ") + piece
    lines.append(line)
    return "[\n" + "\n".join(lines)


def lean_words(ws, width=100):
    """An `Array (BitVec 32)` literal on the lines after `:=`, indented by 2."""
    if not ws:
        return " #[]"
    parts = [f"0x{w:08x}#32" for w in ws]
    out, line = [], "  #["
    for i, p in enumerate(parts):
        piece = p + ("," if i + 1 < len(parts) else "]")
        if not line.endswith("[") and len(line) + 1 + len(piece) > width:
            out.append(line)
            line = "    "
        line += ("" if line.endswith("[") or line == "    " else " ") + piece
    out.append(line)
    return "\n" + "\n".join(out)


def wrap(text, width=100):
    """Prose wrapped to `width` columns (code spans and paths are not split)."""
    return textwrap.wrap(text, width=width, break_long_words=False, break_on_hyphens=False)


def render(g, module, source, arch="cdna4"):
    if arch == "cdna5":
        return render5(g, module, source)
    ns = f"RjIsa.Logic.Export.Gen.{module}"
    doc = [f"# rj_isa_diff export: {source['title']}", ""]
    doc += wrap(f"Generated by `tools/isadiff/export_lean.py` from `{source['case']}` (region "
                f"`{g['region']}`); do not edit.")
    for line in source.get("provenance", []):
        doc += [""] + wrap(line)
    doc += [""] + wrap(f"Contract {g['status']}, target {g['target']} wave64; rj_isa_diff test: "
                       f"NO_MISMATCH_FOUND on {g['valid']} valid case(s).") + [""]
    for side in ("old", "new"):
        pc, _, lines = g[side]
        doc.append(f"{side} (from 0x{pc:x}):")
        doc.append("")
        if not lines:
            doc.append("    (empty)")
        for p, ws, asm in lines:
            doc.append(f"    {p}  {ws:<18} {asm}")
        doc.append("")
    for n in g["notes"]:
        doc += wrap(n) + [""]
    while doc and doc[-1] == "":
        doc.pop()
    body = "\n".join(doc)
    (old_pc, old_words, _), (new_pc, new_words, _) = g["old"], g["new"]
    con = (f"  mode := {bv32(g['mode'])}\n"
           f"  execNonzero := {'true' if g['exec_nonzero'] else 'false'}\n")
    if g["constraints"]:
        con += f"  constraints := {lean_list(g['constraints'], 4)}\n"
    if g["in_masks"]:
        con += "  inputMasks := [" + ", ".join(f"({r}, {bv32(m)})" for r, m in g["in_masks"]) + "]\n"
    con += f"  liveOut := {lean_list(g['items'], 4)}"
    if g["canary"]:
        con += f"\n  canary := {lean_list(g['canary'], 4)}"
    if g["vcanary"]:
        con += "\n  vgprCanary := [" + ", ".join(str(r) for r in g["vcanary"]) + "]"
    return f"""-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export

/-!
{body}
-/

namespace {ns}

open RjIsa RjIsa.Logic RjIsa.Logic.Export

/-- The old side's words. -/
def oldCode : Array (BitVec 32) :={lean_words(old_words)}

/-- The new side's words. -/
def newCode : Array (BitVec 32) :={lean_words(new_words)}

/-- The old region's first PC. -/
def oldBase : BitVec 64 := 0x{old_pc:x}#64

/-- The new region's first PC. -/
def newBase : BitVec 64 := 0x{new_pc:x}#64

/-- The region's contract. -/
def contract : Contract where
{con}

/-- The old region: entered at `oldBase`, left at its end. -/
def rOld : Region (Array (BitVec 32)) (WaveState cfg) (BitVec 64) :=
  Wave.Region.ofRange oldBase oldCode contract.Pre

/-- The new region. -/
def rNew : Region (Array (BitVec 32)) (WaveState cfg) (BitVec 64) :=
  Wave.Region.ofRange newBase newCode contract.Pre

/-- The contract's `frame_preserved`. -/
def frameItems : List FrameItem := {lean_list(g['frame'], 4)}

/-- **The exported goal.** From every state satisfying the contract's precondition both regions
reach their exit, and the exit states permit the same live-out observations. -/
def goal : Prop := Equiv (WavePilot.machine cfg) contract.Pre contract.Obs rOld rNew

/-- The rest of the contract's entry relation: the old side's observation does not depend on
the canaries (`relational`). -/
def inputs : Prop := InputsOnly (WavePilot.machine cfg) contract rOld

/-- The contract's frame clause: each side keeps `frameItems`. -/
def frame : Prop :=
  Preserves (WavePilot.machine cfg) contract.Pre frameItems rOld ∧
    Preserves (WavePilot.machine cfg) contract.Pre frameItems rNew

/-- The whole contract. -/
def full : Prop := goal ∧ inputs ∧ frame

end {ns}
"""


def render5(g, module, source):
    """The gfx1250 module: the vocabulary of RjIsa.Logic.Export.Cdna5 over the cdna5 issue
    machine, with the `keep` clause."""
    ns = f"RjIsa.Logic.Export.Cdna5.Gen.{module}"
    doc = [f"# rj_isa_diff export: {source['title']}", ""]
    doc += wrap(f"Generated by `tools/isadiff/export_lean.py --arch cdna5` from `{source['case']}` "
                f"(region `{g['region']}`); do not edit.")
    for line in source.get("provenance", []):
        doc += [""] + wrap(line)
    doc += [""] + wrap(f"Contract {g['status']}, target {g['target']} {g['wave']}; rj_isa_diff "
                       f"test: NO_MISMATCH_FOUND on {g['valid']} valid case(s).") + [""]
    for side in ("old", "new"):
        pc, _, lines = g[side]
        doc.append(f"{side} (from 0x{pc:x}):")
        doc.append("")
        if not lines:
            doc.append("    (empty)")
        for p, ws, asm in lines:
            doc.append(f"    {p}  {ws:<18} {asm}")
        doc.append("")
    for n in g["notes"]:
        doc += wrap(n) + [""]
    while doc and doc[-1] == "":
        doc.pop()
    body = "\n".join(doc)
    (old_pc, old_words, _), (new_pc, new_words, _) = g["old"], g["new"]
    con = (f"  mode := {bv32(g['mode'])}\n"
           f"  execNonzero := {'true' if g['exec_nonzero'] else 'false'}\n")
    if g["constraints"]:
        con += f"  constraints := {lean_list(g['constraints'], 4)}\n"
    if g["in_masks"]:
        con += "  inputMasks := [" + ", ".join(f"({r}, {bv32(m)})" for r, m in g["in_masks"]) + "]\n"
    con += f"  liveOut := {lean_list(g['items'], 4)}"
    if g["canary"]:
        con += f"\n  canary := {lean_list(g['canary'], 4)}"
    if g["vcanary"]:
        con += "\n  vgprCanary := [" + ", ".join(str(r) for r in g["vcanary"]) + "]"
    keep = "[" + ", ".join(str(r) for r in g["keep"]) + "]"
    # Memory in flight at the entry: the goal over `PreInflight` (any wait counters).
    fl = bool(g.get("inflight"))
    imp = "Inflight" if fl else "Basic"
    pre = "(PreInflight contract)" if fl else "(Pre contract)"
    inputs = "InputsOnlyInflight" if fl else "InputsOnly"
    gdoc = ("From every state satisfying the contract's precondition with\n"
            "memory in flight (`PreInflight`: any wait counters) both regions reach their exit, "
            "and\nthe exit states permit the same live-out observations." if fl else
            "From every state satisfying the contract's precondition both regions\n"
            "reach their exit, and the exit states permit the same live-out observations.")
    return f"""-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.{imp}

/-!
{body}
-/

namespace {ns}

open RjIsa RjIsa.Logic RjIsa.Logic.Export.Cdna5
open RjIsa.Logic.Export (Contract FrameItem)

/-- The old side's words. -/
def oldCode : Array (BitVec 32) :={lean_words(old_words)}

/-- The new side's words. -/
def newCode : Array (BitVec 32) :={lean_words(new_words)}

/-- The old region's first PC. -/
def oldBase : BitVec 64 := 0x{old_pc:x}#64

/-- The new region's first PC. -/
def newBase : BitVec 64 := 0x{new_pc:x}#64

/-- The region's contract. -/
def contract : Contract where
{con}

/-- The old region: entered at `oldBase`, left at its end. -/
def rOld : Region (Array (BitVec 32)) (WaveState cfg) (BitVec 64) :=
  Wave.Region.ofRange oldBase oldCode {pre}

/-- The new region. -/
def rNew : Region (Array (BitVec 32)) (WaveState cfg) (BitVec 64) :=
  Wave.Region.ofRange newBase newCode {pre}

/-- The contract's `frame_preserved`. -/
def frameItems : List FrameItem := {lean_list(g['frame'], 4)}

/-- The contract's `vgpr_keep_inactive`. -/
def keepInactive : List Nat := {keep}

/-- **The exported goal.** {gdoc} -/
def goal : Prop := Equiv machine {pre} (Obs contract) rOld rNew

/-- The rest of the contract's entry relation: the old side's observation does not depend on
the canaries (`relational`). -/
def inputs : Prop := {inputs} machine contract rOld

/-- The contract's frame clause: each side keeps `frameItems`. -/
def frame : Prop :=
  Preserves machine {pre} frameItems rOld ∧
    Preserves machine {pre} frameItems rNew

/-- The contract's keep-inactive clause: off the entry EXEC, new's exit agrees with old's on
`keepInactive`. -/
def keep : Prop := KeepsInactive machine {pre} keepInactive rOld rNew

/-- The whole contract. -/
def full : Prop := goal ∧ inputs ∧ frame ∧ keep

end {ns}
"""


def load(case_dir):
    d = Path(case_dir)
    case = json.loads((d / "case.json").read_text())
    rp = d / "results.json"
    results = json.loads(rp.read_text()) if rp.exists() else None
    return case, results


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def cmd_export(a):
    case, results = load(a.case_dir)
    try:
        rid = a.region or (region_to_prove(case, results) if a.arch == "cdna5" else
                           all_regions(case)[0]["id"] if all_regions(case) else "r0")
        g = plan(case, results, rid, a.arch)
    except Refused as e:
        print(f"refused: {e}")
        return 1
    text = render(g, a.module, {"title": a.source or a.module, "case": a.case_dir,
                                "provenance": []}, a.arch)
    if a.out:
        Path(a.out).write_text(text)
    else:
        sys.stdout.write(text)
    return 0


def cmd_scan(a):
    rows = []
    for root in a.dirs:
        summ = json.loads((Path(root) / "summary.json").read_text())
        for f in summ.get("functions", []):
            cdir = Path(f["dir"]) / "case"
            name = f"{Path(f['file']).name} {f['function']} ({f['target']})"
            if not (cdir / "case.json").exists():
                rows.append((root, name, "-", "refused", f"no case.json ({f.get('status')})"))
                continue
            case, results = load(cdir)
            for reg in all_regions(case):
                try:
                    g = plan(case, results, reg["id"], a.arch)
                    rows.append((root, name, reg["id"], "exported",
                                 f"{len(g['old'][1])}/{len(g['new'][1])} words"
                                 + (" (memory in flight: PreInflight)" if g["inflight"] else "")))
                except Refused as e:
                    rows.append((root, name, reg["id"], "refused", str(e)))
    out = ["| run | function | region | export | detail |", "|---|---|---|---|---|"]
    for r in rows:
        out.append("| " + " | ".join(str(x).replace("|", "\\|") for x in r) + " |")
    n_exp = sum(1 for r in rows if r[3] == "exported")
    out.append("")
    out.append(f"{n_exp} exported, {len(rows) - n_exp} refused")
    tally = {}
    for r in rows:
        if r[3] == "refused":
            why = r[4].split(":")[0]
            tally[why] = tally.get(why, 0) + 1
    if tally:
        out += ["", "| refusals | reason |", "|---|---|"]
        out += [f"| {n} | {w} |" for w, n in sorted(tally.items(), key=lambda p: (-p[1], p[0]))]
    text = "\n".join(out) + "\n"
    if a.md:
        Path(a.md).write_text(text)
    sys.stdout.write(text)
    return 0


def cmd_gen(a):
    manifest, gen_dir, gen_index, begin, end, gen_ns = layout(a.arch)
    man = json.loads(manifest.read_text())
    bad = []
    want = {}
    modules = []
    inflight = []
    for e in man["entries"]:
        cdir = ROOT / e["case"]
        case, results = load(cdir)
        for f in ("case.json", "results.json"):
            h = sha(cdir / f)
            if h != e["sha256"][f]:
                bad.append(f"{e['case']}/{f}: sha256 {h} is not the manifest's")
        rid = e.get("region", "(rule)")
        try:
            rid = entry_region(e, case, results, a.arch)
            g = plan(case, results, rid, a.arch)
            got = None
        except Refused as ex:
            g, got = None, str(ex)
        if "refused" in e:
            if got is None or not got.startswith(e["refused"]):
                bad.append(f"{e['case']} {rid}: expected refusal {e['refused']!r}, "
                           f"got {got or 'an exported goal'}")
            continue
        if got is not None:
            bad.append(f"{e['case']} {rid}: refused: {got}")
            continue
        src = {"title": e["title"], "case": e["case"] + "/case.json",
               "provenance": e.get("provenance", [])}
        want[gen_dir / f"{e['module']}.lean"] = render(g, e["module"], src, a.arch)
        modules.append(e["module"])
        if g.get("inflight"):
            inflight.append(e["module"])
    if a.arch == "cdna5":
        what = "gfx1250 rj_isa_diff goals (`tools/isadiff/export_lean.py --arch cdna5 gen`)"
    else:
        what = "rj_isa_diff goals (`tools/isadiff/export_lean.py gen`)"
    index = ("-- SPDX-License-Identifier: MIT\n"
             + "".join(f"import {gen_ns}.{m}\n" for m in sorted(modules))
             + f"\n/-! The exported {what}; do not edit. -/\n")
    want[gen_index] = index
    # RjIsa.lean imports every module (isalint and scripts/ci_logic.sh cover them through it).
    block = (f"{begin}\nimport {gen_ns}\n"
             + "".join(f"import {gen_ns}.{m}\n" for m in sorted(modules))
             + f"{end}\n")
    top = ROOT_MODULE.read_text()
    m = re.search(rf"^{re.escape(begin)}\n.*?^{re.escape(end)}\n", top, re.S | re.M)
    want[ROOT_MODULE] = (top[:m.start()] + block + top[m.end():] if m
                         else top + ("" if top.endswith("\n") else "\n") + block)
    stale = sorted(p for p in gen_dir.glob("*.lean") if p not in want)
    for p in stale:
        bad.append(f"{p.relative_to(ROOT)}: not in the manifest")
    for p, text in sorted(want.items()):
        if a.check:
            if not p.exists() or p.read_text() != text:
                bad.append(f"{p.relative_to(ROOT)}: differs from the regenerated module")
        else:
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text)
    for b in bad:
        print(b)
    n_ref = sum(1 for e in man["entries"] if "refused" in e)
    for m in inflight:
        print(f"{m}: memory in flight at the entry, goal over PreInflight (any wait counters)")
    print(f"{len(modules)} exported module(s), {n_ref} refusal(s) checked, {len(bad)} problem(s)")
    return 1 if bad else 0


def cmd_add(a):
    """Copy a case dir's JSON into oracle/isadiff/NAME and add (or replace) its manifest entry."""
    manifest = layout(a.arch)[0]
    src = Path(a.case_dir)
    dst = manifest.parent / a.name
    dst.mkdir(parents=True, exist_ok=True)
    hashes = {}
    for f in ("case.json", "results.json"):
        data = (src / f).read_bytes()
        (dst / f).write_bytes(data)
        hashes[f] = hashlib.sha256(data).hexdigest()
    man = json.loads(manifest.read_text()) if manifest.exists() else {"entries": []}
    e = {"case": str(dst.relative_to(ROOT)), "region": a.region or "r0", "sha256": hashes,
         "provenance": a.provenance or []}
    if a.region is None and a.arch == "cdna5":
        del e["region"]
    if a.refused:
        e["refused"] = a.refused
    else:
        e["module"], e["title"] = a.module, a.title or a.module
    man["entries"] = [x for x in man["entries"]
                      if (x["case"], x.get("region")) != (e["case"], e.get("region"))] + [e]
    manifest.parent.mkdir(parents=True, exist_ok=True)
    manifest.write_text(json.dumps(man, indent=1) + "\n")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--arch", choices=("cdna4", "cdna5"), default="cdna4")
    sub = ap.add_subparsers(dest="cmd", required=True)
    e = sub.add_parser("export")
    e.add_argument("case_dir")
    e.add_argument("--module", required=True)
    e.add_argument("--region")
    e.add_argument("--source")
    e.add_argument("--out")
    s = sub.add_parser("scan")
    s.add_argument("dirs", nargs="+")
    s.add_argument("--md")
    g = sub.add_parser("gen")
    g.add_argument("--check", action="store_true")
    d = sub.add_parser("add")
    d.add_argument("case_dir")
    d.add_argument("--name", required=True)
    d.add_argument("--region")
    d.add_argument("--module")
    d.add_argument("--title")
    d.add_argument("--refused")
    d.add_argument("--provenance", action="append")
    a = ap.parse_args(argv)
    if a.cmd == "add" and not (a.module or a.refused):
        ap.error("add needs --module or --refused")
    return {"export": cmd_export, "scan": cmd_scan, "gen": cmd_gen, "add": cmd_add}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
