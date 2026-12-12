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
state (`pending_old`/`pending_new`) shows only known operations without unknown effects, each
either without destinations and of a mnemonic in `INFLIGHT_OPS`, or a load of `INFLIGHT_LOADS`
(its destinations hold the loaded value at the entry), and, when a load is in flight, both sides
list the same operations in the same order (by asm; the PCs may differ). Its goal states
`PreInflight`
(RjIsa/Logic/Export/Cdna5/Inflight.lean) in place of `Pre` when nothing in flight writes a
register and no region instruction waits, else `PreWait` (RjIsa/Logic/Export/Cdna5/Wait.lean:
`PreInflight`, and the counters satisfy the targets `waits` of the regions' waits); docs/auto.md,
"Memory in flight at the entry". A region may wait on a counter (`s_wait_*`, `WAIT_FIELDS`; the
module lists the targets as `waits`): under `Pre` every counter is 0, which satisfies every
target. A gfx1250 contract with `mode_unknown_old`/`_new` (MODE bits unknown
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

# The loads a region may be entered with in flight, writing registers (`kind` "load"): the
# scalar and global loads, which the gfx1250 wave machine completes before the wave issues again
# (`issueRouted1`, RjIsa/Machine/Cdna5/Mem.lean:48-76: a completed access releases its tokens at
# its issue, :58-64; an unavailable one is kept with the wave in `vmRetry`, :54-57, until
# `retryStep`, :227-243, completes it, releases the tokens and resumes the wave, :237). So at the
# region entry the destinations hold the loaded value, an input of the goal (docs/auto.md,
# "Memory in flight at the entry").
INFLIGHT_LOADS = re.compile(r"s_load_b(32|64|96|128|256|512)|"
                            r"global_load_(b32|b64|b96|b128|u8|i8|u16|i16)")

# The gfx1250 waits (RjIsa/Glue/Cdna5/ScalarCtrl.lean `waitTarget`, `sWaitSopp`): mnemonic ->
# the target's fields read from SIMM16 as (field, shift, mask); the other fields keep
# `WaitTarget`'s defaults. `s_wait_idle` waits for every counter (`waitAll`); `s_wait_alu` and
# `s_wait_xcnt` have empty bodies (no target).
WAIT_FIELDS = {
    "s_wait_loadcnt": (("vmcnt", 0, 63),),
    "s_wait_storecnt": (("vscnt", 0, 63),),
    "s_wait_dscnt": (("dscnt", 0, 63),),
    "s_wait_kmcnt": (("kmcnt", 0, 31),),
    "s_wait_loadcnt_dscnt": (("vmcnt", 8, 63), ("dscnt", 0, 63)),
    "s_wait_storecnt_dscnt": (("vscnt", 8, 63), ("dscnt", 0, 63)),
    "s_wait_asynccnt": (("asynccnt", 0, 63),),
    "s_wait_tensorcnt": (("tensorcnt", 0, 63),),
}
WAIT_ALL = "s_wait_idle"
WAIT_EMPTY = ("s_wait_alu", "s_wait_xcnt")
WAIT_COUNTERS = ("vmcnt", "lgkmcnt", "expcnt", "vscnt", "dscnt", "kmcnt", "tensorcnt", "asynccnt",
                 "samplecnt", "bvhcnt")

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

# The note of an exported goal over `PreWait`: loads in flight at the entry, or waits with memory
# in flight.
INFLIGHT_WAIT_NOTE = (
    "Memory in flight at the entry (pending_effects DISJOINT; old: {old}; new: {new}; no unknown "
    "effects; {loads}): the precondition is `PreWait contract waits`, `PreInflight` (`Pre` "
    "without `idle`, so the wait counters are arbitrary) where the counters satisfy every target "
    "of the regions' waits ({targets}). Assumed of the in-flight operations (docs/auto.md, "
    "\"Memory in flight at the entry\"): they completed and released their counters before the "
    "wave issues the region, as on the gfx1250 wave machine, which completes the wave's own "
    "memory request before the wave issues again (`issueRouted1`, "
    "`RjIsa/Machine/Cdna5/Mem.lean:48-76`: a completed access releases its tokens at its issue, "
    "`:58-64`; an unavailable one is kept with the wave in `vmRetry`, `:54-57`, until "
    "`retryStep`, `:227-243`, completes it, releases the tokens and resumes the wave, `:237`). "
    "So a load's destinations hold the loaded value at the entry, an input of the goal like any "
    "other register; none raises a memory trap (`noMemTrap` stays), and none writes memory the "
    "region reads (the contract has no memory reads or writes in the region).")

# The note of an exported goal over `Pre` whose regions wait.
WAIT_NOTE = (
    "The regions wait on wait counters ({targets}): the issue installs the target and the wave "
    "goes on when the counters satisfy it (`WaitTarget.satisfied`), else it stalls. Under `Pre` "
    "every counter is 0 (`idle`), which satisfies every target, so each wait goes on at once; "
    "the goal assumes nothing more.")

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


# Memory in the region (gfx1250, `mem_plan`): the scalar loads and global stores of the machine-level
# memory goal (`MemGoal`, RjIsa/Logic/Export/Cdna5/Mem.lean); any other memory instruction is
# refused (`MEM_ANY`). A store's VGPR offset must be a constant a move of the region writes
# (`MOV_CONST`). When the two codes overlap the new one is placed `MEM_SHIFT` bytes higher: the
# machine holds both codes in one memory.
MEM_LOAD = re.compile(r"s_load_b(32|64|96|128)")
MEM_STORE = re.compile(r"global_store_b(32|64)")
MEM_ANY = re.compile(r"(s_load|s_buffer|s_store|s_atomic|s_prefetch|s_dcache|s_scratch|global_|"
                     r"flat_|buffer_|scratch_|ds_|image_|tensor_|cluster_)")
MOV_CONST = {"v_mov_b32", "v_mov_b32_e32", "v_mov_b32_e64", "v_dual_mov_b32"}
MEM_SHIFT = 0x10000

# The note of an exported memory goal.
MEM_NOTE = (
    "Memory in the region ({fields}; loads: {loads}; stores: {stores}): the goal is stated on "
    "the gfx1250 wave machine with memory (`MemGoal`, RjIsa/Logic/Export/Cdna5/Mem.lean; "
    "docs/auto.md, \"Memory in the region\"). Precondition (`MemPre`): the contract's `Pre` "
    "(every wait counter 0, so each wait of the regions goes on at once), nothing pending "
    "(`Idle`), both codes in memory on code lines (`Loaded`), the address space's script "
    "completing every access (`Scripted`), and every access of `accesses` (each side's loads and "
    "stores, as terms of the entry wave `s` and the entry bytes `M`) in bounds and on a data "
    "page, not a code page, of a run that allows it. Assumed beyond the contract: neither side "
    "faults (rj_isa_diff's input domain excludes only the inputs on which old faults). "
    "Observation (`MemObs`): the live-out cells and every byte of the data memory, at least the "
    "contract's comparison of the stored bytes; not the access log, the access index, the "
    "touched pages or the counters. The machine holds both codes in one memory: the new code is "
    "at {placed}; the regions read no PC. The module states the goal only: no `inputs`, `frame` "
    "or keep-inactive clause.{inflight}")

# The memory note's part for memory in flight at the entry (pending_effects DISJOINT).
MEM_INFLIGHT_NOTE = (
    " Memory in flight at the entry (pending_effects DISJOINT; old: {old}; new: {new}; loads "
    "with destinations: {loads}): assumed completed before the region issues, so the entry is "
    "idle with every wait counter 0 and the loaded registers hold their values (the same "
    "operations on both sides when a load is in flight), as the wave machine completes the "
    "wave's own request before it issues again (RjIsa/Machine/Cdna5/Mem.lean:48-76, "
    ":227-243).")


class Refused(Exception):
    """The region has a contract feature without a Lean counterpart."""


def pending_side(lst, f):
    """One side's structured pending state `lst` (field `f`): {"text": its counters, kinds and
    operations, "ops": the set of its operations' (pc, asm), "loads": its loads with
    destinations}; Refused naming the field that fails the in-flight rule (every counter and
    every operation without unknown effects, every operation known, each either without
    destinations and in `INFLIGHT_OPS` or a load of `INFLIGHT_LOADS`, and a counter's
    destinations written by its operations)."""
    if not isinstance(lst, list):
        raise Refused(f"pending effects DISJOINT: {f} is not a list")
    cnts, kinds, ops, keys, loads, seq = [], [], [], set(), [], []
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
            if x["unknown_effects"] is not False:
                raise Refused(f"pending effects DISJOINT: {where}.unknown_effects = "
                              f"{x['unknown_effects']!r}: an in-flight operation's effects are "
                              "unknown")
        if p["ops_complete"] is not True:
            raise Refused(f"pending effects DISJOINT: {w}.ops_complete = {p['ops_complete']!r}: "
                          "not every in-flight operation is known")
        written = set()
        for j, op in enumerate(p["ops"]):
            mn = (str(op["asm"]).split() or [""])[0]
            dests = locs(op["dests"]) + locs(op["vgpr_dests"])
            if dests:
                if op["kind"] != "load" or not INFLIGHT_LOADS.fullmatch(mn):
                    raise Refused(f"pending effects DISJOINT: {w}.ops[{j}] is {mn!r} (kind "
                                  f"{op['kind']!r}) writing {','.join(dests)}: an operation in "
                                  "flight at the entry that writes registers is taken only when "
                                  "it is a load the wave machine completes before the wave "
                                  f"issues again ({INFLIGHT_LOADS.pattern}; docs/auto.md)")
                written.update(dests)
            elif mn not in INFLIGHT_OPS:
                raise Refused(f"pending effects DISJOINT: {w}.ops[{j}] is {mn!r}: an operation "
                              "in flight at the entry is taken only when it writes no register, "
                              "has no tracked effect and raises no memory trap, shown for "
                              f"{', '.join(INFLIGHT_OPS)} (docs/auto.md)")
            op_text = f"{op['asm']} at {op['pc']}"
            if op_text not in ops:
                ops.append(op_text)
            if dests and op_text not in loads:
                loads.append(op_text)
            keys.add((op["pc"], op["asm"]))
        seq.append((p["counter"], tuple(str(op["asm"]) for op in p["ops"])))
        extra = [x for x in locs(p["dests"]) + locs(p["vgpr_dests"]) if x not in written]
        if extra:
            raise Refused(f"pending effects DISJOINT: {w} has destinations {','.join(extra)} "
                          "that none of its operations writes")
        cnts.append(f"{p['counter']}<={p['count']}")
        kinds += [k for k in p["kinds"] if k not in kinds]
    if not lst:
        return {"text": "nothing", "ops": keys, "loads": loads, "seq": seq}
    return {"text": f"{' '.join(cnts)} ({', '.join(kinds)}: {'; '.join(ops)})", "ops": keys,
            "loads": loads, "seq": seq}


def pending_inflight(c):
    """The pending state of a gfx1250 contract with pending_effects DISJOINT whose in-flight
    operations pass the in-flight rule (`pending_side`): {"old": text, "new": text, "loads": the
    loads with destinations of either side}, or Refused. When a load is in flight both sides must
    list the same operations in the same order, by counter and asm (`seq`); their PCs may differ
    (in #247220 the prologues' layouts differ by a word). That is enough: the region contract
    maps the two sides identically at a common cutpoint (`identity_at_common_cutpoint`), so both
    enter the region from one state, and the same loads with the same destinations complete into
    it; the goal runs both sides from that state."""
    have = PENDING_FIELDS & set(c)
    if have:
        if have != PENDING_FIELDS:
            raise Refused(f"pending effects DISJOINT: {', '.join(sorted(PENDING_FIELDS - have))} "
                          "missing")
        sides = {side: pending_side(c[f], f) for side, f in PENDING_SIDES.items()}
        out = {side: s["text"] for side, s in sides.items()}
        if out["old"] == out["new"] == "nothing":
            raise Refused("pending effects DISJOINT, but pending_old and pending_new are empty")
        loads = sides["old"]["loads"] + [x for x in sides["new"]["loads"]
                                         if x not in sides["old"]["loads"]]
        o, n = sides["old"]["seq"], sides["new"]["seq"]
        if loads and o != n:
            show = lambda q: "; ".join(f"{c}: {', '.join(a)}" for c, a in q) or "nothing"  # noqa: E731
            raise Refused(f"pending effects DISJOINT: loads in flight write registers, but "
                          f"pending_old and pending_new list different operations (old: "
                          f"{show(o)}; new: {show(n)}): a load in flight is taken only when "
                          "both sides list the same operations in the same order (by asm), as "
                          "the goal runs both from one entry state")
        out["loads"] = loads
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


def wait_target(asm, word):
    """The target a gfx1250 region instruction (`asm`, first word `word`) installs, as
    {field: value}; None when it is no wait or a wait without a target (`WAIT_EMPTY`), Refused
    for a wait without a Lean target (`WAIT_FIELDS`)."""
    mn = (asm.split() or [""])[0]
    if not mn.startswith("s_wait") or mn in WAIT_EMPTY:
        return None
    if mn == WAIT_ALL:
        return {f: 0 for f in WAIT_COUNTERS}
    if mn not in WAIT_FIELDS:
        raise Refused(f"wait {mn}: no gfx1250 wait target is known for it (WAIT_FIELDS)")
    simm16 = word & 0xFFFF
    return {f: (simm16 >> sh) & m for f, sh, m in WAIT_FIELDS[mn]}


def lean_target(t):
    """A wait target as a Lean `WaitTarget` literal."""
    return "{ " + ", ".join(f"{f} := {v}" for f, v in t.items()) + " }"


def region_waits(lines_by_side):
    """The waits of the two sides [(side, pc, asm, Lean target)] and their distinct targets."""
    waits = []
    for side, lines in lines_by_side:
        for p, ws, asm in lines:
            t = wait_target(asm, int(ws.split()[0], 16)) if ws else None
            if t is not None:
                waits.append((side, p, asm, lean_target(t)))
    targets = []
    for w in waits:
        if w[3] not in targets:
            targets.append(w[3])
    return waits, targets


def waits_text(waits, targets):
    """The waits of the two sides per target, for a note."""
    if not waits:
        return "no region instruction waits"
    return "; ".join(f"`{t}`: " + ", ".join(f"{s} `{a}` at {p}" for s, p, a, x in waits if x == t)
                     for t in targets)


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


def reg_range(tok):
    """("s" or "v", first register, count) of a register operand, or None."""
    m = re.fullmatch(r"([sv])(\d+)", tok)
    if m:
        return m.group(1), int(m.group(2)), 1
    m = re.fullmatch(r"([sv])\[(\d+):(\d+)\]", tok)
    if m and int(m.group(3)) >= int(m.group(2)):
        return m.group(1), int(m.group(2)), int(m.group(3)) - int(m.group(2)) + 1
    return None


def asm_parts(asm):
    """(mnemonic, operands, trailing modifiers) of one instruction (one VOPD half)."""
    mn, _, rest = asm.strip().partition(" ")
    ops = [o.strip() for o in rest.split(",")] if rest.strip() else []
    mods = []
    if ops:
        last = ops[-1].split()
        ops[-1], mods = (last[0] if last else ""), last[1:]
    return mn, ops, mods


def imm(tok):
    """The 32-bit value of an integer immediate operand, or None (a register, a float)."""
    try:
        v = int(tok, 0)
    except ValueError:
        return None
    if not -(1 << 31) <= v < (1 << 32):
        return None
    return v & FULL


def imm16(s):
    """A SOPP SIMM16 operand as a signed integer."""
    v = int(s, 0) & 0xffff
    return v - 0x10000 if v & 0x8000 else v


def lean_int(v):
    return str(v) if v >= 0 else f"({v})"


def mem_plan(old_pc, old_lines, new_pc, new_lines, c, mem):
    """The memory goal of a gfx1250 region with memory instructions: per side the memory
    instructions (`MEM_LOAD`, `MEM_STORE`), the accesses of both sides as Lean terms of the entry
    wave `s` and bytes `M` (`reads`: the scalar loads' bases, offsets and sizes, for the proof's
    offset rewrites), the new side's placement and the satisfiability witness; Refused for any
    other memory instruction, a load after a store on the same side, or an address the entry
    registers and the loaded bytes do not determine."""
    sides, accs, reads = {}, [], []
    for side, lines in (("old", old_lines), ("new", new_lines)):
        sg, vg, stored, insts = {}, {}, False, []
        base = old_pc if side == "old" else new_pc
        end = base + 4 * sum(len(ws.split()) for _, ws, _ in lines)

        def sreg(r):
            if r in sg and sg[r] is None:
                raise Refused(f"memory in the region: {side} `{asm}` at {p} reads s{r}, "
                              "written by an ALU instruction of the region; the goal's accesses "
                              "are terms of the entry registers and the loaded bytes")
            return sg.get(r, f"s.readCell (.sgpr {r})")

        for p, ws, asm in lines:
            halves = asm.split("::")
            mn, ops, mods = asm_parts(halves[0])
            k = (int(p, 16) - (old_pc if side == "old" else new_pc)) // 4
            m = MEM_LOAD.fullmatch(mn)
            if m:
                cnt = int(m.group(1)) // 32
                d, b = (reg_range(o) if o else None for o in (ops + ["", ""])[:2])
                off = imm(ops[2]) if len(ops) == 3 else None
                if (len(ops) != 3 or not d or d[0] != "s" or d[2] != cnt or not b or b[0] != "s"
                        or b[2] != 2 or off is None or set(mods) - {"nv"}):
                    raise Refused(f"memory in the region: {side} `{asm}` at {p} is not "
                                  "`s_load_bN sD, s[B:B+1], OFF` (an immediate offset, no SOFFSET, "
                                  "no modifier but nv)")
                if stored:
                    raise Refused(f"memory in the region: {side} `{asm}` at {p} loads after a "
                                  "store of the same side, which it may read")
                off = int(ops[2], 0)
                a = f"smemAddr ({sreg(b[1])}) ({sreg(b[1] + 1)}) {lean_int(off)}"
                accs.append(f"⟨.read, {a}, {4 * cnt}⟩")
                r = {"lo": sreg(b[1]), "hi": sreg(b[1] + 1), "off": off, "size": 4 * cnt}
                if r not in reads:
                    reads.append(r)
                for i in range(cnt):
                    sg[d[1] + i] = (f"wordOf M ({a}).toNat" if i == 0 else
                                    f"wordOf M (({a}).toNat + {4 * i})")
                insts.append({"k": k, "kind": "load", "D": d[1], "cnt": cnt, "B": b[1],
                              "off": off, "asm": asm})
                continue
            m = MEM_STORE.fullmatch(mn)
            if m:
                cnt = int(m.group(1)) // 32
                va, dv, sa = (reg_range(o) if o else None for o in (ops + ["", "", ""])[:3])
                offs = [x for x in mods if x.startswith("offset:")]
                ioff = int(offs[0][7:], 0) if offs else 0
                if (len(ops) != 3 or not va or va[0] != "v" or va[2] != 1 or not dv
                        or dv[0] != "v" or dv[2] != cnt or not sa or sa[0] != "s" or sa[2] != 2
                        or set(mods) - set(offs) or len(offs) > 1):
                    raise Refused(f"memory in the region: {side} `{asm}` at {p} is not "
                                  "`global_store_bN vV, vR, s[S:S+1] [offset:X]` (SADDR, a VGPR "
                                  "offset, no modifier but offset)")
                C = vg.get(va[1])
                if C is None:
                    raise Refused(f"memory in the region: {side} `{asm}` at {p}: its VGPR offset "
                                  f"v{va[1]} is not a constant the region moves to it, so the "
                                  "address may differ per lane (the goal takes one address per "
                                  "store)")
                io = ioff & ((1 << 64) - 1)
                a = (f"gAddr ({sreg(sa[1])}) ({sreg(sa[1] + 1)}) 0x{C:x}#32 0x{io:x}#64")
                accs.append(f"⟨.write, {a}, {4 * cnt}⟩")
                stored = True
                insts.append({"k": k, "kind": "store", "cnt": cnt, "S": sa[1], "V": va[1],
                              "R": dv[1], "ioff": f"0x{io:x}#64", "C": f"0x{C:x}#32",
                              "asm": asm})
                continue
            if mn.startswith(("s_getpc", "s_setpc", "s_swappc")):
                raise Refused(f"memory in the region: {side} `{asm}` at {p} reads or writes the "
                              "PC (the memory goal may place the new code elsewhere)")
            if MEM_ANY.match(mn):
                raise Refused(f"memory in the region: {side} `{asm}` at {p}: {mn} is not "
                              "supported (supported: s_load_b32/b64/b96/b128 with an immediate "
                              "offset, global_store_b32/b64 with SADDR)")
            if mn == "s_cbranch_execz":
                tgt = int(p, 16) + 4 + 4 * imm16(ops[0]) if len(ops) == 1 else None
                if tgt != end:
                    raise Refused(f"memory in the region: {side} `{asm}` at {p} branches to "
                                  f"{tgt if tgt is None else hex(tgt)}, not to the region's end "
                                  f"0x{end:x} (the memory goal's only exit)")
                insts.append({"k": k, "kind": "brz", "j": int(ops[0], 0) & 0xffff, "asm": asm})
                continue
            for h in halves:
                hm, hops, _ = asm_parts(h)
                if hm.startswith("v_cmpx") and len(halves) == 1:
                    # Writes EXEC, which only loses lanes (`Auto.InstOkX`); a store after it uses
                    # the EXEC of its issue.
                    continue
                if "exec" in hm or hm.startswith("v_cmpx") or "saveexec" in hm or (
                        hops and hops[0].lower().startswith("exec")):
                    raise Refused(f"memory in the region: {side} `{asm}` at {p} writes or may "
                                  "write EXEC (only V_CMPX may: it removes lanes)")
                dst = reg_range(hops[0]) if hops else None
                if not dst:
                    continue
                for r in range(dst[1], dst[1] + dst[2]):
                    if dst[0] == "s":
                        sg[r] = None
                    else:
                        v = imm(hops[1]) if hm in MOV_CONST and len(hops) == 2 else None
                        vg[r] = v
        sides[side] = insts
    acc = []
    for a in accs:
        if a not in acc:
            acc.append(a)
    old_end, new_end = old_pc + 4 * sum(len(ws.split()) for _, ws, _ in old_lines), \
        new_pc + 4 * sum(len(ws.split()) for _, ws, _ in new_lines)
    placed = new_pc
    if not (old_end + 64 <= new_pc or new_end + 64 <= old_pc):
        placed = new_pc + MEM_SHIFT
    # The witness's SGPRs: each `known_one` of a bits constraint on an SGPR.
    sat = {}
    for k in c.get("constraints", []):
        m = re.fullmatch(r"s(\d+)", k["loc"])
        if m and "known_one" in k:
            sat[int(m.group(1))] = sat.get(int(m.group(1)), 0) | hex32(k["known_one"])
    note = {
        "fields": ", ".join(f"{f} {c[f]}" if f == "memory_dead_at_exit" else f for f in mem),
        "loads": "; ".join(f"{s} `{i['asm']}`" for s in ("old", "new") for i in sides[s]
                           if i["kind"] == "load") or "none",
        "stores": "; ".join(f"{s} `{i['asm']}`" for s in ("old", "new") for i in sides[s]
                            if i["kind"] == "store") or "none",
        "placed": (f"0x{placed:x} (the case has it at 0x{new_pc:x}, where the old code is)"
                   if placed != new_pc else f"0x{placed:x}, as in the case"),
    }
    return {"old": sides["old"], "new": sides["new"], "acc": acc, "reads": reads,
            "placed": placed, "sat": sorted(sat.items()), "note": note}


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
    # Before the pending state: a region with memory of its own is refused whatever is in
    # flight at its entry.
    mem = [f for f in ("memory_reads", "memory_writes", "memory_dead_at_exit") if c.get(f)]
    if mem and arch != "cdna5":
        raise Refused(f"memory in the region ({', '.join(mem)}): the contract's input domain "
                      "excludes inputs on which old faults and compares stored bytes over the "
                      "accessed addresses; the JSON gives neither the address set nor the "
                      "memory window, so no Lean precondition states it")
    inflight = None
    if arch == "cdna5" and c.get("pending_effects") == "DISJOINT":
        inflight = pending_inflight(c)
    elif c.get("pending_effects") != "NONE":
        raise Refused(f"pending effects {c.get('pending_effects')}: memory in flight at the "
                      "entry")
    elif PENDING_FIELDS & set(c):
        raise Refused("pending effects NONE, but the contract has pending_old/pending_new")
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
    # The regions' waits (gfx1250). The precondition: `Pre` (every counter 0) without memory in
    # flight; with memory in flight `PreInflight` (any counters) when nothing in flight writes a
    # register and no region instruction waits, else `PreWait` (the counters satisfy the targets).
    waits, targets = ([], [])
    if arch == "cdna5":
        waits, targets = region_waits((("old", old_lines), ("new", new_lines)))
    pre = "Pre"
    if inflight:
        pre = "PreWait" if inflight["loads"] or waits else "PreInflight"
    # Memory in the region (gfx1250): the machine-level goal (`MemGoal`) over the accesses the
    # two sides make (`mem_plan`), or Refused.
    # Memory in flight at its entry (pending_effects DISJOINT, `pending_inflight`'s rule) is taken
    # as completed before the region issues: the wave machine completes the wave's own requests
    # before it issues again, so the entry is idle (`MemPre`, `Idle`, every counter 0).
    memp = None
    if mem:
        memp = mem_plan(old_pc, old_lines, new_pc, new_lines, c, mem)
        memp["note"]["inflight"] = (MEM_INFLIGHT_NOTE.format(
            old=inflight["old"], new=inflight["new"],
            loads="; ".join(inflight["loads"]) or "none") if inflight else "")
        pre = "MemPre"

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
    undef_goal = []
    if arch == "cdna5":
        uil = [f"{n} {c[f]}" for f, n in (("vgpr_undef_inactive_old", "old"),
                                          ("vgpr_undef_inactive_new", "new")) if c.get(f)]
        # The VGPRs whose lanes outside the entry EXEC old's run may take any value
        # (rj_isa_diff refills them, `refill_undef`): the goal `goalU` (`EquivU`,
        # RjIsa/Logic/Export/Cdna5/Undef.lean) states the contract's refinement over them.
        undef = sorted({vgpr(r) for r in locs(c.get("vgpr_undef_inactive_old"))})
        if undef and pre in ("Pre", "PreInflight"):
            undef_goal = undef
        if uil:
            notes.append("Undefined inactive input lanes (" + "; ".join(uil) + "): the goal "
                         "compares the observed lanes exactly whatever the inactive lanes hold "
                         f"({counts.get('undef_lane_masked', 0)} case(s) `undef_lane_masked`), "
                         "so it is at least as strong as the contract."
                         + (" `goalU` states the contract's claim: every observation of new is "
                            "one old makes from a refill of the lanes outside the entry EXEC of "
                            "`undefLanes`, old's undefined VGPRs (`EquivU`)."
                            if undef_goal else ""))
        keep = [vgpr(r) for r in locs(c.get("vgpr_keep_inactive"))]
        if pre == "PreInflight":
            notes.append(INFLIGHT_NOTE.format(**inflight))
        elif pre == "PreWait":
            loads = ("the loads with destinations " + "; ".join(inflight["loads"]) + ", listed "
                     "alike by both sides (asm, in order)" if inflight["loads"] else
                     "no destinations")
            notes.append(INFLIGHT_WAIT_NOTE.format(old=inflight["old"], new=inflight["new"],
                                                   loads=loads,
                                                   targets=waits_text(waits, targets)))
        elif pre == "MemPre":
            notes.append(MEM_NOTE.format(**memp["note"]))
        elif waits:
            notes.append(WAIT_NOTE.format(targets=waits_text(waits, targets)))
    return {
        "mem": memp,
        "inflight": inflight,
        "pre": pre,
        "waits": waits,
        "targets": targets,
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
        "undef": undef_goal,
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
    if g.get("mem"):
        return render_mem(g, ns, body, con, old_pc, old_words, new_words)
    # Memory in flight at the entry: the goal over `PreInflight` (any wait counters), or over
    # `PreWait` (the counters satisfy the targets `waits` of the regions' waits).
    kind = g.get("pre", "PreInflight" if g.get("inflight") else "Pre")
    imp = {"Pre": "Basic", "PreInflight": "Inflight", "PreWait": "Wait"}[kind]
    pre = {"Pre": "(Pre contract)", "PreInflight": "(PreInflight contract)",
           "PreWait": "(PreWait contract waits)"}[kind]
    inputs = {"Pre": "InputsOnly", "PreInflight": "InputsOnlyInflight",
              "PreWait": "InputsOnlyWait"}[kind]
    iargs = "contract waits" if kind == "PreWait" else "contract"
    gdoc = {
        "Pre": "From every state satisfying the contract's precondition both regions\n"
               "reach their exit, and the exit states permit the same live-out observations.",
        "PreInflight": "From every state satisfying the contract's precondition with\n"
                       "memory in flight (`PreInflight`: any wait counters) both regions reach "
                       "their exit, and\nthe exit states permit the same live-out observations.",
        "PreWait": "From every state satisfying the contract's precondition with\n"
                   "memory in flight, its counters satisfying the targets `waits` (`PreWait`), "
                   "both regions\nreach their exit, and the exit states permit the same live-out "
                   "observations."}[kind]
    wdef = ""
    if g.get("targets") or kind == "PreWait":
        wdef = ("\n/-- The targets of the regions' waits (old's, then new's)"
                + (": under `Pre` every counter is 0,\nwhich satisfies them" if kind == "Pre"
                   else "") + ". -/\n"
                f"def waits : List WaitTarget := {lean_list(g.get('targets', []), 4)}\n")
    undef = g.get("undef") or []
    uimp = "import RjIsa.Logic.Export.Cdna5.Undef\n" if undef else ""
    udef = ""
    if undef:
        udef = ("\n/-- The contract's `vgpr_undef_inactive_old`: the VGPRs whose lanes outside the "
                "entry EXEC are\nundefined. -/\n"
                f"def undefLanes : List Nat := [{', '.join(str(r) for r in undef)}]\n\n"
                "/-- **The exported goal over refills of the undefined lanes** (`EquivU`): "
                "from every state\nsatisfying the precondition, old from some refill of the "
                "lanes outside EXEC of `undefLanes`\nand new reach their exits, and the exit "
                "states permit the same live-out observations. -/\n"
                f"def goalU : Prop := EquivU machine {pre} (Obs contract) undefLanes rOld rNew\n")
    return f"""-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.{imp}
{uimp}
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
{wdef}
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
{udef}
/-- The rest of the contract's entry relation: the old side's observation does not depend on
the canaries (`relational`). -/
def inputs : Prop := {inputs} machine {iargs} rOld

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


def render_mem(g, ns, body, con, old_pc, old_words, new_words):
    """The gfx1250 module of a region with memory: the machine-level goal `MemGoal` over the
    accesses of both sides (`mem_plan`)."""
    mp = g["mem"]
    return f"""-- SPDX-License-Identifier: MIT
import RjIsa.Logic.Export.Cdna5.Mem

/-!
{body}
-/

namespace {ns}

open RjIsa RjIsa.Logic RjIsa.Logic.Export.Cdna5
open RjIsa.Logic.Cdna5.MemLift (Bytes DataAccess smemAddr gAddr wordOf)
open RjIsa.Logic.Export (Contract FrameItem)

/-- The old side's words. -/
def oldCode : Array (BitVec 32) :={lean_words(old_words)}

/-- The new side's words. -/
def newCode : Array (BitVec 32) :={lean_words(new_words)}

/-- The old region's first PC. -/
def oldBase : BitVec 64 := 0x{old_pc:x}#64

/-- The new region's first PC (the two codes in one memory). -/
def newBase : BitVec 64 := 0x{mp['placed']:x}#64

/-- The region's contract. -/
def contract : Contract where
{con}

/-- The data accesses of the two regions (old's, then new's not already listed), as terms of the
entry wave `s` and the entry bytes `M`: a scalar load reads `smemAddr`, a global store writes
`gAddr`. -/
def accesses (s : WaveState cfg) (M : Bytes) : List DataAccess := {lean_list(mp['acc'], 4)}

/-- **The exported goal.** On the gfx1250 wave machine with memory, from every state satisfying
`MemPre` (the contract's precondition, an idle wave, both codes loaded, every access of
`accesses` completing) both regions reach their exit, and the exit states permit the same
observations of the live-out cells and the data memory (`MemObs`). -/
def goal : Prop := MemGoal contract accesses oldBase oldCode newBase newCode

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
                                 + (f" (memory in flight: {g['pre']})" if g["inflight"] else
                                    " (waits)" if g["targets"] else "")))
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
            inflight.append((e["module"], g["pre"]))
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
    for m, pre in inflight:
        print(f"{m}: memory in flight at the entry, goal over " +
              ("PreInflight (any wait counters)" if pre == "PreInflight" else
               "PreWait (the counters satisfy the regions' wait targets)"))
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
