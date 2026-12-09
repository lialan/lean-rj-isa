#!/bin/bash
# SPDX-License-Identifier: MIT
# gfx1250 (cdna5) O1 memory oracle checks (docs/memory_oracle.md, "cdna5 (gfx1250)"), on nod; no
# corpus generation (scripts/isarec_mem_cdna5_full.sh is the on-demand full check):
#   1. the committed corpus manifest (inventory/isa/cdna5/o1_mem_manifest.json) matches the tree:
#      inputs, generator, recorder sources, plan, seed, rocjitsu build id, compiler, target,
#      comparator options, and the tensor-DMA classes are still forms without a memory record;
#   2. the committed fixtures (oracle/isarec/fixtures/cdna5/mem) match their manifest, shard by
#      shard;
#   3. the identity self-test (tools/isarec/test_identity_mem_cdna5.py) detects a changed input
#      field, a replaced record, a removed shard, a changed tensor form, a changed recorder
#      source and results reused after a comparator change;
#   4. every fixture record is structurally valid: it parses, "v":1 then "arch":"cdna5", the
#      corpus identity is the manifest's, decode.id is the class, the record / boundary /
#      deferred key sets are fixed (deferred exactly on gate_deferred cases), every MemRequest,
#      routed observation and access uses a key set the cdna4 memory fixtures use (the schema is
#      unchanged), registers have the gfx1250 shapes (s0..s105, v0..v1023, 32 lanes), and the
#      backgrounds are consistent: an output register no input operand shares holds
#      background(seed, key) in the pre-state, and a completed read of global memory no earlier
#      access of the boundary wrote returns the mem.init or background bytes.
# There is no Lean replay for gfx1250 memory yet.
#
#   RJB                     the pinned rocjitsu Release build (read-only)
#   ISAREC_MEM_CDNA5_BUILD  recorder build directory (optional; its build.json saves rehashing RJB)
set -euo pipefail
cd "$(dirname "$0")/.."
: "${RJB:=$HOME/rj-arith-upstream/build-rocjitsu-e74d2436}"
export RJB
step() { echo "-- $*"; }
fix=oracle/isarec/fixtures/cdna5/mem

step "O1 gfx1250 memory corpus manifest vs tree"
python3 -I tools/isarec/gen_mem.py --arch cdna5 check --manifest-only

step "O1 gfx1250 memory fixtures vs their manifest"
python3 -I tools/isarec/gen_mem.py --arch cdna5 check --manifest $fix/manifest.json --records $fix

step "O1 gfx1250 memory identity self-test"
python3 -I tools/isarec/test_identity_mem_cdna5.py

step "O1 gfx1250 memory fixture records: structure and backgrounds"
python3 -I - "$fix" oracle/isarec/fixtures/mem <<'EOF'
import glob, gzip, json, os, sys

fix, fix4 = sys.argv[1], sys.argv[2]
man = json.load(open(os.path.join(fix, "manifest.json")))
TOP = ["v", "arch", "corpus", "class", "mnemonic", "family", "index", "seed", "control",
       "boundary", "mode", "trap_handler", "cfg", "flags", "words", "decode", "decl", "implicit",
       "pre", "post", "diff", "effects", "mem", "callback", "issue"]
BOUNDARY = ["request_tag", "routed", "accesses", "faults", "memviol", "steps", "fetches",
            "translation_faults", "execution_failures", "aperture_violations", "pages_touched",
            "pages", "lds"]
CALLBACK = ["post", "diff", "effects", "request_tag", "request"] + BOUNDARY[1:]
ISSUE = ["request_tag", "request_delta"] + BOUNDARY[1:]
DEFERRED = ["cluster", "tail", "targets_calls", "submits", "wait_steps", "at_wait",
            "at_wait_diff", "lds_at_wait", "delivered", "bytes_written", "after_steps", "after",
            "after_diff", "lds_after"]
SUBMIT = {"dispatch_id", "source_wg_id", "source_cluster_rank", "source_lds_base", "mcast_mask",
          "source_rank_selected", "wait_counter_type", "bytes_per_lane", "wf_size", "lane_mask",
          "per_lane_addr", "per_lane_global_addr", "per_lane_lds_addr", "payload", "targets",
          "completion"}
FRAME = ["pc", "exec", "vcc", "m0", "status", "mode", "trapsts", "flat_scratch",
         "vgpr_write_mask", "trap_ctrl", "excp_flag_user_extra", "xnack_state_priv",
         "xnack_mask", "sched_mode"]
MISC = ["run", "sleep_cycles", "wait", "wait_target", "in_trap_handler", "trap_id",
        "trap_saved_status", "trap_saved_exec", "pending_alu", "end_reason", "self_halted",
        "setreg_msb_hazard"]
M64 = (1 << 64) - 1


def splitmix64(x):
    z = (x + 0x9E3779B97F4A7C15) & M64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
    return z ^ (z >> 31)


def background(seed, key):
    return splitmix64((seed + key) & M64) & 0xFFFFFFFF


def mem_byte(seed, a):
    return (background(seed, (1 << 62) + (a >> 2)) >> (8 * (a & 3))) & 0xFF


def lines(d):
    for p in sorted(glob.glob(os.path.join(d, "*.jsonl.gz"))):
        with gzip.open(p, "rt") as f:
            for n, line in enumerate(f, 1):
                yield os.path.basename(p), n, line


# The cdna4 schema: key sets of MemRequests, routed observations and accesses.
req4, obs4, acc4 = set(), set(), set()
for _p, _n, line in lines(fix4):
    r = json.loads(line)
    for b in (r["callback"], r["issue"]):
        if b.get("request"):
            req4.add(frozenset(b["request"]))
        for o in b["routed"]:
            obs4.add(frozenset(o))
        for a in b["accesses"]:
            acc4.add(frozenset(a))
if not (req4 and obs4 and acc4):
    sys.exit("structure: no cdna4 schema reference in " + fix4)

bad = []
count = gates = bg_regs = bg_reads = 0


def fail(where, msg):
    if len(bad) < 40:
        bad.append(f"{where}: {msg}")
    else:
        bad.append(None)


def check_state(where, st):
    if list(st) != ["frame", "misc", "s", "t", "v"]:
        return fail(where, f"state keys {list(st)}")
    if list(st["frame"]) != FRAME:
        fail(where, "frame keys")
    if list(st["misc"]) != MISC:
        fail(where, "misc keys")
    for k in st["s"]:
        if not 0 <= int(k) < 106:
            fail(where, f"SGPR s{k} outside s0..s105")
    for k, v in st["v"].items():
        if not 0 <= int(k) < 1024 or len(v) != 256:
            fail(where, f"VGPR v{k}: index or width ({len(v)} hex digits)")


def vlane(hexstr, lane):
    return int(hexstr[8 * lane:8 * lane + 8], 16)


for path, n, line in lines(fix):
    where = f"{path}:{n}"
    count += 1
    try:
        r = json.loads(line)
    except ValueError as e:
        fail(where, f"parse: {e}")
        continue
    if not line.startswith('{"v":1,"arch":"cdna5",'):
        fail(where, "does not start with v 1, arch cdna5")
    gate = r["control"].startswith("gate_deferred/")
    gates += gate
    if list(r) != TOP + (["deferred"] if gate else []):
        fail(where, f"record keys {list(r)}")
        continue
    if r["corpus"] != man["corpus_identity"]:
        fail(where, "corpus identity")
    if r["decode"]["id"] != r["class"]:
        fail(where, f"decode.id {r['decode']['id']} != class {r['class']}")
    if r["cfg"]["accum"] != 0 or r["cfg"]["sgprs"] != 106:
        fail(where, f"cfg {r['cfg']}")
    if list(r["callback"]) != CALLBACK or list(r["issue"]) != ISSUE:
        fail(where, "boundary keys")
        continue
    for name in ("pre", "post"):
        check_state(f"{where} {name}", r[name])
    check_state(f"{where} callback.post", r["callback"]["post"])
    tensor = r["family"] == "VIMAGE_TENSOR"
    req = r["callback"]["request"]
    if (req == {}) != tensor:
        fail(where, "callback.request empty iff tensor DMA")
    if req and frozenset(req) not in req4:
        fail(where, f"request keys not a cdna4 key set: {sorted(req)}")
    for b in ("callback", "issue"):
        for o in r[b]["routed"]:
            if frozenset(o) not in obs4:
                fail(where, f"{b}.routed keys {sorted(o)}")
        for a in r[b]["accesses"]:
            if frozenset(a) not in acc4:
                fail(where, f"{b}.accesses keys {sorted(a)}")
    if gate:
        d = r["deferred"]
        if list(d) != DEFERRED:
            fail(where, f"deferred keys {list(d)}")
        for s in d["submits"]:
            if set(s) != SUBMIT:
                fail(where, f"deferred.submits keys {sorted(s)}")
        if d["cluster"]["size"] > 1 and (len(d["submits"]) != 1 or d["delivered"] != 1):
            fail(where, "a multicast gate case holds exactly one delivered transaction")
        if d["at_wait"] is not None:
            check_state(f"{where} deferred.at_wait", d["at_wait"])
            check_state(f"{where} deferred.after", d["after"])
    # Register background: outputs no input shares keep background(seed, key).
    seed = int(r["seed"], 16)
    ins = {loc for o in r["decl"] if o["dir"] != "out" for loc in o["locs"]}
    for o in r["decl"]:
        if o["dir"] != "out":
            continue
        for loc in o["locs"]:
            if loc in ins:
                continue
            idx = int(loc[1:])
            if loc[0] == "s":
                want = background(seed, idx)
                got = int(r["pre"]["s"][str(idx)], 16)
                if got != want:
                    fail(where, f"pre {loc} {got:#x} is not the background {want:#x}")
            elif loc[0] == "v":
                h = r["pre"]["v"][str(idx)]
                for lane in range(32):
                    want = background(seed, 0x10000 + 32 * idx + lane)
                    if vlane(h, lane) != want:
                        fail(where, f"pre {loc} lane {lane} is not the background")
                        break
            bg_regs += 1
    # Memory background: completed global reads of bytes no earlier access wrote.
    init = {}
    for e in r["mem"]["init"]:
        base = int(e["addr"], 16)
        for i in range(0, len(e["bytes"]), 2):
            init[base + i // 2] = int(e["bytes"][i:i + 2], 16)
    for b in ("callback", "issue"):
        written = set()
        for a in r[b]["accesses"]:
            addr, size = int(a["addr"], 16), a["size"]
            span = range(addr, addr + size)
            if a["op"] == "read" and a["outcome"] == "complete" and a["data"] and \
                    not any(x in written for x in span):
                data = bytes.fromhex(a["data"])
                want = bytes(init.get(x, mem_byte(seed, x)) for x in span)
                if data != want:
                    fail(where, f"{b} read {a['addr']}+{size} is not the init/background bytes")
                bg_reads += 1
            if a["op"] != "read":
                written.update(span)

if man["totals"]["records"] != count:
    bad.append(f"{count} records, manifest says {man['totals']['records']}")
shown = [b for b in bad if b is not None]
for b in shown:
    print("structure:", b)
if bad:
    sys.exit(f"structure: {len(bad)} violations")
print(f"structure: {count} records ok ({gates} deferred-gate cases; {bg_regs} background "
      f"registers and {bg_reads} background reads checked)")
EOF

echo "PASSED: isarec_mem_cdna5"
