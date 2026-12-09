#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Cross-check the atomic semantics against the O1 memory corpus (docs/atomic.md).

Extracts, from every atomic record of the memory corpus (docs/memory_oracle.md), the cases the
real pipeline evaluated, as isatest_atomic records (tools/atomic/gen.py format):

* backing accesses (scalar and vector requests completed through the translated VM): an
  `atomic_load` (old value, `data`) followed by the `cmpxchg` of the same lane (`data2` the new
  value, `expected` the loaded value) is one case with `exchange: true`; an `atomic_load` with
  no compare-exchange (a failed CMPSWAP) is one case with `exchange: false` and the old value as
  stored value. `atomic_modify` (the cache path: `data` old, `data2` new) is one case with
  `exchange: true`. The lane of an access is the next request lane, in lane order, whose address
  is the access address; `src`/`cmp` are the lane's data words (`store_data`, the second
  operand only for operations with two sources, as the pipeline reads them; scalar requests
  pass dwords [n, 2n), n = elem_size / 4, as the compare value for every operation).
* LDS (DS requests, FLAT lanes routed to LDS): the initial LDS image (background and overrides)
  and the final one (`issue.lds`) give the bytes of every region of overlapping cells before and
  after the instruction; its lanes run in execution order (the first address set in lane order,
  then the second for two-address forms, `execute_lds_access` twice) and each case's `old` field
  is its cell's offset in the region (`region` records). APPEND/CONSUME is one case whose source
  is the number of active lanes. Lanes outside the LDS window are refused by the pipeline and
  are not cases. Records whose instruction did not complete (execution error, memory violation,
  fault) are not LDS cases.

The pipeline-level invariants are checked here: every compare-exchange follows the load of its
lane and expects the loaded value; nothing else accesses memory. Each record's flags are its
request's (callback request with the issue delta). Writes <out>/<OP>.jsonl.gz shards and
<out>/manifest.json (corpus = the memory corpus identity) for isatest_atomic, and prints counts.

Usage: memcheck.py --records DIR --manifest FILE --out DIR
"""

import argparse
import collections
import gzip
import hashlib
import io
import json
import os
import sys

TWO_SOURCES = {"CMPSWAP", "FCMPSWAP", "MSKOR", "WRAP"}
LDS_BYTES = 65536


def die(msg):
    print(f"memcheck.py: {msg}", file=sys.stderr)
    sys.exit(1)


def splitmix64(x):
    z = (x + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
    return z ^ (z >> 31)


def lds_background(seed, off):
    """oracle/isarec/mem/memrec.h lds_background."""
    w = splitmix64((seed + (1 << 63) + (off >> 2)) & 0xFFFFFFFFFFFFFFFF) & 0xFFFFFFFF
    return (w >> (8 * (off & 3))) & 0xFF


def le(bs):
    return int.from_bytes(bs, "little")


def hexbytes(s):
    return bytes.fromhex(s)


def lanes64(s, digits):
    return [int(s[i * digits:(i + 1) * digits], 16) for i in range(len(s) // digits)]


def bits(mask):
    return [l for l in range(64) if (mask >> l) & 1]


class Out:
    def __init__(self):
        self.recs = collections.defaultdict(list)
        self.counts = collections.Counter()

    def add(self, label, route, op, esz, cfg, cases, exchange=None, region=None):
        if not cases:
            return
        digits = 2 * esz
        body = "".join(format(v, f"0{digits}x") for c in cases for v in c)
        rec = {"v": 1, "corpus": None, "label": label, "route": route, "op": op, "width": esz,
               "cfg": cfg, "kind": "mem", "set": "region" if region else "mem", "admitted": True,
               "n": len(cases), "cases": body}
        if exchange is not None:
            rec["exchange"] = exchange
        if region is not None:
            rec["init"], rec["final"] = region[0].hex(), region[1].hex()
        self.recs[op].append(rec)
        kind = "lds" if route in ("lds", "flat_lds") else ("exchange" if exchange else "skip")
        self.counts[f"{op}/{esz}/{route}/{kind}"] += len(cases)


def cfg_of(req):
    return {"denorm": req.get("atomic_denorm_mode", 3), "lds_denorm": req.get("atomic_lds_denorm_mode", 3),
            "packed_denorm": req.get("packed_denorm_mode", 3),
            "legacy_minmax": req.get("atomic_legacy_minmax", True),
            "snan_wins": req.get("atomic_minmax_snan_wins", False),
            "source_nan_first": req.get("atomic_source_nan_first", False)}


def operands(req, op, esz, lane, scalar, key="store_data"):
    if scalar:
        words = [int(req["store_data"][i:i + 8], 16) for i in range(0, len(req["store_data"]), 8)]
        n = esz // 4
        src = sum(words[k] << (32 * k) for k in range(n))
        cmp = sum(words[n + k] << (32 * k) for k in range(n))
        return src, cmp
    sd = hexbytes(req[key])
    stride = len(sd) // 64 if sd else (2 * esz if op in TWO_SOURCES else esz)
    src = le(sd[lane * stride:lane * stride + esz]) if sd else 0
    cmp = le(sd[lane * stride + esz:lane * stride + 2 * esz]) if op in TWO_SOURCES and sd else 0
    return src, cmp


def backing(r, req, scalar, out, stats, errors):
    """Cases of the backing accesses of one record."""
    op = req["atomic_op"]
    esz = req["elem_size"]
    label = f"{r['class']} {r['mnemonic']} {r['control']} mode {r['mode']}"
    iss = r["issue"]
    if scalar:
        lanes, addr = [0], {0: int(req["addr"], 16)}
    else:
        ro = (iss.get("routed") or [{}])[0]
        mask = int(ro.get("request_lane_mask") or req["lane_mask"], 16)
        if ro.get("flat_local_lane_mask"):
            mask &= ~int(ro["flat_local_lane_mask"], 16)
        a = lanes64(ro.get("addresses") or req["per_lane_addr"], 16)
        lanes, addr = bits(mask), dict(enumerate(a))
    cfg = cfg_of(req)
    done, skipped = [], []
    pos = 0
    pending = None  # [lane, old, attempted]

    def find(address):
        for k in range(pos, len(lanes)):
            if addr[lanes[k]] == address:
                return k
        return None

    def close_pending():
        if pending and not pending[2]:
            src, cmp = operands(req, op, esz, pending[0], scalar)
            skipped.append((pending[1], src, cmp, pending[1]))

    for a in iss.get("accesses", []):
        address = int(a["addr"], 16)
        kind = a["op"]
        if kind == "atomic_load":
            if pending:
                # The previous lane completed without an exchange (a failed CMPSWAP).
                close_pending()
                pos = lanes.index(pending[0]) + 1
            pending = None
            k = find(address)
            if k is None:
                errors.append(f"{label}: atomic_load at {a['addr']} matches no remaining lane")
                return
            pos = k
            if a["outcome"] != "complete":
                continue
            if a["size"] != esz:
                errors.append(f"{label}: atomic_load of {a['size']} bytes")
            pending = [lanes[k], le(hexbytes(a["data"])), False]
        elif kind == "cmpxchg":
            if not pending or addr[pending[0]] != address:
                errors.append(f"{label}: cmpxchg at {a['addr']} without the load of its lane")
                return
            pending[2] = True
            if a["outcome"] != "complete":
                continue
            if int(a["expected"], 16) != pending[1]:
                errors.append(f"{label}: cmpxchg expects {a['expected']}, loaded {pending[1]:x}")
            observed = le(hexbytes(a["data"]))
            if not a["exchanged"]:
                stats["contended"] += 1
                pending = [pending[0], observed, False]
                continue
            src, cmp = operands(req, op, esz, pending[0], scalar)
            done.append((pending[1], src, cmp, le(hexbytes(a["data2"]))))
            pos = lanes.index(pending[0]) + 1
            pending = None
        elif kind == "atomic_modify":
            close_pending()
            pending = None
            k = find(address)
            if k is None:
                errors.append(f"{label}: atomic_modify at {a['addr']} matches no remaining lane")
                return
            pos = k
            if a["outcome"] != "complete":
                continue
            src, cmp = operands(req, op, esz, lanes[k], scalar)
            done.append((le(hexbytes(a["data"])), src, cmp, le(hexbytes(a["data2"]))))
            pos = k + 1
        else:
            errors.append(f"{label}: unexpected {kind} access")
            return
    close_pending()
    route = "scalar" if scalar else "global"
    out.add(label, route, op, esz, cfg, done, exchange=True)
    out.add(label, route, op, esz, cfg, skipped, exchange=False)


def lds_cases(r, req, out, stats, errors):
    """Cases of the LDS lanes of one completed record (DS, or FLAT lanes routed to LDS): the
    lanes of the first address set in lane order, then those of the second (two-address forms,
    `execute_lds_access` twice), grouped into regions of overlapping cells."""
    op = req["atomic_op"]
    esz = req["elem_size"]
    label = f"{r['class']} {r['mnemonic']} {r['control']} mode {r['mode']}"
    iss = r["issue"]
    ro = (iss.get("routed") or [{}])[0]
    mask = int(ro.get("request_lane_mask") or req["lane_mask"], 16)
    if ro.get("decoded_space") == "flat":
        route = "flat_lds"
        mask &= int(ro.get("flat_local_lane_mask") or "0", 16)
        mask &= ~int(req.get("flat_local_oob_lane_mask") or "0", 16)
        passes = [(mask, lanes64(ro.get("addresses") or req["per_lane_addr"], 16), "store_data")]
    else:
        route = "lds"
        passes = [(mask & ~int(req.get("ds_oob_lane_mask") or "0", 16),
                   lanes64(ro.get("addresses") or req["per_lane_addr"], 16), "store_data")]
        # The second address set runs unless it coincides with the first at the first request
        # lane (`has_second_ds_address`; cdna4 `coincident_ds_ignores_data1`).
        first = bits(mask)[:1]
        a1 = lanes64(req["per_lane_addr"], 16)
        a2 = lanes64(req["ds2_per_lane_addr"], 16) if req.get("ds2_active") else []
        if req.get("ds2_active") and first and a1[first[0]] != a2[first[0]]:
            passes.append((int(req["lane_mask"], 16) & ~int(req.get("ds2_oob_lane_mask") or "0", 16),
                           a2, "ds2_store_data"))
    win = r["mem"]["lds_window"]
    base = int(win["base"], 16)
    end = min(base + int(win["size"], 16), LDS_BYTES)
    if req.get("flat_local_allocation_end"):
        end = min(int(req["flat_local_allocation_end"], 16), LDS_BYTES)
    seed = int(r["seed"], 16)
    init = {}
    for o in r["mem"].get("lds_init", []):
        off = int(o["off"], 16)
        for i, b in enumerate(hexbytes(o["bytes"])):
            init[off + i] = b
    final = {}
    for o in iss.get("lds", []):
        off = int(o["off"], 16)
        for i, b in enumerate(hexbytes(o["bytes"])):
            final[off + i] = b

    def before(off, n):
        return bytes(init.get(off + i, lds_background(seed, off + i)) for i in range(n))

    def after(off, n):
        return bytes(final.get(off + i, init.get(off + i, lds_background(seed, off + i)))
                     for i in range(n))

    cfg = cfg_of(req)
    program = []  # (address, src, cmp) in execution order
    for pmask, addrs, key in passes:
        ls = bits(pmask)
        ok = [l for l in ls if base <= addrs[l] and addrs[l] + esz <= end]
        stats["lds_window_rejected"] += len(ls) - len(ok)
        if op in ("APPEND", "CONSUME"):
            if ok:
                program.append((addrs[ok[0]], len(ok), 0))
            continue
        for l in ok:
            src, cmp = operands(req, op, esz, l, False, key)
            program.append((addrs[l], src, cmp))
    if not program:
        return
    width = 4 if op in ("APPEND", "CONSUME") else esz
    # Regions: connected components of overlapping cells.
    cells = sorted({a for a, _s, _c in program})
    regions = []
    for a in cells:
        if regions and a < regions[-1][1]:
            regions[-1][1] = max(regions[-1][1], a + width)
        else:
            regions.append([a, a + width])
    touched = set()
    for lo, hi in regions:
        touched.update(range(lo, hi))
        cases = [(a - lo, src, cmp, 0) for a, src, cmp in program if lo <= a < hi]
        if len(cases) > 1:
            stats["lds_multi_lane_regions"] += 1
        if hi - lo > width:
            stats["lds_overlapping_regions"] += 1
        out.add(label, route, op, esz, cfg, cases, region=(before(lo, hi - lo), after(lo, hi - lo)))
    stray = [o for o in final if o not in touched and final[o] != init.get(o, lds_background(seed, o))]
    if stray:
        errors.append(f"{label}: LDS bytes changed outside the lanes' cells: {stray[:4]}")


def completed(r):
    e = r["effects"]
    iss = r["issue"]
    return (e.get("exec_error") == "none" and not e.get("cancelled") and not iss.get("memviol")
            and not iss.get("faults") and not iss.get("execution_failures"))


def gzip_bytes(data):
    buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=buf, compresslevel=6, mtime=0) as g:
        g.write(data)
    return buf.getvalue()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--records", required=True)
    ap.add_argument("--manifest", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    m = json.load(open(a.manifest))
    corpus = m.get("corpus_identity") or m["corpus"]
    out = Out()
    stats = collections.Counter()
    errors = []
    for s in m["shards"]:
        with gzip.open(os.path.join(a.records, s["path"]), "rt") as f:
            for line in f:
                r = json.loads(line)
                if r.get("corpus") != corpus:
                    die(f"{s['path']}: record of another corpus identity")
                cb = r.get("callback") or {}
                req = dict(cb.get("request") or {})
                if req.get("atomic_op", "NONE") == "NONE":
                    continue
                req.update(r["issue"].get("request_delta") or {})
                stats["atomic_records"] += 1
                tag = cb.get("request_tag")
                if tag == "scalar":
                    backing(r, req, True, out, stats, errors)
                elif tag in ("global", "local"):
                    if tag == "global":
                        backing(r, req, False, out, stats, errors)
                    if completed(r):
                        lds_cases(r, req, out, stats, errors)
                    else:
                        stats["lds_not_completed"] += 1
                else:
                    stats["no_request"] += 1
    os.makedirs(a.out, exist_ok=True)
    shards = []
    for op in sorted(out.recs):
        lines = []
        cases = 0
        for rec in out.recs[op]:
            rec["corpus"] = corpus
            cases += rec["n"]
            lines.append(json.dumps(rec, separators=(",", ":")) + "\n")
        data = gzip_bytes("".join(lines).encode())
        name = f"{op}.jsonl.gz"
        with open(os.path.join(a.out, name), "wb") as f:
            f.write(data)
        shards.append({"path": name, "op": op, "records": len(lines), "cases": cases,
                       "sha256": hashlib.sha256(data).hexdigest()})
    manifest = {"corpus": corpus, "source": os.path.relpath(a.manifest), "shards": shards,
                "counts": dict(sorted(out.counts.items())), "stats": dict(sorted(stats.items()))}
    with open(os.path.join(a.out, "manifest.json"), "w") as f:
        json.dump(manifest, f, indent=1, sort_keys=True)
        f.write("\n")
    total = collections.Counter()
    for k, v in out.counts.items():
        total[k.rsplit("/", 1)[1]] += v
    print(f"memcheck: {stats['atomic_records']} atomic records; cases: "
          + ", ".join(f"{k} {v}" for k, v in sorted(total.items()))
          + "; " + ", ".join(f"{k} {v}" for k, v in sorted(stats.items()) if k != "atomic_records"))
    for e in errors:
        print(f"error: {e}", file=sys.stderr)
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
