#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""gfx1250 launch-state fixtures (docs/launch.md, "gfx1250"): objects, fixtures, native records,
manifest. The fixture, record and exporter-argument formats are tools/launch/launch_fixtures.py's
(imported, unchanged); the exporter is oracle/launch/src/launch_export5.cpp run with
--target gfx1250 (and --cluster X,Y,Z for a fixture with a "cluster" shape) on
configs/gfx1250_mi455x.json.

  launch5.py objects                        rebuild oracle/launch/objects5
  launch5.py fixtures                       rewrite oracle/launch/fixtures_cdna5.json
  launch5.py unpack --out DIR               decompress the objects (sha256-checked)
  launch5.py record --exporter EXE --records DIR [--jobs N]
  launch5.py manifest --records DIR --build-json FILE
  launch5.py check [--records DIR] [--build-json FILE]

Objects (oracle/launch/objects5/<name>.gz, gzip without timestamps): enables_gfx1250.co
(oracle/launch/src/enables_gfx1250.s, assembled and linked with the ROCm clang and ld.lld); the
device code object of every program of the gfx1250 O3 corpus (`o3_<program>.co`, the device ELF
its first committed recording carries, oracle/kernel/recordings5); the cdna4 enables.co (a gfx950
object); a truncated object and an empty file.

Fixtures (oracle/launch/fixtures_cdna5.json, schema rjisa-launch-inputs/1 with "target":
"gfx1250"): the synthetic kernels (admission, placement, every enable, clusters, named barriers,
scratch, the VGPR and LDS limits, malformed descriptors and objects) and, per O3 corpus program,
its first launch exactly as recorded (packet, kernarg, buffers up to 64 KiB).

Manifest (inventory/isa/cdna5/launch_manifest.json): exporter source digest, rocjitsu build id
and compiler; config digest; object, fixture-file and record digests.

Environment: RJ (pinned emulation/rocjitsu), RJB (pinned rocjitsu build).
"""

import argparse
import concurrent.futures
import gzip
import importlib.util
import json
import os
import subprocess
import sys
import tempfile

ROOT = os.path.realpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
sys.dont_write_bytecode = True
_spec = importlib.util.spec_from_file_location(
    "launch_fixtures", os.path.join(ROOT, "tools/launch/launch_fixtures.py"))
lf = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(lf)

RJ = lf.RJ
LLVM_BIN = lf.LLVM_BIN
OBJ_DIR = os.path.join(ROOT, "oracle/launch/objects5")
FIXTURES = os.path.join(ROOT, "oracle/launch/fixtures_cdna5.json")
MANIFEST = os.path.join(ROOT, "inventory/isa/cdna5/launch_manifest.json")
EXPORTER_SRC = "oracle/launch/src/launch_export5.cpp"
CONFIG = "configs/gfx1250_mi455x.json"
O3_DIR = os.path.join(ROOT, "oracle/kernel/recordings5")
O3_FIXTURES = os.path.join(ROOT, "inventory/isa/cdna5/o3_fixtures.json")
ENABLES_SRC = "oracle/launch/src/enables_gfx1250.s"
CDNA4_ENABLES = "oracle/launch/objects/enables.co.gz"
TRUNCATED_BYTES = 0x200
BUFFER_LIMIT = 64 * 1024


def sha256_bytes(b):
    return lf.sha256_bytes(b)


def o3_programs():
    """The O3 fixture prefixes (programs and fallback builds), in fixture-list order."""
    with open(O3_FIXTURES) as fh:
        doc = json.load(fh)
    out = []
    for p in doc["programs"]:
        if p.get("launches"):
            out.append(p["fixture_prefix"])
        if "fallback" in p:
            out.append(p["fallback"]["fixture_prefix"])
    return out


def o3_recording(prefix):
    with open(os.path.join(O3_DIR, prefix + "#0.json.gz"), "rb") as fh:
        return json.loads(gzip.decompress(fh.read()))


def object_origins():
    o = {"enables_gfx1250.co": ENABLES_SRC,
         "enables_gfx950.co": CDNA4_ENABLES,
         "truncated.co": f"the first {TRUNCATED_BYTES:#x} bytes of enables_gfx1250.co",
         "empty.bin": "an empty file"}
    for p in o3_programs():
        o[f"o3_{p}.co"] = f"oracle/kernel/recordings5/{p}#0.json.gz device_elf"
    return o


def read_object(name):
    with open(os.path.join(OBJ_DIR, name + ".gz"), "rb") as fh:
        return gzip.decompress(fh.read())


def assemble(src, tmp):
    obj = os.path.join(tmp, "k.o")
    co = os.path.join(tmp, "k.co")
    subprocess.run([f"{LLVM_BIN}/clang", "-x", "assembler", "-target", "amdgcn-amd-amdhsa",
                    "-mcpu=gfx1250", "-c", "-o", obj, os.path.join(ROOT, src)], check=True)
    subprocess.run([f"{LLVM_BIN}/ld.lld", "-shared", "-o", co, obj], check=True)
    with open(co, "rb") as f:
        return f.read()


def cmd_objects(a):
    os.makedirs(OBJ_DIR, exist_ok=True)
    blobs = {}
    with tempfile.TemporaryDirectory() as tmp:
        blobs["enables_gfx1250.co"] = assemble(ENABLES_SRC, tmp)
    with open(os.path.join(ROOT, CDNA4_ENABLES), "rb") as fh:
        blobs["enables_gfx950.co"] = gzip.decompress(fh.read())
    blobs["truncated.co"] = blobs["enables_gfx1250.co"][:TRUNCATED_BYTES]
    blobs["empty.bin"] = b""
    for p in o3_programs():
        blobs[f"o3_{p}.co"] = bytes.fromhex(o3_recording(p)["launch"]["code"]["device_elf"])
    for f in os.listdir(OBJ_DIR):
        os.remove(os.path.join(OBJ_DIR, f))
    for n, b in sorted(blobs.items()):
        with open(os.path.join(OBJ_DIR, n + ".gz"), "wb") as f:
            f.write(lf.gz_bytes(b))
    print(f"objects: {len(blobs)} written to {os.path.relpath(OBJ_DIR, ROOT)}")


# ---------------------------------------------------------------------------------------------
# Fixtures

def fx(name, kernel, grid, wg, dims=1, obj="enables_gfx1250.co", kernarg=None, cluster=None,
       group=0, priv=0, note=""):
    f = lf.fx(name, obj, kernel, grid, wg, dims=dims, kernarg=kernarg, group=group, priv=priv,
              note=note)
    if cluster is not None:
        f["cluster"] = list(cluster)
    return f


def le(b, o, n):
    return int.from_bytes(b[o:o + n], "little")


def o3_fixture(prefix):
    """The first launch of an O3 corpus program, as kernelrec5 submitted it."""
    rec = o3_recording(prefix)
    launch = rec["launch"]
    pkt = bytes.fromhex(launch["dispatches"][0]["packet"])
    wg = [le(pkt, 4, 2), le(pkt, 6, 2), le(pkt, 8, 2)]
    cluster = None
    if pkt[0] == 0 and pkt[2] == 3:  # HSA_AMD_PACKET_TYPE_EXT_KERNEL_DISPATCH
        dims = pkt[3]
        cluster = [pkt[20], pkt[21], pkt[22]]
        counts = [le(pkt, 12, 4), le(pkt, 16, 2), le(pkt, 18, 2)]
        grid = [counts[d] * cluster[d] * wg[d] for d in range(3)]
    else:
        dims = le(pkt, 2, 2) & 3
        grid = [le(pkt, 12, 4), le(pkt, 16, 4), le(pkt, 20, 4)]
    priv, group, kernarg_addr = le(pkt, 24, 4), le(pkt, 28, 4), le(pkt, 40, 8)
    kernarg = next(m for m in launch["memory"] if m["role"] == "kernarg")
    bufs = [m for m in launch["memory"] if m["role"] not in ("code", "kernarg")]
    total = sum(len(m.get("bytes", "")) // 2 for m in bufs)
    note = f"first launch of the O3 program {prefix} ({launch['driver']})"
    buffers = []
    if total <= BUFFER_LIMIT:
        buffers = [{"address": m["addr"], "hex": m["bytes"]} for m in bufs if m.get("bytes")]
    else:
        note += f"; its {total}-byte buffers are left out (the launch state does not read them)"
    f = lf.fx(f"o3_{prefix}", f"o3_{prefix}.co", launch["code"]["kernel"], grid, wg, dims=dims,
              kernarg=lf.raw(kernarg["bytes"]), buffers=buffers, group=group, priv=priv,
              kernarg_address=f"0x{kernarg_addr:x}", note=note)
    if cluster is not None:
        f["cluster"] = cluster
    return f


def fixture_list():
    enables_kernarg = lf.raw(lf.words_hex(*[0x01010101 * (k + 1) for k in range(8)]))
    k8 = lf.raw("0000000000000000")
    k16 = lf.raw("00" * 16)
    syn = [
        fx("enables_all_3d", "enables_all", [20, 6, 3], [8, 4, 2], dims=3, kernarg=enables_kernarg,
           note="every assembler user SGPR, preload, ids x/y/z and info (TTMPs), 3 TID components, "
                "scratch, LDS, MODE; partial workgroups in x, y and z"),
        fx("enables_all_packet_segments", "enables_all", [16, 1, 1], [16, 1, 1],
           kernarg=enables_kernarg, group=8192, priv=96,
           note="packet group and private segment sizes above the descriptor's"),
        fx("multiwave", "multiwave", [400, 1, 1], [200, 1, 1], kernarg=k16,
           note="two 200-item workgroups: seven waves of 32, the last with 8 lanes"),
        fx("lds_full", "lds_full", [32, 1, 1], [32, 1, 1], kernarg=k8,
           note="the whole 320 KiB of a CU's LDS"),
        fx("lds_full_40wg", "lds_full", [40 * 32, 1, 1], [32, 1, 1], kernarg=k8,
           note="40 workgroups of 320 KiB LDS: one per CU, placement across shader engines"),
        fx("lds_over", "lds_over", [32, 1, 1], [32, 1, 1], kernarg=k8,
           note="admission: LDS capacity exceeded"),
        fx("wgid_x_only_2d", "wgid_x_only", [64, 3, 1], [32, 1, 1], dims=2, kernarg=k8,
           note="workgroup id x only on a 2-D grid; work-item ids x and y"),
        fx("dims1_grid_y3", "wgid_x_only", [64, 3, 1], [32, 1, 1], dims=1, kernarg=k8,
           note="one dimension: the y grid size is ignored"),
        fx("named_barriers", "named_barriers", [64, 1, 1], [64, 1, 1], kernarg=k8,
           note="three named barriers (COMPUTE_PGM_RSRC3)"),
        fx("vgpr_max", "vgpr_max", [128, 1, 1], [64, 1, 1], kernarg=k8,
           note="1024 VGPRs and 106 SGPRs per wave: VGPR blocks limit the waves per CU"),
        fx("scratch_waves", "scratch_waves", [3 * 128, 1, 1], [128, 1, 1], kernarg=k8,
           note="a 64-byte private segment over 12 waves: per-wave scratch slots"),
        fx("raw_legacy", "raw_legacy", [32, 1, 1], [32, 1, 1], kernarg=k8,
           note="KERNEL_CODE_PROPERTIES 0: the kernarg pointer in s[0:1]"),
        fx("raw_preload_bad", "raw_preload_bad", [32, 1, 1], [32, 1, 1], kernarg=lf.raw("00" * 32),
           note="kernarg preload past the user SGPRs: malformed"),
        fx("cluster_2x1x1", "enables_all", [4 * 32, 1, 1], [32, 1, 1], kernarg=enables_kernarg,
           cluster=[2, 1, 1], note="two clusters of two workgroups"),
        fx("cluster_2x2x2_3d", "enables_all", [4 * 8, 4 * 4, 2 * 2], [8, 4, 2], dims=3,
           kernarg=enables_kernarg, cluster=[2, 2, 2],
           note="a 4x4x2 workgroup grid in clusters of 2x2x2"),
        fx("cluster_16", "wgid_x_only", [32 * 32, 1, 1], [32, 1, 1], kernarg=k8, cluster=[16, 1, 1],
           note="the largest cluster: 16 workgroups"),
        fx("cluster_17", "wgid_x_only", [34 * 32, 1, 1], [32, 1, 1], kernarg=k8, cluster=[17, 1, 1],
           note="admission: a cluster of more than 16 workgroups"),
        fx("gfx950_object", "enables_all", [64, 1, 1], [64, 1, 1], obj="enables_gfx950.co",
           kernarg=enables_kernarg, note="a gfx950 object: no gfx1250 code object"),
        fx("missing_kernel", "no_such_kernel", [32, 1, 1], [32, 1, 1], kernarg=k8,
           note="the kernel descriptor is not in the object"),
        fx("truncated", "enables_all", [32, 1, 1], [32, 1, 1], obj="truncated.co", kernarg=k8,
           note="a truncated ELF"),
        fx("empty", "enables_all", [32, 1, 1], [32, 1, 1], obj="empty.bin", kernarg=k8,
           note="an empty file"),
    ]
    return syn + [o3_fixture(p) for p in o3_programs()]


def cmd_fixtures(a):
    doc = {"schema": "rjisa-launch-inputs/1", "target": "gfx1250", "config": CONFIG,
           "device": "mi455x", "objects": object_origins(), "fixtures": fixture_list()}
    with open(FIXTURES, "w") as fh:
        json.dump(doc, fh, indent=1, sort_keys=True)
        fh.write("\n")
    print(f"fixtures: {len(doc['fixtures'])} written to {os.path.relpath(FIXTURES, ROOT)}")


def load_fixtures():
    with open(FIXTURES) as fh:
        return json.load(fh)


# ---------------------------------------------------------------------------------------------
# Records

def exporter_args(f, obj, cfg, out):
    a = lf.exporter_args(f, obj, cfg, out) + ["--target", "gfx1250"]
    if "cluster" in f:
        a += ["--cluster", ",".join(map(str, f["cluster"]))]
    return a


def record_one(f, objects_dir, exporter, cfg, records):
    obj = os.path.join(objects_dir, f["code_object"])
    with tempfile.TemporaryDirectory() as out:
        p = subprocess.run([exporter] + exporter_args(f, obj, cfg, out), capture_output=True,
                           text=True, timeout=1800)
        lj = os.path.join(out, "launch.json")
        if not os.path.exists(lj):
            return f["name"], f"no launch.json (exit {p.returncode}): {p.stderr[-400:]}"
        with open(lj) as fh:
            launch = json.load(fh)
        launch["inputs"]["kernel_object_path"] = f["code_object"]
        launch["inputs"]["config_path"] = CONFIG
        mb = os.path.join(out, "memory.bin")
        memory = lf.read_pages(mb) if os.path.exists(mb) else []
    rec = {"schema": "rjisa-launch-record/1", "fixture": f["name"],
           "fixture_sha256": sha256_bytes(lf.canon(f).encode()),
           "object_sha256": lf.sha256_file(obj), "exit_code": p.returncode, "launch": launch,
           "memory": memory}
    with open(os.path.join(records, f["name"] + ".json.gz"), "wb") as fh:
        fh.write(lf.gz_bytes((lf.canon(rec) + "\n").encode()))
    return f["name"], None


def unpack(out):
    os.makedirs(out, exist_ok=True)
    man = load_manifest()
    for n in object_origins():
        b = read_object(n)
        want = man["objects"].get(n, {}).get("sha256") if man else None
        if want is not None and sha256_bytes(b) != want:
            sys.exit(f"unpack: {n}: digest differs from the manifest")
        with open(os.path.join(out, n), "wb") as fh:
            fh.write(b)


def cmd_unpack(a):
    unpack(a.out)
    print(f"unpack: {len(object_origins())} objects in {a.out}")


def cmd_record(a):
    os.makedirs(a.records, exist_ok=True)
    doc = load_fixtures()
    cfg = os.path.join(RJ, CONFIG)
    with tempfile.TemporaryDirectory() as objs:
        unpack(objs)
        with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
            futs = [ex.submit(record_one, f, objs, a.exporter, cfg, a.records)
                    for f in doc["fixtures"]]
            bad = [r for r in (x.result() for x in futs) if r[1]]
    for n, why in bad:
        print(f"record: {n}: {why}")
    print(f"record: {len(doc['fixtures']) - len(bad)}/{len(doc['fixtures'])} records in {a.records}")
    sys.exit(1 if bad else 0)


# ---------------------------------------------------------------------------------------------
# Manifest

def load_manifest():
    if not os.path.exists(MANIFEST):
        return None
    with open(MANIFEST) as fh:
        return json.load(fh)


def current(records, build_json):
    doc = load_fixtures()
    m = {"schema": "rjisa-launch-manifest/1", "target": "gfx1250",
         "exporter": {"source": EXPORTER_SRC,
                      "source_sha256": lf.sha256_file(os.path.join(ROOT, EXPORTER_SRC))},
         "config": {"path": CONFIG, "sha256": lf.sha256_file(os.path.join(RJ, CONFIG))},
         "objects": {n: {"origin": o, "sha256": sha256_bytes(read_object(n))}
                     for n, o in object_origins().items()},
         "fixtures": {"path": os.path.relpath(FIXTURES, ROOT), "sha256": lf.sha256_file(FIXTURES),
                      "count": len(doc["fixtures"])}}
    if build_json:
        with open(build_json) as fh:
            b = json.load(fh)
        m["exporter"].update(rocjitsu_build_id=b["rocjitsu_build_id"], compiler=b["compiler_version"])
    if records:
        m["records"] = {f["name"]: lf.record_summary(os.path.join(records, f["name"] + ".json.gz"))
                        for f in doc["fixtures"]}
    return m


def cmd_manifest(a):
    m = current(a.records, a.build_json)
    with open(MANIFEST, "w") as fh:
        json.dump(m, fh, indent=1, sort_keys=True)
        fh.write("\n")
    print(f"manifest: written {os.path.relpath(MANIFEST, ROOT)}")


def cmd_check(a):
    want = load_manifest()
    if want is None:
        sys.exit("check: no manifest")
    if load_fixtures()["fixtures"] != fixture_list():
        sys.exit("check: oracle/launch/fixtures_cdna5.json does not regenerate identically")
    have = current(a.records, a.build_json)
    bad = [k for k in ("schema", "target", "config", "objects", "fixtures")
           if want.get(k) != have.get(k)]
    if want["exporter"]["source_sha256"] != have["exporter"]["source_sha256"]:
        bad.append("exporter source")
    if a.build_json and want["exporter"] != have["exporter"]:
        bad.append("exporter build (rocjitsu build id or compiler)")
    if a.records and want.get("records") != have.get("records"):
        diff = sorted(n for n in set(want.get("records", {})) | set(have["records"])
                      if want.get("records", {}).get(n) != have["records"].get(n))
        bad.append(f"records {diff[:8]}")
    extra = sorted(set(os.listdir(OBJ_DIR)) - {n + ".gz" for n in object_origins()})
    if extra:
        bad.append(f"unlisted object files {extra}")
    if a.records:
        names = {f["name"] + ".json.gz" for f in load_fixtures()["fixtures"]}
        extra = sorted(set(os.listdir(a.records)) - names)
        if extra:
            bad.append(f"unlisted record files {extra}")
    if bad:
        sys.exit("check: manifest differs: " + "; ".join(bad))
    print("check: gfx1250 launch manifest matches" + (" (records)" if a.records else ""))


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("objects")
    sub.add_parser("fixtures")
    p = sub.add_parser("unpack")
    p.add_argument("--out", required=True)
    p = sub.add_parser("record")
    p.add_argument("--exporter", required=True)
    p.add_argument("--records", required=True)
    p.add_argument("--jobs", type=int, default=6)
    p = sub.add_parser("manifest")
    p.add_argument("--records", required=True)
    p.add_argument("--build-json", required=True)
    p = sub.add_parser("check")
    p.add_argument("--records")
    p.add_argument("--build-json")
    a = ap.parse_args()
    {"objects": cmd_objects, "fixtures": cmd_fixtures, "unpack": cmd_unpack, "record": cmd_record,
     "manifest": cmd_manifest, "check": cmd_check}[a.cmd](a)


if __name__ == "__main__":
    main()
