#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate RjIsa/Mem/Cdna5/FlatSpec.lean: the cdna5 VGLOBAL, VFLAT and VSCRATCH class
descriptors (`RjIsa.Mem.Cdna5.Flat.Spec`) from the classes' `execute_impl` bodies as
`inventory/isa/cdna5/execspec.jsonl` records them.

Each body is classified into a shape (`Flat.Shape`) and its request fields; every assignment,
call and declaration of a body must be one the generic body (`Flat.Spec.run`) models, so a body
the descriptor does not describe fails the generator instead of producing a wrong row.

Usage: gen_flat_spec.py [--check]   (run from the repository root)
"""

import json
import re
import sys

OUT = "RjIsa/Mem/Cdna5/FlatSpec.lean"
FAMILIES = [("MEM_VGLOBAL", "vglobal", "global", "VGLOBAL"),
            ("MEM_VFLAT", "vflat", "flat", "VFLAT"),
            ("MEM_VSCRATCH", "vscratch", "scratch", "VSCRATCH")]
REV = "e74d2436"

MTYPE = "amdgpu::mtype_from_flags_gfx12(inst_.scope, inst_.th)"
RETURNS = "amdgpu::gfx12_atomic_returns(inst_.th)"
WAIT_ATOMIC = ("(amdgpu::gfx12_atomic_returns(inst_.th) ? amdgpu::WaitCounterType::LOADCNT : "
               "amdgpu::WaitCounterType::STORECNT)")
DST = ("wf.vgpr_alloc().base + *Isa::resolved_vgpr_offset(wf, vdst.opr_type_, "
       "vdst.encoding_value_, vdst.vgpr_msb_role())")
ATOMIC_OPS = {"SWAP": "swap", "CMPSWAP": "cmpswap", "ADD": "add", "SUB": "sub", "SMIN": "smin",
              "UMIN": "umin", "SMAX": "smax", "UMAX": "umax", "AND": "and", "OR": "or",
              "XOR": "xor", "INC": "inc", "DEC": "dec", "FMIN": "fmin", "FMAX": "fmax",
              "FADD": "fadd", "SUB_CLAMP": "subClamp", "COND_SUB": "condSub",
              "PK_ADD_F16": "pkAddF16", "PK_ADD_BF16": "pkAddBf16"}
SUB_MASKS = {"0x1": (1, 0), "0x3": (2, 0), "0x4": (1, 16), "0xc": (2, 16)}
KNOWN_LHS = {"d->dst_reg_base", "d->elem_size", "d->num_elems", "d->is_load",
             "d->wait_counter_type", "d->mtype", "d->non_temporal", "d->sign_extend", "d->d16_lo",
             "d->d16_hi", "d->atomic_op", "d->atomic_denorm_mode", "d->atomic_lds_denorm_mode",
             "d->atomic_legacy_minmax", "d->transpose", "d->request_force_l1_bypass",
             "d->cluster_multicast", "d->cluster_mcast_mask", "d->lds_dst", "d->lds_src",
             "d->lds_per_lane_addr", "d->lds_base"}


class GenError(Exception):
    pass


def classify(r):
    """The descriptor fields of one execspec record."""
    parts = r["parts"]
    cls = r["class"]
    dump = json.dumps(parts)
    assigns = {}
    calls = []
    for p in parts:
        if p["k"] == "assign":
            if p["lhs"] in assigns:
                raise GenError(f"{cls}: {p['lhs']} assigned twice")
            if p["lhs"] not in KNOWN_LHS or p["op"] != "=":
                raise GenError(f"{cls}: unmodeled assignment {p['lhs']} {p['op']}")
            assigns[p["lhs"]] = re.sub(r"\s+", " ", p["rhs"])
        elif p["k"] == "call":
            calls.append(p["fn"])
    if assigns.get("d->mtype") != MTYPE or assigns.get("d->non_temporal") != "0":
        raise GenError(f"{cls}: unexpected mtype or non_temporal")
    for k in ("d->atomic_denorm_mode", "d->atomic_lds_denorm_mode"):
        if k in assigns and assigns[k] != "3":
            raise GenError(f"{cls}: {k} = {assigns[k]}")
    elem = int(assigns["d->elem_size"])
    num_s = assigns["d->num_elems"]
    num = 32 if num_s == "amdgpu::kBlockDwordCount" else int(num_s)
    is_load = assigns["d->is_load"]
    wait = assigns["d->wait_counter_type"]
    addtid = any(p["k"] == "block" for p in parts)

    if "d->set_block_dword_mask" in calls:
        shape = "loadBlock" if is_load == "true" else "storeBlock"
        if '"wf.m0()"' not in dump:
            raise GenError(f"{cls}: block mask not M0")
    elif addtid:
        shape = "loadAddtid" if is_load == "true" else "storeAddtid"
        if "read_scalar64(saddr)" not in dump:
            raise GenError(f"{cls}: addtid base not SADDR")
    elif "d->lds_src" in assigns:
        m = re.findall(r"async_lds_lane_source\(inst_, wf, lane_lds_addr, (\d+)\)", dump)
        if len(set(m)) != 1:
            raise GenError(f"{cls}: async store size")
        shape = f"(.asyncStore {m[0]})"
    elif "d->lds_dst" in assigns:
        m = re.findall(r"async_lds_lane_address\(inst_, wf, lane_lds_addr, (\d+)\)", dump)
        if len(set(m)) != 1:
            raise GenError(f"{cls}: async load size")
        shape = f"(.asyncLoad {m[0]})"
        if assigns.get("d->lds_base") != "wf.lds_base()":
            raise GenError(f"{cls}: lds_base")
    elif is_load == RETURNS:
        regs = sorted(set(int(k) for k in re.findall(
            r"RegisterAccess\(cu\)\.read_vgpr\(data_base \+ (\d+), lane\)", dump)))
        if regs != list(range(len(regs))) or not regs:
            raise GenError(f"{cls}: atomic data registers {regs}")
        shape = f"(.atomic {len(regs)})"
    elif is_load == "true":
        shape = "load"
    elif is_load == "false":
        m = re.findall(r"read_vgpr_region\(data_base, (\d+), exec(?:, (0x[0-9a-f]+))?\)", dump)
        if len(m) != 1:
            raise GenError(f"{cls}: store data region {m}")
        n, mask = m[0]
        if mask:
            if n != "1" or mask not in SUB_MASKS:
                raise GenError(f"{cls}: sub-dword region {m}")
            b, sh = SUB_MASKS[mask]
            if b != elem or (sh == 16) != (">>=" in dump and '"16"' in dump):
                raise GenError(f"{cls}: sub-dword store bytes/shift")
            shape = f"(.storeSub {b} {sh})"
        else:
            if "copy_dwords_lane_major" not in dump or int(n) * 4 != elem * num:
                raise GenError(f"{cls}: region store")
            shape = f"(.store {n})"
    else:
        raise GenError(f"{cls}: is_load {is_load}")

    async_ = shape.startswith("(.async")
    if async_:
        want_wait = "amdgpu::WaitCounterType::ASYNCCNT"
    elif shape.startswith("(.atomic"):
        want_wait = WAIT_ATOMIC
    elif is_load == "true":
        want_wait = "amdgpu::WaitCounterType::LOADCNT"
    else:
        want_wait = "amdgpu::WaitCounterType::STORECNT"
    if wait != want_wait:
        raise GenError(f"{cls}: wait counter {wait}")
    sets_dst = shape in ("load", "loadBlock", "loadAddtid") or shape.startswith("(.atomic")
    if ("d->dst_reg_base" in assigns) != sets_dst or (sets_dst and assigns["d->dst_reg_base"] != DST):
        raise GenError(f"{cls}: dst_reg_base")
    if not addtid and "flat_calculate_addresses" not in calls:
        raise GenError(f"{cls}: no address calculation")
    if shape.startswith("(.async") and int(re.findall(r"\d+", shape)[0]) != elem * num:
        raise GenError(f"{cls}: async size")
    if ("d->lds_per_lane_addr" in assigns) != async_:
        raise GenError(f"{cls}: lds_per_lane_addr")

    fields = []
    for k, name in (("d->sign_extend", "signExtend"), ("d->d16_lo", "d16Lo"),
                    ("d->d16_hi", "d16Hi"), ("d->request_force_l1_bypass", "forceL1Bypass"),
                    ("d->cluster_multicast", "cluster")):
        if k in assigns:
            if assigns[k] != "true":
                raise GenError(f"{cls}: {k}")
            fields.append(f"{name} := true")
    if "d->cluster_multicast" in assigns:
        if assigns.get("d->cluster_mcast_mask") != "wf.m0() & amdgpu::kClusterMulticastMask":
            raise GenError(f"{cls}: cluster mask")
    elif "d->cluster_mcast_mask" in assigns:
        raise GenError(f"{cls}: cluster mask without multicast")
    if "d->atomic_op" in assigns:
        op = assigns["d->atomic_op"].removeprefix("amdgpu::AtomicOp::")
        fields.append(f"atomicOp := .{ATOMIC_OPS[op]}")
        if not shape.startswith("(.atomic"):
            raise GenError(f"{cls}: atomic op on a non-atomic shape")
    elif shape.startswith("(.atomic"):
        raise GenError(f"{cls}: atomic shape without op")
    if "d->atomic_legacy_minmax" in assigns:
        if assigns["d->atomic_legacy_minmax"] != "false":
            raise GenError(f"{cls}: legacy minmax")
        fields.append("legacyMinmax := false")
    if "d->transpose" in assigns:
        t = int(assigns["d->transpose"])
        if "report_undefined_behavior" not in dump or t == 0:
            raise GenError(f"{cls}: transpose check")
        fields.append(f"transpose := {t}")
    elif "report_undefined_behavior" in dump:
        raise GenError(f"{cls}: undefined-behavior report without transpose")
    if async_ and shape.startswith("(.asyncStore"):
        for needle in ("per_lane_lds_addr.fill", "per_lane_lds_src_bytes.fill", "lds.read"):
            if needle not in dump:
                raise GenError(f"{cls}: async store {needle}")
    shape_lean = shape if shape.startswith("(") else "." + shape
    return elem, num, shape_lean, fields


def wrap(head, items, tail, indent, width=100):
    """`head` and the comma-separated `items`, then `tail`, in lines of at most `width`."""
    lines = []
    cur = head
    for k, it in enumerate(items):
        piece = it + (", " if k + 1 < len(items) else tail)
        if len(cur) + len(piece.rstrip()) > width and cur.strip():
            lines.append(cur.rstrip())
            cur = indent
        cur += piece
    lines.append(cur)
    return lines


def main():
    check = "--check" in sys.argv[1:]
    fams = json.load(open("inventory/isa/cdna5/families.json"))["classes"]
    names = {}
    for line in open("inventory/isa/cdna5/forms.jsonl"):
        f = json.loads(line)
        if f["display"]:
            names[f["id"]] = f["display"][0]
    spec = {}
    for line in open("inventory/isa/cdna5/execspec.jsonl"):
        r = json.loads(line)
        spec[r["id"]] = r
    out = ["-- SPDX-License-Identifier: MIT",
           "-- Generated by tools/mem2/gen_flat_spec.py from inventory/isa/cdna5/execspec.jsonl; "
           "do not edit.",
           "import RjIsa.Mem.Cdna5.Flat",
           "",
           "/-!",
           "# cdna5 VGLOBAL, VFLAT and VSCRATCH class descriptors (generated)",
           "",
           "One `RjIsa.Mem.Cdna5.Flat.Spec` per class of the three encodings, classified from the",
           "class's `execute_impl` as `inventory/isa/cdna5/execspec.jsonl` records it",
           "(`tools/mem2/gen_flat_spec.py`; every assignment, call and data read of a body is one",
           "the generic body `Flat.Spec.run` models, or the generator fails). The family tables",
           "(`RjIsa/Exec/Families/Cdna5/Mem{Vglobal,Vflat,Vscratch}.lean`) map these to forms.",
           "-/",
           "",
           "namespace RjIsa.Mem.Cdna5.Flat",
           ""]
    for fam, ident, seg, title in FAMILIES:
        ids = sorted(int(k) for k, v in fams.items() if v == fam)
        rows = []
        cites = []
        for i in ids:
            r = spec[i]
            if r["body"] != "impl":
                raise GenError(f"{r['class']}: body {r['body']}")
            elem, num, shape, fields = classify(r)
            items = [f"name := \"{names[i]}\"", f"seg := .{seg}", f"shape := {shape}",
                     f"elemSize := {elem}", f"numElems := {num}"] + fields
            rows.append(f"  | {i} => some {{")
            rows.extend(wrap("      ", items, " }", "      "))
            cites.append(f"Upstream: {r['upstream']} @ {REV}")
        out.append(f"/-- The {title} classes: class id to descriptor, from each class's "
                   "`execute_impl`.")
        out.append("")
        out.extend(cites[:-1])
        out.append(cites[-1] + " -/")
        out.append(f"def {ident} : Nat → Option Spec")
        out.extend(rows)
        out.append("  | _ => none")
        out.append("")
        out.append(f"/-- The class ids `{ident}` covers. -/")
        out.extend(wrap(f"def {ident}Classes : List Nat := [", [str(i) for i in ids], "]", "  "))
        out.append("")
    out.append("end RjIsa.Mem.Cdna5.Flat")
    text = "\n".join(out) + "\n"
    if check:
        if open(OUT).read() != text:
            print(f"{OUT} is out of date", file=sys.stderr)
            return 1
        return 0
    with open(OUT, "w") as fh:
        fh.write(text)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except GenError as e:
        print(f"gen_flat_spec: {e}", file=sys.stderr)
        sys.exit(2)
