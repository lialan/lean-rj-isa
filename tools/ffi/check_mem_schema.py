#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the memory request record schema of ffi/include/rjisa_wire.hpp (kVectorMemFields,
kScalarMemFields) and of the Lean encoder RjIsaFfi/Mem.lean (vectorSchema, scalarSchema) against
RjIsaTest/O1/MemCompare.lean (vectorFields, scalarFields): same keys in the same order, the
encoding each field kind maps to, the rule, and (C++) object nullability and size (docs/ffi.md,
"Memory requests")."""

import argparse
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]

# MemField.Kind -> wire encoding (object members: their byte size, None when variable).
SCALAR_ENC = {
    "hex64": ("U64", 8), "nat": ("U64", 8), "int": ("I64", 8), "hex32": ("U32", 4),
    "bool": ("Bool", 1), "atomicOp": ("AtomicOp", 1), "optHex64": ("OptU64", None),
    "optHex32": ("OptU32", None), "bytes": ("Bytes", None), "hex64List": ("U64List", None),
    "strList": ("StrList", None), "natList": (None, None), "natTriples": (None, None),
}
ELEMS_ENC = {("64", "16"): "Lanes64", ("64", "8"): "Lanes32", ("64", "2"): "Lanes8",
             ("16", "8"): "Words16"}


def lean_members(text):
    out = {}
    for m in re.finditer(r"def (\w+) : List Member :=\s*\[(.*?)\]\n", text, re.S):
        out[m.group(1)] = re.findall(r'⟨"(\w+)", \.(\w+)⟩', m.group(2))
    return out


def lean_fields(text, name, members):
    m = re.search(r"def " + name + r" : List Field := \[(.*?)\]\n", text, re.S)
    if not m:
        sys.exit(f"{name} not found in MemCompare.lean")
    body = m.group(1)
    rows = []
    pat = re.compile(
        r'\{ key := "(?P<okey>\w+)", kind := \.obj (?P<mem>\w+) (?P<null>true|false)'
        r'(?:, rule := \.(?P<orule>\w+))? \}'
        r'|lanes "(?P<lkey>\w+)" (?P<ldig>\d+)'
        r'|s "(?P<skey>\w+)" (?:\(\.elems \(some (?P<ecount>\d+)\) (?P<edig>\d+)\)|\.(?P<kind>\w+))'
        r'(?: \.(?P<srule>pipeline|exact))?')
    for t in pat.finditer(body):
        if t.group("okey"):
            mem = members[t.group("mem")]
            sizes = [SCALAR_ENC[k][1] for _, k in mem]
            size = 0 if any(x is None for x in sizes) else sum(sizes)
            rows.append((t.group("okey"), "Object", (t.group("orule") or "exact") == "exact",
                         t.group("null") == "true", size))
        elif t.group("lkey"):
            rows.append((t.group("lkey"), ELEMS_ENC[("64", t.group("ldig"))], True, False, 0))
        else:
            enc = (ELEMS_ENC[(t.group("ecount"), t.group("edig"))] if t.group("ecount")
                   else SCALAR_ENC[t.group("kind")][0])
            rows.append((t.group("skey"), enc, (t.group("srule") or "exact") == "exact", False, 0))
    return rows


def cpp_fields(text, name):
    m = re.search(r"inline constexpr MemFieldInfo " + name + r"\[(\d+)\] = \{(.*?)\n\};", text, re.S)
    if not m:
        sys.exit(f"{name} not found in rjisa_wire.hpp")
    rows = [(k, e, x == "true", n == "true", int(b)) for k, e, x, n, b in re.findall(
        r'\{"(\w+)", kEnc(\w+), (true|false), (true|false), (\d+)\}', m.group(2))]
    if len(rows) != int(m.group(1)):
        sys.exit(f"{name}: {len(rows)} rows, declared {m.group(1)}")
    return rows


def ffi_lean_fields(text, name):
    m = re.search(r"def " + name + r" : Array \(String × Enc × Bool\) := #\[(.*?)\]\n", text,
                  re.S)
    if not m:
        sys.exit(f"{name} not found in RjIsaFfi/Mem.lean")
    return [(k, e[0].upper() + e[1:], x == "true")
            for k, e, x in re.findall(r'\("(\w+)", \.(\w+), (true|false)\)', m.group(1))]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", default=str(ROOT / "RjIsaTest/O1/MemCompare.lean"))
    ap.add_argument("--wire", default=str(ROOT / "ffi/include/rjisa_wire.hpp"))
    ap.add_argument("--encoder", default=str(ROOT / "RjIsaFfi/Mem.lean"))
    a = ap.parse_args()
    lean = pathlib.Path(a.lean).read_text()
    wire = pathlib.Path(a.wire).read_text()
    encoder = pathlib.Path(a.encoder).read_text()
    members = lean_members(lean)
    bad = 0
    for lname, cname, ename, count in (("vectorFields", "kVectorMemFields", "vectorSchema", 89),
                                       ("scalarFields", "kScalarMemFields", "scalarSchema", 16)):
        want = lean_fields(lean, lname, members)
        got = cpp_fields(wire, cname)
        enc = ffi_lean_fields(encoder, ename)
        want3 = [w[:3] for w in want]
        for i in range(max(len(want3), len(enc))):
            w = want3[i] if i < len(want3) else None
            g = enc[i] if i < len(enc) else None
            if w != g:
                print(f"{ename}[{i}]: MemCompare.lean {w}, RjIsaFfi/Mem.lean {g}")
                bad += 1
        print(f"{ename}: {len(enc)} fields")
        if len(want) != count:
            print(f"{lname}: parsed {len(want)} fields, expected {count}")
            bad += 1
        for i in range(max(len(want), len(got))):
            w = want[i] if i < len(want) else None
            g = got[i] if i < len(got) else None
            if w != g:
                print(f"{cname}[{i}]: MemCompare.lean {w}, rjisa_wire.hpp {g}")
                bad += 1
        print(f"{cname}: {len(got)} fields, {sum(1 for r in got if not r[2])} pipeline")
    if bad:
        print(f"FAIL: {bad} schema differences")
        return 1
    print("memory request schemas (C++ and Lean encoder) match MemCompare.lean")
    return 0


if __name__ == "__main__":
    sys.exit(main())
