#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate RjIsa/Mem/Gen/Cdna4Meta.lean: the issue metadata of every cdna4 memory class.

For each class of inventory/isa/cdna4/forms.jsonl with a memory request, read its generated
constructor (`constructor` path:line under $RJ) and extract the three calls the compute unit reads
at issue:

* set_memory_issue_info(...)   -> counter obligations (counter, completion class, increment) and
                                  exec_masked
* set_amdgpu_operation(...)    -> amdgpu::Operation enumerator value (operations.h)
* set_amdgpu_memory(addr, ...) -> amdgpu::MemoryAddressing enumerator value

The arguments may select by the encoding's `seg` (FLAT) or `gds` (DS) field with C++ conditional
expressions; they are evaluated for every field value (`seg` 0..3, `gds` 0..1).

Usage: gen_mem_meta.py RJ [--check]   (RJ: the pinned rocjitsu source tree)
"""
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(ROOT, "RjIsa/Mem/Gen/Cdna4Meta.lean")
FORMS = os.path.join(ROOT, "inventory/isa/cdna4/forms.jsonl")
PREFIX = "emulation/rocjitsu/"

COUNTERS = ["VMCNT", "LGKMCNT", "EXPCNT", "VSCNT", "LOADCNT", "STORECNT", "DSCNT", "KMCNT",
            "TENSORCNT", "ASYNCCNT", "SAMPLECNT", "BVHCNT"]
LEAN_COUNTER = {c: c.lower() for c in COUNTERS}
CLASSES = ["UNCLASSIFIED", "VMEM", "LDS", "GDS", "ASYNC_LOAD", "ASYNC_STORE", "TENSOR", "UNORDERED"]
ADDRESSING = ["None", "Scalar", "Flat", "Global", "Scratch", "Buffer", "TypedBuffer", "Image",
              "Lds", "Gds", "DirectLds", "Tensor", "Cluster"]


def enum_values(path, name):
    text = open(path).read()
    m = re.search(r"enum class " + name + r"\s*:\s*\w+\s*\{(.*?)\};", text, re.S)
    if not m:
        raise SystemExit(f"{path}: no enum {name}")
    out, nxt = {}, 0
    for item in m.group(1).split(","):
        item = re.sub(r"//.*", "", item).strip()
        if not item:
            continue
        if "=" in item:
            k, v = (x.strip() for x in item.split("=", 1))
            nxt = int(v, 0)
        else:
            k = item
        out[k] = nxt
        nxt += 1
    return out


def ctor_body(path, line):
    lines = open(path).read().split("\n")
    i = line - 1
    body = []
    depth = 0
    started = False
    while i < len(lines):
        s = lines[i]
        body.append(s)
        depth += s.count("{") - s.count("}")
        if "{" in s:
            started = True
        if started and depth == 0 and s.startswith("}"):
            break
        i += 1
    return "\n".join(body), i + 1


def call_args(body, fn):
    m = re.search(re.escape(fn) + r"\(", body)
    if not m:
        return None
    i = m.end()
    depth = 1
    j = i
    while depth:
        if body[j] == "(":
            depth += 1
        elif body[j] == ")":
            depth -= 1
        j += 1
    return re.sub(r"\s+", " ", body[i:j - 1]).strip()


class Expr:
    """A tiny evaluator for the constructor arguments: C++ conditionals on `inst_.seg`/`inst_.gds`,
    braces, calls and names. `ev` returns a nested Python structure."""

    TOK = re.compile(r"\s*(::|\?|:|\(|\)|\{|\}|,|==|!=|[A-Za-z_][A-Za-z0-9_]*(?:::[A-Za-z_][A-Za-z0-9_]*)*|\d+|\.)")

    def __init__(self, s):
        self.t = []
        pos = 0
        s = s.strip()
        while pos < len(s):
            m = self.TOK.match(s, pos)
            if not m:
                raise ValueError(f"bad token at {s[pos:pos + 20]!r}")
            self.t.append(m.group(1))
            pos = m.end()
        self.i = 0

    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None

    def take(self, x=None):
        v = self.peek()
        if x is not None and v != x:
            raise ValueError(f"expected {x} got {v} in {' '.join(self.t)}")
        self.i += 1
        return v

    def parse_list(self, end):
        items = []
        while self.peek() != end:
            items.append(self.parse_cond())
            if self.peek() == ",":
                self.take(",")
        self.take(end)
        return items

    def parse_cond(self):
        c = self.parse_atom()
        if self.peek() in ("==", "!="):
            op = self.take()
            rhs = self.take()
            c = ("cmp", c, op, int(rhs))
        if self.peek() == "?":
            self.take("?")
            a = self.parse_cond()
            self.take(":")
            b = self.parse_cond()
            return ("ite", c, a, b)
        return c

    def parse_atom(self):
        v = self.take()
        if v == "(":
            e = self.parse_cond()
            self.take(")")
            return e
        if v == "{":
            return ("brace", self.parse_list("}"))
        if v == "inst_" and self.peek() == ".":
            self.take(".")
            return ("field", self.take())
        if v.isdigit():
            return ("num", int(v))
        if self.peek() == "{":
            self.take("{")
            return ("call", v, self.parse_list("}"))
        if self.peek() == "(":
            self.take("(")
            return ("call", v, self.parse_list(")"))
        return ("name", v)

    def parse_all(self):
        out = []
        while self.peek() is not None:
            out.append(self.parse_cond())
            if self.peek() == ",":
                self.take(",")
        return out


def ev(e, env):
    k = e[0]
    if k == "ite":
        return ev(e[2], env) if ev(e[1], env) else ev(e[3], env)
    if k == "cmp":
        lhs = ev(e[1], env)
        return lhs == e[3] if e[2] == "==" else lhs != e[3]
    if k == "field":
        return env[e[1]]
    if k == "num":
        return e[1]
    if k == "brace":
        return [ev(x, env) for x in e[1]]
    if k == "call":
        return (e[1], [ev(x, env) for x in e[2]])
    return e[1]


def last(name):
    return name.split("::")[-1]


def obligations(v):
    """Evaluated set_memory_issue_info arguments -> ([(counter, class, inc)], exec_masked)."""
    lst = v[0]
    exec_masked = True
    if len(v) > 1:
        exec_masked = {"true": True, "false": False}[v[1]]
    out = []
    for o in lst:
        if isinstance(o, tuple) and last(o[0]) == "MemoryCounterObligation":
            args = o[1]
            if not args:
                continue
            counter, cls = last(args[0]), last(args[1])
            inc = args[2] if len(args) > 2 else 1
            out.append((counter, cls, inc))
        else:
            raise ValueError(f"obligation {o}")
    return out, exec_masked


def main():
    rj = sys.argv[1]
    check = "--check" in sys.argv
    ops = enum_values(os.path.join(rj, "lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/shared/operations.h"), "Operation")
    rows = []
    for line in open(FORMS):
        j = json.loads(line)
        if j["memory"] is None:
            continue
        path, ln = j["constructor"].rsplit(":", 1)
        assert path.startswith(PREFIX)
        full = os.path.join(rj, path[len(PREFIX):])
        body, end = ctor_body(full, int(ln))
        fam = j["encoding"]
        field = "seg" if fam == "FLAT" else ("gds" if fam == "DS" else None)
        values = [0, 1, 2] if field == "seg" else ([0, 1] if field == "gds" else [0])
        args = {fn: call_args(body, fn) for fn in
                ("set_memory_issue_info", "set_amdgpu_operation", "set_amdgpu_memory")}
        per = []
        for val in values:
            env = {"seg": val, "gds": val}
            info = obligations([ev(x, env) for x in Expr(args["set_memory_issue_info"]).parse_all()])
            op = last(ev(Expr(args["set_amdgpu_operation"]).parse_all()[0], env))
            mem = [ev(x, env) for x in Expr(args["set_amdgpu_memory"]).parse_all()]
            per.append((ops[op], ADDRESSING.index(last(mem[0])), info))
        rows.append((j["id"], j["class"], fam, field, per, path, int(ln), end))
    out = render(rows)
    if check:
        cur = open(OUT).read() if os.path.exists(OUT) else ""
        if cur != out:
            print(f"{OUT} is stale; run tools/mem/gen_mem_meta.py $RJ")
            return 1
        print(f"gen_mem_meta: {len(rows)} classes, up to date")
        return 0
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    open(OUT, "w").write(out)
    print(f"gen_mem_meta: wrote {len(rows)} classes to {OUT}")
    return 0


def lean_obl(o):
    counter, cls, inc = o
    return f"⟨.{LEAN_COUNTER[counter]}, .{cls.lower() if cls != 'ASYNC_LOAD' else 'asyncLoad'}, {inc}⟩".replace(
        ".async_store", ".asyncStore")


def lean_variant(v):
    op, addr, (obls, masked) = v
    return f"⟨{op}, .{ADDRESSING[addr][0].lower() + ADDRESSING[addr][1:]}, [{', '.join(lean_obl(o) for o in obls)}], {'true' if masked else 'false'}⟩"


def render(rows):
    o = []
    o.append("-- SPDX-License-Identifier: MIT")
    o.append("-- Generated by tools/mem/gen_mem_meta.py from the pinned generated cdna4 constructors; do not edit.")
    o.append("import RjIsa.Mem.Meta")
    o.append("")
    o.append("/-!")
    o.append("# Issue metadata of the cdna4 memory classes")
    o.append("")
    o.append("`Cdna4Meta.classMeta k` is class `k`'s `ClassMeta`: its `set_memory_issue_info`,")
    o.append("`set_amdgpu_operation` and `set_amdgpu_memory` arguments, per value of the field they select by")
    o.append("(`seg` for FLAT, `gds` for DS). One `Upstream:` line per constructor.")
    o.append("")
    for r in rows:
        o.append(f"Upstream: emulation/rocjitsu/{r[5][len(PREFIX):]}:{r[6]}-{r[7]} @ e74d2436")
    o.append("-/")
    o.append("")
    o.append("namespace RjIsa.Mem.Gen.Cdna4Meta")
    o.append("")
    o.append("open RjIsa.Mem")
    o.append("")
    o.append("/-- The memory classes' issue metadata (`none`: not a memory class). -/")
    o.append("def classMeta : Nat → Option ClassMeta")
    for (cid, cname, fam, field, per, _, _, _) in rows:
        sel = {"seg": ".seg", "gds": ".gds", None: ".none"}[field]
        vs = ", ".join(lean_variant(v) for v in per)
        o.append(f"  | {cid} => some ⟨{sel}, #[{vs}]⟩ -- {cname}")
    o.append("  | _ => none")
    o.append("")
    o.append(f"/-- The number of memory classes. -/")
    o.append(f"def count : Nat := {len(rows)}")
    o.append("")
    o.append("end RjIsa.Mem.Gen.Cdna4Meta")
    return "\n".join(o) + "\n"


if __name__ == "__main__":
    sys.exit(main())
