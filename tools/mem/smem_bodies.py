#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Check the SMEM class bodies against upstream (U-ADDR SMEM, docs/memory.md).

Every MEM_SMEM `execute_impl` in generated/cdna4/smem_exec.cpp must be one of three templates
(load, store, atomic) up to whitespace, with its dword count and, for atomics, the operation and
the data width (2n for CMPSWAP). The Lean side must agree class by class:

* RjIsa/Exec/Hand/Cdna4/Mem/Smem.lean: one `def <body> (c : WaveConfig) (i : SmemFields) : Body`
  per class, citing the class's `execute_impl` lines, on `smemLoad c n i`, `smemStore c n i` or
  `smemAtomic c .<op> n w i`;
* RjIsa/Exec/Families/MemSmem.lean: one `table` arm per class with the lower-case mnemonic and that
  body, and `classes` = every MEM_SMEM class.

usage: tools/mem/smem_bodies.py <rocjitsu root> [<lean root>]   (run from the repository root;
the Lean files are read under <lean root>, default ".")
"""
import json
import re
import sys

PREFIX = "emulation/rocjitsu/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/"
OPS = ["SWAP", "CMPSWAP", "ADD", "SUB", "SMIN", "UMIN", "SMAX", "UMAX", "AND", "OR", "XOR", "INC",
       "DEC"]


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


def tail():
    return ("auto address = smem_calculate_address(inst_, wf, d.get()); "
            "if (!address) { return; } d->addr = *address; set_data(std::move(d));")


def load_t(n):
    return (f"auto dst_register = amdgpu::resolve_scalar_destination_range(wf, inst_.sdata, {n}u); "
            "if (!dst_register) { return; } "
            "std::unique_ptr<amdgpu::ScalarMemState> d = acquire_data<amdgpu::ScalarMemState>(); "
            "d->dst_register = *dst_register; "
            f"d->num_dwords = {n}; d->elem_size = 4; d->sign_extend = false; d->is_load = true; "
            "d->wait_counter_type = amdgpu::WaitCounterType::LGKMCNT; "
            "d->mtype = amdgpu::mtype_from_flags_gfx9(inst_.glc); " + tail())


def store_t(n):
    return ("std::unique_ptr<amdgpu::ScalarMemState> d = acquire_data<amdgpu::ScalarMemState>(); "
            f"d->num_dwords = {n}; d->is_load = false; "
            "d->wait_counter_type = amdgpu::WaitCounterType::LGKMCNT; "
            "d->mtype = amdgpu::mtype_from_flags_gfx9(inst_.glc); "
            "const uint32_t sdata_sel = inst_.sdata; "
            f"auto src_register = amdgpu::resolve_scalar_register_range(wf, sdata_sel, {n}u); "
            "if (!src_register) { return; } "
            f"for (uint32_t i = 0; i < {n}; ++i) {{ "
            "d->store_data[i] = amdgpu::read_scalar_register(wf, *src_register, i); } " + tail())


def atomic_t(op, n, w):
    s = (f"auto data_register = amdgpu::resolve_scalar_register_range(wf, inst_.sdata, {w}u); "
         "if (!data_register) { return; } "
         "std::unique_ptr<amdgpu::ScalarMemState> d = acquire_data<amdgpu::ScalarMemState>(); "
         "d->dst_register = amdgpu::scalar_write_range(wf, *data_register); ")
    if w != n:
        s += f"d->dst_register.width = {n}; "
    s += (f"d->num_dwords = {n}; d->elem_size = {4 * n}; d->atomic_op = amdgpu::AtomicOp::{op}; "
          "d->is_load = inst_.glc != 0; d->mtype = amdgpu::Mtype::UC; ")
    for k in range(w):
        s += f"d->store_data[{k}] = amdgpu::read_scalar_register(wf, *data_register, {k}); "
    return s + "d->wait_counter_type = amdgpu::WaitCounterType::LGKMCNT; " + tail()


def templates():
    t = {}
    for n in (1, 2, 4, 8, 16):
        t[norm(load_t(n))] = f"smemLoad c {n} i"
        t[norm(store_t(n))] = f"smemStore c {n} i"
    for op in OPS:
        for n in (1, 2):
            w = 2 * n if op == "CMPSWAP" else n
            t[norm(atomic_t(op, n, w))] = f"smemAtomic c .{op.lower()} {n} {w} i"
    return t


def main():
    rj = sys.argv[1]
    root = sys.argv[2] if len(sys.argv) > 2 else "."
    fam = json.load(open("inventory/isa/cdna4/families.json"))["classes"]
    forms = [json.loads(l) for l in open("inventory/isa/cdna4/forms.jsonl")]
    ids = sorted(int(k) for k, v in fam.items()
                 if (v if isinstance(v, str) else v.get("family")) == "MEM_SMEM")
    src = open(f"{rj}/lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna4/smem_exec.cpp"
               ).read().split("\n")
    hand = open(f"{root}/RjIsa/Exec/Hand/Cdna4/Mem/Smem.lean").read()
    famsrc = open(f"{root}/RjIsa/Exec/Families/MemSmem.lean").read()
    tmpl = templates()
    defs = {m.group(2): (m.group(1), m.group(3).strip()) for m in re.finditer(
        r"Upstream: (\S+) @ [0-9a-f]+ -/\ndef (\w+) \(c : WaveConfig\) \(i : SmemFields\) : "
        r"Body :=\s*(.+)", hand)}
    arms = {int(m.group(1)): (m.group(2), m.group(3)) for m in re.finditer(
        r"\| (\d+) => some \{\s*name := \"([^\"]+)\", isValu := false, isSalu := false, "
        r"vskip := false\s*body := fun c i _ _ => (\w+) c \(smemFields i\) \}", famsrc)}
    m = re.search(r"def classes : List Nat :=\s*\[([^\]]*)\]", famsrc)
    listed = [int(x) for x in m.group(1).split(",")] if m else []
    errors = []
    counts = {}
    for i in ids:
        f = forms[i]
        path, rng = f["execute_impl"].rsplit(":", 1)
        a, b = (int(x) for x in rng.split("-"))
        want = tmpl.get(norm(" ".join(l.strip() for l in src[a:b - 1])))
        if want is None:
            errors.append(f"{i} {f['mnemonic']}: upstream body matches no SMEM template")
            continue
        counts[want.split()[0]] = counts.get(want.split()[0], 0) + 1
        if i not in arms:
            errors.append(f"{i}: no table arm")
            continue
        name, body = arms[i]
        if name != f["mnemonic"].lower():
            errors.append(f"{i}: table name {name}, mnemonic {f['mnemonic']}")
        if body not in defs:
            errors.append(f"{i}: no class body {body}")
            continue
        cite, rhs = defs[body]
        if cite != f["execute_impl"]:
            errors.append(f"{i} {body}: cites {cite}, execute_impl is {f['execute_impl']}")
        if rhs != want:
            errors.append(f"{i} {body}: `{rhs}`, upstream is `{want}`")
    if listed != ids:
        errors.append(f"classes {listed} != MEM_SMEM {ids}")
    extra = sorted(set(arms) - set(ids))
    if extra:
        errors.append(f"table arms outside MEM_SMEM: {extra}")
    for e in errors:
        print("error:", e)
    print(f"smem_bodies: {len(ids)} classes, " +
          ", ".join(f"{k} {v}" for k, v in sorted(counts.items())) +
          f"; {len(errors)} error(s)")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main())
