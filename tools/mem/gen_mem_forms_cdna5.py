#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate the cdna5 memory family tables MEM_VDS, MEM_SMEM and MEM_VBUFFER.

For each class of inventory/isa/cdna5/families.json assigned to one of the three families, read
its generated `execute_impl` (`generated/cdna5/{vds,smem,vbuffer}_exec.cpp` under $RJ): the
`d->field = value;` assignments, the address calculation it calls, the VGPR operands it resolves
and reads (register, offset, byte mask), the store-data size and the DS offset scale. The class's
form is the `RjIsa.Mem.Cdna5.{Vds,Smem,Vbuffer}` shape those select, with the class's element size
and count, flags, atomic operation, floating-point fields and payload; every shape is asserted
against the body it is read from, so a body the shapes do not cover stops the generator.

Writes RjIsa/Exec/Families/Cdna5/{MemVds,MemSmem,MemVbuffer}.lean (`table`, `classes`).

Usage: gen_mem_forms_cdna5.py RJ [--check]   (RJ: the pinned rocjitsu source tree)
"""
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GEN = "lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu/generated/cdna5"
FAMILIES = [("MEM_VDS", "MemVds", "vds"), ("MEM_SMEM", "MemSmem", "smem"),
            ("MEM_VBUFFER", "MemVbuffer", "vbuffer")]

OPS = {'ADD': 'add', 'SUB': 'sub', 'RSUB': 'rsub', 'INC': 'inc', 'DEC': 'dec', 'SMIN': 'smin',
       'SMAX': 'smax', 'UMIN': 'umin', 'UMAX': 'umax', 'AND': 'and', 'OR': 'or', 'XOR': 'xor',
       'MSKOR': 'mskor', 'CMPSWAP': 'cmpswap', 'FMIN': 'fmin', 'FMAX': 'fmax', 'FADD': 'fadd',
       'SWAP': 'swap', 'COND_SUB': 'condSub', 'SUB_CLAMP': 'subClamp', 'PK_ADD_F16': 'pkAddF16',
       'PK_ADD_BF16': 'pkAddBf16', 'CONDXCHG32': 'condxchg32', 'APPEND': 'append',
       'CONSUME': 'consume'}

HEAD = {
    "MEM_VDS": ("RjIsa.Mem.Cdna5.Vds", """\
Every class of the family has a memory form (`RjIsa.Mem.Cdna5.memForm`): its body is a shape of
`RjIsa.Mem.Cdna5.Vds` with the class's element size and count, atomic operation, floating-point
fields, payload registers and address calculation, read off its `execute_impl` in
`generated/cdna5/vds_exec.cpp`. The VDS classes of other families (`ds_nop`, `ds_swizzle_b32`,
the barrier arrives and the permutes) are not memory requests of this family."""),
    "MEM_SMEM": ("RjIsa.Mem.Cdna5.Smem", """\
Every class of the family has a memory form (`RjIsa.Mem.Cdna5.memForm`): `s_load_*` and
`s_buffer_load_*` are `RjIsa.Mem.Cdna5.Smem.load` with their dword count, element size and sign
extension (`generated/cdna5/smem_exec.cpp`). The SMEM cache, probe and prefetch classes belong to
other families."""),
    "MEM_VBUFFER": ("RjIsa.Mem.Cdna5.Vbuffer", """\
Every class of the family has a memory form (`RjIsa.Mem.Cdna5.memForm`): its body is a shape of
`RjIsa.Mem.Cdna5.Vbuffer` (load, store, sub-dword store, atomic) with the class's element size and
count, flags, atomic operation and payload dwords, read off its `execute_impl` in
`generated/cdna5/vbuffer_exec.cpp`."""),
}


def bodies(path):
    """Per `execute_impl`: its assignments, calls, operands, reads and sizes."""
    src = open(path).read().split('\n')
    found, cur = [], None
    for i, line in enumerate(src, 1):
        m = re.match(r'^void (\w+)::execute_impl', line)
        if m:
            cur = [m.group(1), []]
            found.append(cur)
            if line.rstrip().endswith('}'):
                cur[1].append(line)
                cur = None
            continue
        if cur is not None:
            if line == '}':
                cur = None
            else:
                cur[1].append(line)
    out = {}
    for name, lines in found:
        text = ' '.join(l.strip() for l in lines)
        assign = {}
        for m in re.finditer(r'd->(\w+) = ([^;]+);', text):
            k, v = m.group(1), re.sub(r'\s+', ' ', m.group(2))
            if k in ('per_lane_addr', 'ds2_per_lane_addr'):
                continue
            v = v.replace('amdgpu::AtomicOp::', '').replace('amdgpu::WaitCounterType::', '')
            assign[k] = v
        out[name] = {
            'assign': assign,
            'calls': sorted(set(re.findall(
                r'(\w*calculate_addresses\w*|ds_address|smem_calculate_address|'
                r'resolve_scalar_destination_range)\(', text))),
            'resize': re.findall(r'(\w*store_data)\.resize\(wf\.wf_size\(\) \* (\d+)\)', text),
            'bases': dict(re.findall(
                r'uint32_t (\w+) = wf\.vgpr_alloc\(\)\.base \+ \*Isa::resolved_vgpr_offset\(wf, ([^)]*)\)',
                text)),
            'reads': re.findall(r'read_vgpr\((\w+)(?: \+ (\d+))?, lane(?:, (0x[0-9a-f]+))?\)', text),
            'regions': re.findall(r'read_vgpr_region\((\w+)(?: \+ (\d+))?, (\d+), (\w+)\)', text),
            'shifts': re.findall(r'(\w+) >>= (\d+)', text),
            'offs': re.findall(r'inst_\.offset([01]) \* (\d+)U', text),
        }
    return out


def flags(a):
    fl = []
    if a.get('sign_extend') == 'true':
        fl.append('signExtend := true')
    if a.get('d16_lo') == 'true':
        fl.append('d16Lo := true')
    if a.get('d16_hi') == 'true':
        fl.append('d16Hi := true')
    if 'transpose' in a:
        fl.append('transpose := %s' % a['transpose'])
    return 'id' if not fl else '(fun d => { d with %s })' % ', '.join(fl)


def fp(a):
    if 'packed_denorm_mode' in a:
        return 'packed'
    v = a.get('atomic_lds_denorm_mode')
    if v is None:
        return 'none'
    if v == '3':
        return 'fixed'
    return 'modeF32' if 'f32' in v else 'modeF64'


def vds(name, p):
    a = p['assign']
    es, ne = int(a['elem_size']), int(a['num_elems'])
    calls = p['calls']
    if name == 'DsCondxchg32RtnB64Vds':
        return 'Vds.condxchg'
    if 'ds_address' in calls:
        scale = int(p['offs'][0][1])
        assert all(int(o[1]) == scale for o in p['offs']), name
        if 'atomic_op' in a:
            assert a['atomic_op'] == 'SWAP' and a.get('wf_size') == 'wf.wf_size()', name
            return 'Vds.wrxchg2 %d %d' % (es, scale)
        assert 'wf_size' not in a, name
        return ('Vds.load2 %d %d' if a['is_load'] == 'true' else 'Vds.store2 %d %d') % (es, scale)
    if not any(x.startswith('ds_calculate_addresses') for x in calls):
        op = a.get('atomic_op')
        assert ne == 1 and es == 4, name
        if op in ('APPEND', 'CONSUME'):
            return 'Vds.appendConsume .%s' % OPS[op]
        return 'Vds.loadAddtid' if a['is_load'] == 'true' else 'Vds.storeAddtid'
    all_lanes = 'ds_calculate_addresses_all_lanes' in calls
    if not p['resize']:
        assert a['is_load'] == 'true' and 'atomic_op' not in a, name
        return 'Vds.load %d %d %s%s' % (es, ne, flags(a), ' true' if all_lanes else '')
    assert not all_lanes, name
    if any(r[2] for r in p['reads']):
        assert ne == 1 and len(p['reads']) == 1, name
        shift = 2 if p['shifts'] else 0
        assert p['reads'][0][2] == {(1, 0): '0x1', (2, 0): '0x3', (1, 2): '0x4',
                                    (2, 2): '0xc'}[(es, shift)], name
        return 'Vds.storeBytes %d %d' % (es, shift)
    ret = 'dst_reg_base' in a
    assert (a['is_load'] == 'true') == ret, name
    op = OPS[a['atomic_op']] if 'atomic_op' in a else 'none'
    base = p['bases']
    two = any('data1' in base.get(r[0], '') for r in p['reads'] + p['regions'])
    n = es * ne // 4
    assert len(p['reads']) == n * (2 if two else 1), name
    assert p['resize'] == [('store_data', str(es * ne * (2 if two else 1)))], name
    return 'Vds.data %s %d %d .%s .%s %s' % ('true' if ret else 'false', es, ne, op, fp(a),
                                             'true' if two else 'false')


def vbuffer(name, p):
    a = p['assign']
    es, ne = int(a['elem_size']), int(a['num_elems'])
    assert a.get('mtype') == 'amdgpu::mtype_from_flags_gfx12(inst_.scope, inst_.th)', name
    assert a.get('non_temporal') == '0', name
    if 'atomic_op' in a:
        assert ne == 1 and a['is_load'] == 'amdgpu::gfx12_atomic_returns(inst_.th)', name
        n = len(p['reads'])
        assert p['resize'] == [('store_data', str(4 * n))], name
        f = fp(a)
        assert f in ('none', 'fixed'), name
        return 'Vbuffer.atomic .%s %d %d .%s' % (OPS[a['atomic_op']], es, n, f)
    if a['is_load'] == 'true':
        assert 'LOADCNT' in a['wait_counter_type'], name
        return 'Vbuffer.load %d %d %s' % (es, ne, flags(a))
    if any(r[2] for r in p['reads']):
        shift = 2 if p['shifts'] else 0
        return 'Vbuffer.storeBytes %d %d' % (es, shift)
    assert len(p['reads']) == es * ne // 4, name
    return 'Vbuffer.store %d %d' % (es, ne)


def smem(name, p):
    a = p['assign']
    assert a['is_load'] == 'true' and 'KMCNT' in a['wait_counter_type'], name
    return 'Smem.load %s %s %s' % (a['num_dwords'], a['elem_size'], a['sign_extend'])


SHAPE = {"MEM_VDS": vds, "MEM_SMEM": smem, "MEM_VBUFFER": vbuffer}


def render(fam, mod, ids, forms, params):
    imp, doc = HEAD[fam]
    o = ["-- SPDX-License-Identifier: MIT",
         "-- Generated by tools/mem/gen_mem_forms_cdna5.py from the pinned generated cdna5 execute bodies; do not edit.",
         "import " + imp, "", "/-!", "# cdna5 family %s (Phase 8)" % fam, "",
         "Owned by the p8-mem1 unit. `table` maps a cdna5 class id to its form (`RjIsa.Exec.Cdna5.Form`);",
         "`classes` lists exactly the ids `table` covers, all assigned to %s in" % fam,
         "`inventory/isa/cdna5/families.json` (`RjIsa.Exec.Cdna5.FamilyAssign`). `RjIsa.Exec.Table` joins",
         "the family tables (`families5`) and checks that the lists are disjoint and match the tables.",
         "", doc, "-/", "", "namespace RjIsa.Exec.Families.Cdna5.%s" % mod, "",
         "open RjIsa.Mem.Cdna5", "", "/-- The forms of this family, by cdna5 class id. -/",
         "def table : Nat → Option RjIsa.Exec.Cdna5.Form"]
    for i in ids:
        r = forms[i]
        expr = SHAPE[fam](r['class'], params[r['class']])
        arm = '  | %d => some (memForm "%s"' % (i, r['mnemonic'].lower())
        if len(arm) + len(expr) + 4 > 100:
            o += [arm, '      (%s))' % expr]
        else:
            o.append('%s (%s))' % (arm, expr))
    o += ["  | _ => none", "", "/-- The class ids `table` covers. -/", "def classes : List Nat :="]
    cur = '  ['
    for k, i in enumerate(ids):
        tok = str(i) + (', ' if k + 1 < len(ids) else ']')
        if len(cur) + len(tok.rstrip()) > 100:
            o.append(cur.rstrip())
            cur = '   '
        cur += tok
    o += [cur, "", "end RjIsa.Exec.Families.Cdna5.%s" % mod]
    return "\n".join(o) + "\n"


def main():
    rj = sys.argv[1]
    check = "--check" in sys.argv
    fam = json.load(open(os.path.join(ROOT, 'inventory/isa/cdna5/families.json')))['classes']
    forms = {}
    for line in open(os.path.join(ROOT, 'inventory/isa/cdna5/forms.jsonl')):
        r = json.loads(line)
        forms[r['id']] = r
    stale = 0
    for famname, mod, src in FAMILIES:
        params = bodies(os.path.join(rj, GEN, src + '_exec.cpp'))
        ids = sorted(int(k) for k, v in fam.items() if v == famname)
        text = render(famname, mod, ids, forms, params)
        path = os.path.join(ROOT, 'RjIsa/Exec/Families/Cdna5/%s.lean' % mod)
        if check:
            cur = open(path).read() if os.path.exists(path) else ""
            if cur != text:
                print(f"{path} is stale; run tools/mem/gen_mem_forms_cdna5.py $RJ")
                stale += 1
        else:
            open(path, 'w').write(text)
        print(f"gen_mem_forms_cdna5: {famname} {len(ids)} classes{' up to date' if check and not stale else ''}")
    return 1 if stale else 0


if __name__ == "__main__":
    sys.exit(main())
