#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Generate the U-DPPSDWA modifier descriptors (`RjIsa/Exec/Gen/Cdna4/DppSdwa.lean`).

Every cdna4 class with an `execute_modifier_impl` (inventory/isa/cdna4/forms.jsonl) runs one
template: the DPP plan and permuted source (`apply_dpp`), or the staged SDWA sources
(`stage_source`); the delegates; under DPP the VGPR write-mask scope; then a tail. This reads each
body from the pinned rocjitsu sources and emits a `RjIsa.Exec.DppSdwa.ModSpec`: the dispatch, the
source `apply_dpp` stages (its position in the constructor's `src_operands_`), the SDWA source
formats (the second only with `num_src_ > 1`), the conditional staging lanes and the tail kind.

Checks (a failure stops generation):
* the prologue is exactly the template, statement by statement;
* the tail repeats the class's `execute_impl` after its modifier dispatch, character for
  character up to whitespace, except the DPP carry commit (`dpp_source_suppressed_result`), the
  VOPC `sdwa_sd_` block and the closing `restore()`; so the Lean tail can reuse the class's own
  descriptor (`RjIsa.Exec.Hand.Cdna4.DppSdwa.modBody`);
* `try_execute_sdwa_integer32` takes the sources of the helper call that follows it.
`V_ADD_F32` (pilot class 551, `execute_sdwa_binary32`) is the one hand-ported tail (`addF32`).

Staged families: VINT and PILOT. VFP modifier paths are listed in `paths` only (follow-up).

Usage:
  python3 -I tools/exec_gen/dppsdwa.py            # write the module
  python3 -I tools/exec_gen/dppsdwa.py --check    # regenerate and compare (CI)
  python3 -I tools/exec_gen/dppsdwa.py --report   # print the descriptors and DPP-on-vsrc1 classes
"""

import argparse
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
INV = os.path.join(ROOT, 'inventory', 'isa', 'cdna4')
OUT = os.path.join(ROOT, 'RjIsa', 'Exec', 'Gen', 'Cdna4', 'DppSdwa.lean')
PIN = 'e74d2436'
STAGED = ('VINT', 'PILOT')
FMTS = {'NONE': '.none', 'F16': '.f16', 'BF16': '.bf16', 'F32': '.f32'}


class GenError(Exception):
    pass


def norm(text):
    """Whitespace collapsed; `const` on a local mask declaration dropped (no effect)."""
    t = re.sub(r'\s+', ' ', text).replace('( ', '(').replace(' )', ')').strip()
    return t.replace('const uint64_t exec_mask = ', 'uint64_t exec_mask = ')


def source_lines(rj, loc):
    path, rng = loc.rsplit(':', 1)
    a, b = (int(x) for x in rng.split('-'))
    with open(os.path.join(rj, '..', '..', path)) as f:
        lines = f.read().split('\n')
    return lines[a - 1:b]


def body_of(rj, loc):
    """The statements of a function definition (between its outer braces), normalized."""
    text = '\n'.join(source_lines(rj, loc))
    i, j = text.index('{'), text.rindex('}')
    return norm(text[i + 1:j])


def constructor(rj, ctor):
    """`src_operands_[k] = &name;` and `num_src_` of a generated constructor."""
    path, line = ctor.rsplit(':', 1)
    with open(os.path.join(rj, '..', '..', path)) as f:
        lines = f.read().split('\n')
    src, nsrc = {}, None
    i = int(line) - 1
    while i < len(lines) and not lines[i].startswith('}'):
        m = re.match(r'\s*src_operands_\[(\d+)\] = &(\w+);', lines[i])
        if m:
            src.setdefault(m.group(2), int(m.group(1)))
        m = re.match(r'\s*num_src_ = (\d+);', lines[i])
        if m:
            nsrc = int(m.group(1))
        i += 1
    return src, nsrc


DISPATCH = {
    'dpp+sdwa': 'if (inst_.src0 == amdgpu::SRC_DPP || inst_.src0 == amdgpu::SRC_SDWA) { '
                'execute_modifier_impl(wf); return; }',
    'sdwa': 'if (inst_.src0 == amdgpu::SRC_SDWA) { execute_modifier_impl(wf); return; }',
    'dpp': 'if (inst_.src0 == amdgpu::SRC_DPP) { execute_modifier_impl(wf); return; }',
}

STAGED_DECL = 'std::optional<StagedOperand> dpp_src0_;'
STAGED_DECL1 = 'std::optional<StagedOperand> dpp_src1_;'
PLAN = ('amdgpu::dpp::DppPlan dpp_plan_; if (inst_.src0 == amdgpu::SRC_DPP) { '
        'dpp_plan_ = amdgpu::dpp::make_dpp_plan(wf.wf_size(), dpp_ctrl_, dpp_row_mask_, '
        'dpp_bank_mask_, dpp_bound_ctrl_, dpp_fi_, wf.exec(), true); }')
OLD_EXEC = r'(\[\[maybe_unused\]\] )?uint64_t dpp_old_exec_ = wf\.exec\(\);'
OLD_VCC = 'uint64_t dpp_old_vcc_ = wf.vcc();'
SW = ('uint64_t dpp_source_write_mask_ = ~0ULL; if (inst_.src0 == amdgpu::SRC_DPP) { '
      'dpp_source_write_mask_ = dpp_plan_.source_write_mask; }')
APPLY = (r'if \(inst_\.src0 == amdgpu::SRC_DPP\) \{ amdgpu::dpp::apply_dpp\((\w+), dpp_plan_, '
         r'dpp_old_exec_, dpp_src(\d)_, wf\); \}')
STAGE = (r'amdgpu::sdwa::stage_source\({src}, sdwa_src{k}_sel_, sdwa_src{k}_sext_, '
         r'sdwa_src{k}_neg_, sdwa_src{k}_abs_, amdgpu::sdwa::SourceModifierFormat::(\w+), '
         r'dpp_src{k}_, wf(, ~?wf\.vcc_mask\(\))?\);')
SDWA = (r'if \(inst_\.src0 == amdgpu::SRC_SDWA\) \{ ' + STAGE.format(src='src0', k=0) +
        r'( if \(num_src_ > 1\) \{ ' + STAGE.format(src='vsrc1', k=1) + r' \})? \}')
DELEGATES = 'ScopedOperandDelegate dpp_src0_binding_(src0, dpp_src0_ ? &*dpp_src0_ : nullptr);'
DELEGATES1 = 'ScopedOperandDelegate dpp_src1_binding_(vsrc1, dpp_src1_ ? &*dpp_src1_ : nullptr);'
SCOPE = ('amdgpu::dpp::ScopedVgprWriteMask dpp_write_mask_scope_; if (inst_.src0 == '
         'amdgpu::SRC_DPP) { dpp_write_mask_scope_.bind(wf, wf.exec() & dpp_plan_.row_bank_mask '
         '& dpp_plan_.source_write_mask); }')
DPP_COMMIT = ('auto commit_result = [&](uint64_t raw_result) { uint64_t final_result = raw_result; '
              'if (inst_.src0 == amdgpu::SRC_DPP) { final_result = '
              'amdgpu::dpp::dpp_source_suppressed_result(raw_result, dpp_old_vcc_, dpp_old_exec_, '
              'dpp_source_write_mask_); } wf.set_vcc_mask(final_result); };')
BASE_COMMIT = 'auto commit_result = [&](uint64_t raw_result) { wf.set_vcc_mask(raw_result); };'
SD = ('if (wf.instruction_execution_failed()) { return; } '
      'if (inst_.src0 == amdgpu::SRC_SDWA && sdwa_sd_) { uint64_t cmp_result = wf.vcc(); '
      'uint32_t sb = wf.sgpr_alloc().base; amdgpu::write_explicit_lane_mask(sb + sdwa_sdst_, wf, '
      'cmp_result); wf.set_vcc_raw(dpp_old_vcc_); }')
RESTORE = 'dpp_write_mask_scope_.restore();'


def take(text, pat, regex=False):
    """Strip a leading statement; the match (or None when absent)."""
    if regex:
        m = re.match(pat + r'\s*', text)
        return (text[m.end():], m) if m else (text, None)
    if text.startswith(pat):
        return text[len(pat):].lstrip(), True
    return text, None


class Mod:
    def __init__(self, row, fam, rj):
        self.id = row['id']
        self.row = row
        self.fam = fam
        self.path = row['modifier_path']['path']
        self.src, nsrc = constructor(rj, row['constructor'])
        body = body_of(rj, row['execute_modifier_impl'])
        base = body_of(rj, row['execute_impl'])
        disp = norm(DISPATCH[self.path])
        if not base.startswith(disp):
            raise GenError(f'{self.id}: execute_impl does not start with the {self.path} dispatch')
        self.base = base[len(disp):].strip()
        self.dpp = 'dpp' in self.path
        self.sdwa = 'sdwa' in self.path
        if 'execute_sdwa_binary32' in body:
            if self.id != 551:
                raise GenError(f'{self.id}: execute_sdwa_binary32 outside V_ADD_F32 (VFP follow-up)')
            self.tail, self.dpp_src, self.fmt0, self.fmt1, self.cnd = 'addF32', 0, '.f32', '.f32', False
            return
        t, ok = take(body, STAGED_DECL)
        if not ok:
            raise GenError(f'{self.id}: no staged-operand declarations')
        t, two = take(t, STAGED_DECL1)
        t, plan = take(t, PLAN)
        if bool(plan) != self.dpp:
            raise GenError(f'{self.id}: DPP plan does not match the dispatch')
        t, _ = take(t, OLD_EXEC, regex=True)
        t, old_vcc = take(t, OLD_VCC)
        t, sw = take(t, SW)
        t, apply = take(t, APPLY, regex=True)
        if bool(apply) != self.dpp:
            raise GenError(f'{self.id}: apply_dpp does not match the dispatch')
        self.dpp_src = 0
        if apply:
            name, k = apply.group(1), int(apply.group(2))
            if self.src.get(name) != k:
                raise GenError(f'{self.id}: apply_dpp({name}) stages dpp_src{k}_')
            self.dpp_src = k
        t, sd = take(t, SDWA, regex=True)
        if not sd:
            raise GenError(f'{self.id}: no SDWA staging block')
        self.fmt0 = FMTS[sd.group(1)]
        lanes0, lanes1 = sd.group(2), sd.group(5)
        self.fmt1 = FMTS[sd.group(4)] if sd.group(3) and (nsrc or 0) > 1 else None
        self.cnd = bool(lanes0)
        if self.cnd and (lanes0.strip(', ') != '~wf.vcc_mask()' or
                         (lanes1 or '').strip(', ') != 'wf.vcc_mask()'):
            raise GenError(f'{self.id}: conditional staging lanes')
        if not self.cnd and lanes1:
            raise GenError(f'{self.id}: staging lanes on the second source only')
        t, ok = take(t, DELEGATES)
        t, ok1 = take(t, DELEGATES1)
        if not ok or bool(ok1) != bool(two):
            raise GenError(f'{self.id}: delegate bindings do not match the staged operands')
        if (self.dpp_src == 1 or sd.group(3)) and not two:
            raise GenError(f'{self.id}: second source staged without its storage')
        t, scope = take(t, SCOPE)
        if bool(scope) != self.dpp:
            raise GenError(f'{self.id}: write-mask scope does not match the dispatch')
        commit = DPP_COMMIT in t
        if commit:
            if not (old_vcc and sw):
                raise GenError(f'{self.id}: DPP carry commit without its saved state')
            t = t.replace(DPP_COMMIT, BASE_COMMIT)
        elif sw:
            raise GenError(f'{self.id}: source write mask saved without the carry commit')
        vopc = t.endswith(SD)
        if vopc:
            t = t[:-len(SD)].strip()
            if not old_vcc:
                raise GenError(f'{self.id}: sdwa_sd_ block without the saved VCC')
        if self.dpp:
            if not t.endswith(RESTORE):
                raise GenError(f'{self.id}: no closing restore()')
            t = t[:-len(RESTORE)].strip()
        if t != self.base:
            raise GenError(f'{self.id}: modifier tail differs from execute_impl:\n  {t}\n  {self.base}')
        if old_vcc and not (commit or vopc):
            raise GenError(f'{self.id}: saved VCC without a use')
        if vopc:
            self.tail = 'vopc'
        elif commit:
            self.tail = 'carry'
        elif 'try_execute_sdwa_integer32' in t:
            self.tail = 'sdwaInt'
            m = re.search(r'try_execute_sdwa_integer32\(.*?, (vdst(?:, \w+)+)\)\) \{ return; \}', t)
            n = re.search(r'execute_(?:unary32|binary32|integer16<\d, \w+>)\(.*?, (vdst(?:, &?\w+)+)'
                          r'(?:, 0xF, .*?)?\);$', t)
            if not (m and n) or m.group(1) != n.group(1).replace('&', ''):
                raise GenError(f'{self.id}: try_execute_sdwa_integer32 sources differ from the call')
        elif 'execute_move32(' in t:
            self.tail = 'move32'
        elif 'execute_screen_partition(' in t:
            self.tail = 'screen'
        elif 'execute_saturating_pack_sdwa' in t:
            self.tail = 'satPack'
        elif 'execute_conditional<false>(*this' in t:
            self.tail = 'cndmask'
        elif 'execute_pair_move<false>' in t:
            self.tail = 'base'
        else:
            raise GenError(f'{self.id}: unclassified tail: {t}')

    def lean(self):
        r = self.row
        name = f'{r["mnemonic"].lower()}_{r["encoding"].lower()}'
        up = r['execute_modifier_impl']
        fmt1 = f'some {self.fmt1}' if self.fmt1 else 'none'
        doc = (f'/-- `{r["class"]}::execute_modifier_impl` ({self.path}, tail `{self.tail}`).\n\n'
               f'Upstream: {up} @ {PIN} -/')
        return (f'{doc}\ndef c{self.id} : ModSpec where\n'
                f'  name := "{name}"\n  dpp := {str(self.dpp).lower()}\n'
                f'  sdwa := {str(self.sdwa).lower()}\n  dppSrc := {self.dpp_src}\n'
                f'  fmt0 := {self.fmt0}\n  fmt1 := {fmt1}\n  cnd := {str(self.cnd).lower()}\n'
                f'  tail := .{self.tail}')


HEADER = '''-- SPDX-License-Identifier: MIT
-- Generated by tools/exec_gen/dppsdwa.py from inventory/isa/cdna4/forms.jsonl; do not edit.
import RjIsa.Exec.Hand.Cdna4.DppSdwa.Spec

/-!
# U-DPPSDWA modifier descriptors

{count} classes ({families}). Each `cN` is the descriptor of the `execute_modifier_impl` of
cdna4 class `N` (`RjIsa.Exec.DppSdwa.ModSpec`); `specs` lists them, `bucket` indexes them by
`N / 32`, and `paths` lists every cdna4 class with a modifier path (`modifier_path` of
`inventory/isa/cdna4/forms.jsonl`), staged or not, with its owning family and dispatch.
-/

namespace RjIsa.Exec.Gen.Cdna4.DppSdwa

open RjIsa.Exec.DppSdwa RjIsa.Glue.DppSdwa
'''


def generate(rj):
    fam = json.load(open(os.path.join(INV, 'families.json')))['classes']
    rows = [json.loads(line) for line in open(os.path.join(INV, 'forms.jsonl')) if line.strip()]
    paths, mods = [], []
    for r in rows:
        if not r.get('execute_modifier_impl'):
            continue
        f = fam[str(r['id'])]
        paths.append((r['id'], f, r['modifier_path']['path']))
        if f in STAGED:
            mods.append(Mod(r, f, rj))
    out = [HEADER.format(count=len(mods), families=', '.join(STAGED))]
    for m in mods:
        out.append(m.lean() + '\n')
    out.append('/-- The staged descriptors, by class id. -/')
    out.append('def specs : List (Nat × ModSpec) := [\n' +
               ',\n'.join(f'  ({m.id}, c{m.id})' for m in mods) + ']\n')
    out.append('/-- The descriptors of the class ids `32 * k` to `32 * k + 31`. -/')
    out.append('def bucket : Nat → List (Nat × ModSpec)')
    buckets = {}
    for m in mods:
        buckets.setdefault(m.id // 32, []).append(m.id)
    for k, ids in sorted(buckets.items()):
        out.append(f'  | {k} => [' + ', '.join(f'({i}, c{i})' for i in ids) + ']')
    out.append('  | _ => []\n')
    out.append('/-- Every cdna4 class with a modifier path: id, owning family, dispatch. -/')
    out.append('def paths : List (Nat × String × String) := [\n' +
               ',\n'.join(f'  ({i}, "{f}", "{p}")' for i, f, p in paths) + ']\n')
    out.append('end RjIsa.Exec.Gen.Cdna4.DppSdwa\n')
    return {OUT: '\n'.join(out)}, mods


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--check', action='store_true', help='compare instead of writing')
    ap.add_argument('--report', action='store_true', help='print the descriptors')
    ap.add_argument('--rj', default=os.environ.get(
        'RJ', os.path.expanduser('~/rj-arith-upstream/rocm-systems/emulation/rocjitsu')))
    a = ap.parse_args()
    try:
        files, mods = generate(a.rj)
    except GenError as e:
        print(f'dppsdwa.py: {e}', file=sys.stderr)
        return 1
    if a.report:
        for m in mods:
            print(m.id, m.row['mnemonic'], m.path, m.tail, f'dppSrc={m.dpp_src}', m.fmt0, m.fmt1,
                  'cnd' if m.cnd else '')
        return 0
    bad = 0
    for path, text in files.items():
        if a.check:
            old = open(path).read() if os.path.exists(path) else None
            if old != text:
                print(f'dppsdwa.py: {os.path.relpath(path, ROOT)} is stale', file=sys.stderr)
                bad += 1
        else:
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, 'w') as f:
                f.write(text)
    if not a.check:
        print(f'dppsdwa.py: wrote {len(mods)} descriptors')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
