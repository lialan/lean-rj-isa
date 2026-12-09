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
* the prologue is exactly the template, statement by statement (for VFP classes also the
  ROW_SHARE rejection ahead of the staging and the `apply_source_modifiers` calls after it);
* the tail repeats the class's `execute_impl` after its modifier dispatch, character for
  character up to whitespace, except the DPP carry commit (`dpp_source_suppressed_result`), the
  VOPC `sdwa_sd_` block and the closing `restore()`; so the Lean tail can reuse the class's own
  descriptor or form (`RjIsa.Exec.Hand.Cdna4.DppSdwa.modBody`);
* `try_execute_sdwa_integer32` takes the sources of the helper call that follows it;
* VFP: every `SRC_DPP` test in the tail is a ROW_SHARE strict-mode rejection the prologue's
  ROW_SHARE check already made (so it is false on the DPP path, as in the U-VFP form).
`V_ADD_F32` (pilot class 551, `execute_sdwa_binary32`) is the one hand-ported tail (`addF32`).

VFP tails: the DPP path runs the class's U-VFP form; the SDWA path runs, when the statements
depend on SDWA (an `SRC_SDWA` test, an SDWA field, or a helper taking the instruction), the
translation of the class's ExecSpec `execute_impl` parts by `tools/exec_gen/vfp.py` with `src0 =
SRC_SDWA` and the SDWA helpers mapped to `RjIsa.Glue.DppSdwa` (`SDWA_HELPERS`), written to
`RjIsa/Exec/Gen/Cdna4/DppSdwaVfp.lean`.

Usage:
  python3 -I tools/exec_gen/dppsdwa.py            # write the module
  python3 -I tools/exec_gen/dppsdwa.py --check    # regenerate and compare (CI)
  python3 -I tools/exec_gen/dppsdwa.py --report   # print the descriptors and DPP-on-vsrc1 classes
"""

import argparse
import importlib.util
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
INV = os.path.join(ROOT, 'inventory', 'isa', 'cdna4')
OUT = os.path.join(ROOT, 'RjIsa', 'Exec', 'Gen', 'Cdna4', 'DppSdwa.lean')
OUT_VFP = os.path.join(ROOT, 'RjIsa', 'Exec', 'Gen', 'Cdna4', 'DppSdwaVfp.lean')
PIN = 'e74d2436'
STAGED = ('VINT', 'PILOT', 'VFP')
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

PRE = ('if (inst_.src0 == amdgpu::SRC_DPP && dpp_ctrl_ >= amdgpu::dpp::ROW_SHARE_BASE && '
       'dpp_ctrl_ <= amdgpu::dpp::ROW_SHARE_MAX && wf.exec()) { const uint64_t semantics = '
       'wf.cu().arithmetic_flags() & RJ_ARITH_SEMANTICS_MASK; if (semantics == '
       'RJ_ARITH_SEMANTICS_BIT_EXACT_STRICT || semantics == '
       'RJ_ARITH_SEMANTICS_BIT_EXACT_STRICT_WITH_FP_STATUS) { '
       'wf.report_instruction_execution_error(amdgpu::InstructionExecutionError::'
       'UnsupportedOperandValue); return; } }')
# A ROW_SHARE test in the tail: false on DPP once PRE passed when it is ANDed with the strict
# mode after an empty-EXEC return (PRE rejected the strict modes for a ROW_SHARE control with EXEC).
ROW_SHARE = ('inst_.src0 == amdgpu::SRC_DPP && dpp_ctrl_ >= amdgpu::dpp::ROW_SHARE_BASE && '
             'dpp_ctrl_ <= amdgpu::dpp::ROW_SHARE_MAX')
ROW_SHARE_STRICT = 'semantics == RJ_ARITH_SEMANTICS_BIT_EXACT_STRICT && ((' + ROW_SHARE + ')'
EXEC_RETURN = 'if (!wf.exec()) { return; }'
ASM = (r'amdgpu::dpp::apply_source_modifiers\((\w+), dpp_src(\d)_, wf, (\d+)ull, dpp_modifiers_, '
       r'(\d)\);')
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
        if fam == 'PILOT' and 'execute_sdwa_binary32' in body:
            if self.id != 551:
                raise GenError(f'{self.id}: execute_sdwa_binary32 in a pilot class but V_ADD_F32')
            self.tail, self.dpp_src, self.fmt0, self.fmt1, self.cnd = 'addF32', 0, '.f32', '.f32', False
            return
        t, self.pre = take(body, PRE)
        if self.pre and not self.dpp:
            raise GenError(f'{self.id}: ROW_SHARE check without the DPP dispatch')
        t, ok = take(t, STAGED_DECL)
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
        # The delegates bind `dpp_src0_` to `src0` and `dpp_src1_` to `vsrc1`: their positions
        # in the constructor's sources (a tied destination comes first).
        self.pos = (self.src.get('src0'), self.src.get('vsrc1', 1))
        if self.pos[0] is None or (fam != 'VFP' and self.pos != (0, 1)):
            raise GenError(f'{self.id}: source positions {self.pos}')
        self.dpp_src = 0
        if apply:
            name, k = apply.group(1), int(apply.group(2))
            if name != ('src0', 'vsrc1')[k] if k < 2 else True:
                raise GenError(f'{self.id}: apply_dpp({name}) stages dpp_src{k}_')
            self.dpp_src = k
        t, sd = take(t, SDWA, regex=True)
        if bool(sd) != self.sdwa:
            raise GenError(f'{self.id}: SDWA staging block does not match the dispatch')
        self.fmt0 = FMTS[sd.group(1)] if sd else '.none'
        lanes0, lanes1 = (sd.group(2), sd.group(5)) if sd else (None, None)
        self.fmt1 = FMTS[sd.group(4)] if sd and sd.group(3) and (nsrc or 0) > 1 else None
        self.cnd = bool(lanes0)
        if self.cnd and (lanes0.strip(', ') != '~wf.vcc_mask()' or
                         (lanes1 or '').strip(', ') != 'wf.vcc_mask()'):
            raise GenError(f'{self.id}: conditional staging lanes')
        if not self.cnd and lanes1:
            raise GenError(f'{self.id}: staging lanes on the second source only')
        self.signs = []
        while True:
            t, am = take(t, ASM, regex=True)
            if not am:
                break
            name, slot, sign, k = am.group(1), int(am.group(2)), int(am.group(3)), int(am.group(4))
            if slot != k or k > 1 or name != ('src0', 'vsrc1')[k] or (k == 1 and not two):
                raise GenError(f'{self.id}: apply_source_modifiers({name}) on dpp_src{slot}_ [{k}]')
            self.signs.append((k, sign))
        if (self.pre or self.signs) and fam != 'VFP':
            raise GenError(f'{self.id}: VFP prologue statements in a {fam} class')
        t, ok = take(t, DELEGATES)
        t, ok1 = take(t, DELEGATES1)
        if not ok or bool(ok1) != bool(two):
            raise GenError(f'{self.id}: delegate bindings do not match the staged operands')
        if (self.dpp_src == 1 or (sd and sd.group(3))) and not two:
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
        self.sdwa_gen = False
        if fam == 'VFP':
            if commit or vopc or self.cnd:
                raise GenError(f'{self.id}: VFP tail with a VINT commit or staging')
            rest = t.replace(PRE, '')
            n = rest.count(ROW_SHARE)
            if n and (rest.count(ROW_SHARE_STRICT) != n or
                      not (0 <= rest.find(EXEC_RETURN) < rest.find(ROW_SHARE))):
                raise GenError(f'{self.id}: ROW_SHARE test outside a strict-mode rejection')
            if 'SRC_DPP' in rest.replace(ROW_SHARE, '') or ((n or rest != t) and not self.pre):
                raise GenError(f'{self.id}: SRC_DPP test other than a checked ROW_SHARE rejection')
            self.tail = 'vfp'
            self.sdwa_gen = self.sdwa and bool(re.search(r'SRC_SDWA|\(\*this|sdwa_', t))
            return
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
        out = (f'{doc}\ndef c{self.id} : ModSpec where\n'
               f'  name := "{name}"\n  dpp := {str(self.dpp).lower()}\n'
               f'  sdwa := {str(self.sdwa).lower()}\n  dppSrc := {self.dpp_src}\n'
               f'  fmt0 := {self.fmt0}\n  fmt1 := {fmt1}\n  cnd := {str(self.cnd).lower()}\n'
               f'  tail := .{self.tail}')
        if getattr(self, 'pos', (0, 1)) != (0, 1):
            out += f'\n  pos := {self.pos}'.replace(' (', ' (', 1)
        if getattr(self, 'pre', None):
            out += '\n  pre := true'
        if getattr(self, 'signs', None):
            out += '\n  signs := [' + ', '.join(f'({k}, {hex(v)})' for k, v in self.signs) + ']'
        if getattr(self, 'sdwa_gen', False):
            out += '\n  sdwaGen := true'
        return out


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


# ---- VFP SDWA tails: tools/exec_gen/vfp.py with `src0 = SRC_SDWA` ----

def load_vfp():
    """tools/exec_gen/vfp.py as a module (not on the path under `python3 -I`)."""
    spec = importlib.util.spec_from_file_location(
        'exec_gen_vfp', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'vfp.py'))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sdwa_helpers(vf):
    """The SDWA branch of each helper the SDWA path reaches: (Lean name, parameters, template
    parameters) in vfp.py's `HELPERS` format; the Lean helpers take the SDWA controls `w`."""
    X, E, F, M, o, b = vf.X, vf.E, vf.F, vf.M, vf.o, vf.b
    unary = [X, E, F, o('dst'), o('src')]
    return {
        'execute_conversion32_sdwa': ('sdwaConversion32 w', unary, [b('fmtNone')]),
        'execute_conversion16_sdwa': ('sdwaConversion16 w', unary, [b('fmtNone')]),
        'execute_byte_conversion_sdwa': ('sdwaByteConversion w', unary, []),
        'execute_cdna_integral_unary': ('sdwaCdnaIntegralUnary w', [X, E, F, M, o('dst'),
                                        o('src')], [b('half'), b('oldCdna')]),
        'execute_cdna_float_unary': ('sdwaCdnaFloatUnary w', [X, E, F, M, o('dst'), o('src'),
                                     b('rdna3'), b('guestRounding'), b('compatAllExec', 'false')],
                                     []),
        'execute_exponent_sdwa': ('sdwaExponent w', unary, []),
        'execute_half_exponent_sdwa': ('sdwaHalfExponent w', unary, []),
        'execute_normalized_sdwa': ('sdwaNormalized w', unary, []),
        'execute_fp8_widen_sdwa': ('sdwaFp8Widen w', [X, E, o('dst'), o('src')], []),
        'execute_bf16_widen_sdwa': ('sdwaBf16Widen w', unary, []),
        'execute_sdwa_binary32': ('sdwaBinary32 w', [X, E, F, M, o('dst'), o('a'), o('b'),
                                  b('rdna3'), b('compatMul')], []),
        'execute_sdwa_selection': ('sdwaSelection w', [X, E, F, M, o('dst'), o('a'), o('b'),
                                   b('rdna3'), b('zeroExtendLow', 'false')],
                                   [('bits', 'nat', None)]),
        'execute_float_binary16_sdwa': ('sdwaFloatBinary16 w', [X, E, F, o('dst'), o('a'),
                                        o('b'), b('cdnaBinary', 'false')], []),
        'execute_packed_fmac_sdwa': ('sdwaPackedFmac w', [X, E, F, M, o('dst'), o('a'), o('b')],
                                     []),
        'execute_float_unary16': ('sdwaFloatUnary16 w', [X, E, F, M, o('dst'), o('src'),
                                  b('rdna3'), b('guestRounding', 'false'),
                                  b('zeroExtendLow', 'false'), X], []),
    }


SDWA_FIELDS = {'sdwa_omod_': ('bv', '(BitVec.ofNat 64 w.omod)'), 'sdwa_clamp_': ('bool', 'w.clamp')}


def patch_vfp(vf):
    """vfp.py's translation with an `Env` whose `src0` is known (`SDWA_SRC0`): `inst_.src0 ==
    SRC_*` folds, the SDWA fields read `w`, and the SDWA helpers map to `sdwa_helpers`."""
    helpers = sdwa_helpers(vf)
    tr_bin, tr_path, tr_helper_call, env_cls = vf.tr_bin, vf.tr_path, vf.tr_helper_call, vf.Env

    class SdwaEnv(env_cls):
        def __init__(self, ops):
            super().__init__(ops)
            self.src0 = 249

    def p_tr_bin(op, a, b_, env):
        if (getattr(env, 'src0', None) is not None and op in ('==', '!=') and
                vf.path(a) == 'inst_.src0' and vf.path(b_) in vf.INT_CONSTS):
            eq = vf.INT_CONSTS[vf.path(b_)] == env.src0
            return vf.V('bool', 'true' if eq == (op == '==') else 'false')
        return tr_bin(op, a, b_, env)

    def p_tr_path(p, env):
        if getattr(env, 'src0', None) is not None and p in SDWA_FIELDS:
            return vf.V(*SDWA_FIELDS[p])
        if getattr(env, 'src0', None) is not None and (p.startswith('sdwa_') or
                                                       p.startswith('dpp_')):
            raise GenError(f'SDWA translation: field {p}')
        return tr_path(p, env)

    def p_tr_helper_call(p, env, mirrors, imports):
        if getattr(env, 'src0', None) == 249:
            fn = p['fn'].split('::')[-1]
            if fn == 'execute_float_unary16' and 'sdwa_half_math_writer' not in str(p['args'][-1]):
                fn = None
            if fn in helpers:
                key = 'dppsdwa_' + fn
                vf.HELPERS[key] = helpers[fn]
                targs = [('true' if t.endswith('::NONE') else 'false') if 'ResultFormat' in t else t
                         for t in (p.get('targs') or [])]
                return tr_helper_call(dict(p, fn=key, targs=targs), env, mirrors, imports)
            if fn is not None and ('sdwa' in fn or any(a.get('t') == 'this' for a in p['args'])):
                raise GenError(f'SDWA translation: helper {fn}')
        return tr_helper_call(p, env, mirrors, imports)

    emit_parts = vf.emit_parts

    def p_emit_parts(parts, body, env, mirrors, imports):
        # A `return` after the helper call ends the path: the statements after it (outside the
        # folded `if (inst_.src0 == SRC_SDWA)`) are unreachable.
        for p in parts:
            if getattr(body, 'returned', False):
                return
            if getattr(env, 'src0', None) is not None and body.final is not None and \
                    p['k'] == 'return':
                body.returned = True
                continue
            emit_parts([p], body, env, mirrors, imports)

    vf.tr_bin, vf.tr_path, vf.tr_helper_call = p_tr_bin, p_tr_path, p_tr_helper_call
    vf.emit_parts = p_emit_parts
    return SdwaEnv, env_cls


def vfp_sdwa_module(rj, mods):
    """The generated SDWA tails of the VFP classes (`sdwaGen`) and their lookup."""
    vf = load_vfp()
    _, forms, spec, mirrors = vf.load(ROOT)
    sdwa_env, env_cls = patch_vfp(vf)
    defs, imports, ids = [], set(), []
    for m in mods:
        if not getattr(m, 'sdwa_gen', False):
            continue
        rec = spec[m.id]
        parts = [p for p in rec['parts'] if not (p['k'] == 'guard' and
                                                 p['g'].startswith('modifier_dispatch'))]
        if len(parts) != len(rec['parts']) - 1:
            raise GenError(f'{m.id}: ExecSpec parts without one modifier dispatch')
        vf.Env = sdwa_env
        try:
            name, text, imp, sd = vf.gen_form(m.id, forms[m.id], dict(rec, parts=parts), mirrors, rj)
        except vf.Unsupported as e:
            raise GenError(f'{m.id}: SDWA translation: {e}')
        finally:
            vf.Env = env_cls
        if sd != 'none':
            raise GenError(f'{m.id}: SDWA translation with a scalar destination')
        lines = text.split('\n')
        sig = re.compile(r'^def (\w+) \(c : WaveConfig\) \((_?i) : Decode\.DecodedInst\)(.*)$')
        k = next(j for j, ln in enumerate(lines) if ln.startswith('def '))
        mm = sig.match(lines[k])
        if not mm or name != mm.group(1):
            raise GenError(f'{m.id}: SDWA translation signature {lines[k]}')
        body = '\n'.join(lines[k + 1:])
        w = 'w' if re.search(r'\bw\b', body) else '_w'
        lines[k] = (f'def sdwa{m.id} (c : WaveConfig) ({mm.group(2)} : Decode.DecodedInst) '
                    f'({w} : Decode.Sdwa){mm.group(3)}')
        lines[0] = lines[0].replace('/-- `', '/-- The SDWA path of `', 1)
        defs.append('\n'.join(lines))
        imports |= imp
        ids.append(m.id)
    out = ['-- SPDX-License-Identifier: MIT',
           '-- Generated by tools/exec_gen/dppsdwa.py from inventory/isa/cdna4/execspec.jsonl; '
           'do not edit.',
           'import RjIsa.Exec.Hand.Cdna4.DppSdwa.Spec']
    out += ['import ' + i for i in sorted(imports)]
    out += ['', '/-!', '# U-DPPSDWA: the SDWA paths of the VFP classes', '',
            f'{len(ids)} translations. `sdwaN` is the `execute_impl` statements of cdna4 VFP class '
            '`N` after its modifier',
            'dispatch on an SDWA encoding (`src0 = SRC_SDWA`), translated by '
            '`tools/exec_gen/vfp.py` with the SDWA',
            'branches of the helpers (`RjIsa.Glue.DppSdwa`); `sdwaTail` looks them up.', '-/', '',
            'namespace RjIsa.Exec.Gen.Cdna4.DppSdwaVfp', '',
            'open RjIsa.Operand RjIsa.Exec RjIsa.Glue RjIsa.Glue.Vfp RjIsa.Glue.DppSdwa '
            'RjIsa.Exec.Hand.Cdna4.Vfp RjArith',
            'open RjIsa.Exec.Vfp', '']
    out.append('\n\n'.join(defs))
    out += ['', '/-- The SDWA translation of a class. -/',
            'def sdwaTail : Nat → Option RjIsa.Exec.DppSdwa.SdwaTail']
    out += [f'  | {i} => some sdwa{i}' for i in ids]
    out += ['  | _ => none', '', 'end RjIsa.Exec.Gen.Cdna4.DppSdwaVfp', '']
    return '\n'.join(out)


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
    return {OUT: '\n'.join(out), OUT_VFP: vfp_sdwa_module(rj, mods)}, mods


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
                  'cnd' if m.cnd else '', 'pre' if getattr(m, 'pre', None) else '',
                  getattr(m, 'signs', ''), 'sdwaGen' if getattr(m, 'sdwa_gen', False) else '')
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
