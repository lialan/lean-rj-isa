#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Reachable arithmetic routing matrix (plan section 2.6, Phase 0 item 5).

For every ExecSpec record (one per class and body) of an architecture with a target (cdna4:
gfx950, Wave64 only), this lists the arithmetic the body can reach on that target, the
arithmetic modes each route runs in, and the lean-rj-arith status of every reachable
(entry, mode) pair. One line per record in inventory/isa/<arch>/arith_routes.jsonl:

  arch, target, wave, id, class, mnemonic, encoding, body, shape, upstream,
  routes     the arithmetic the body reaches, each:
    kind       entry      a registered rj-arith C entry, named by the body (passed to a helper or
                          called) or chosen inside a helper (HELPER_RULES)
               internal   arithmetic outside the registered entries, chosen inside a helper: a
                          static inline of the rj-arith headers or a `rocjitsu::arith::` bridge
               host_fp    guest values computed with host floating point outside rj-arith
                          (FP atomics, buffer-format conversion, host conversions in a body)
               fp_policy  a floating-point memory atomic implemented bitwise (no host FP)
    symbol, via (the body's callee that reaches it, `direct` for a call in the body)
    when       operand/control conditions on the route's path: enclosing `if` conditions,
               ternary arms (`!(c)` for else arms) and a helper rule's condition
    modes      per arithmetic mode (0 loose, 1 bit-exact best effort, 2 bit-exact strict, 3 strict
               with FP status, 7 compatibility; values read from rj_arith_common.h):
                 path     runs | conditional (a guard before the route rejects the mode for some
                          operands) | rejected (a guard before it always rejects the mode) |
                          absent (the route is on a branch the mode does not take)
                 support  the entry's own support of the mode (semantic_mapping.jsonl)
                 gaps     the entry's documented gaps in the mode (G1-G6)
                 lean     translated | notTranslated (a decided G1/G3 pair of gaps.jsonl: the
                          Lean mirror returns RjError.notTranslated)
    registered, lean_status (entries), lean (internal routes: the Lean model, if any), cite
  excluded   entries the body or its helpers name that the target cannot reach, with the reason
  notes      mode-dependent helper behaviour that keeps the route (compatibility-only masks, ...)

Target selection. A `_w32` entry is unreachable on a Wave64-only target: a body passes it with
a Wave64 sibling (`_w64`, possibly target-suffixed) to a helper that selects by
`wf_size() == 32` (checked: the sibling is named in the same statement), and inside a helper it sits on the `wf_size() == 32` arm (checked: such
a selection within the three lines before it, or its sibling on the same line). Entries a body
names with another target suffix (cdna4's gfx942 entries) are reachable: the class binds them.

Helpers. helper_index.py collects the closure of every function a body calls: its rj_arith
references, `rocjitsu::arith::` calls, semantics uses and host floating-point conversions. Each of
them must be annotated in HELPER_RULES (a route with its selector, an exclusion with its reason,
or a note); an unannotated or stale annotation fails the run. Hand citations are checked against
the pinned source (CITES).

Modes. The body is walked in statement order. `reject` guards and `if`/ternary conditions that
use the arithmetic semantics are evaluated per mode in three-valued logic (operand conditions are
unknown): after `if (semantics == ..._WITH_FP_STATUS || (semantics == ..._STRICT && row_share))
{report; return;}` mode 3 is `rejected` and mode 2 `conditional` for every later route. Any other
use of the semantics in a body fails the run. The memory-side code of host_fp/fp_policy routes is
checked to read no semantics.

Join. Registered entries are joined by symbol (which carries the wave size and target) and mode
with the lean-rj-arith inventory pinned in inventory/upstream.lock.json
(.lake/packages/lean-rj-arith/inventory: lean_status.json, db/semantic_mapping.jsonl,
db/gaps.jsonl). The report lists every reachable (entry, mode) pair that is notTranslated and
every reachable partial entry.

Usage: routes.py [--arch cdna4] [--out ROOT]
Environment: RJ (emulation/rocjitsu of the pinned rocm-systems checkout).
Writes inventory/isa/<arch>/arith_routes.jsonl and reports/isa/<arch>_arith_routes.md.
"""
import argparse
import collections
import json
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import helper_index  # noqa: E402
import shapes  # noqa: E402
from cxx import (callees, is_ident, match_close, opens_template, pretty, split_top,  # noqa: E402
                 spellings, template_close, tokenize)

ROOT = os.path.dirname(os.path.dirname(HERE))
RJR = 'emulation/rocjitsu/'
SRC = RJR + 'lib/rocjitsu/src/rocjitsu/'
SH = SRC + 'isa/arch/amdgpu/shared/'
VM = SRC + 'vm/amdgpu/'
ARITH_INC = RJR + 'lib/arith/include/rj_arith/'

TARGETS = {'cdna4': ('gfx950', 64)}
MODES = ('0', '1', '2', '3', '7')
PATH_ORDER = ('absent', 'rejected', 'conditional', 'runs')
VALUE_NEXT = ('(', ',', ')', ';', '?', ':')
_CASTS = re.compile(r'u?int\d+_t|static_cast|reinterpret_cast|double|float|bool')


class RoutesError(Exception):
    pass


# ---------------------------------------------------------------------------------------------
# Annotations. Every hand citation is listed in CITES with text its line must contain.

CITES = [
    (SH + 'rj_arith_fma64_variants_exec.h', 38, 'IsaFamily::Cdna3'),
    (SH + 'rj_arith_fma64_variants_exec.h', 50, '} else {'),
    (SH + 'rj_arith_float_exec.h', 379, 'compatibility_all_exec &&'),
    (SH + 'rj_arith_float_exec.h', 642, 'status_uses_exec'),
    (SH + 'rj_arith_float_exec.h', 659, 'write_mask != wave.exec()'),
    (SH + 'rj_arith_float_exec.h', 662, 'mul_f32_compatibility_staged'),
    (SH + 'dpp_sdwa_ops.h', 557, 'void bind'),
    (SH + 'dpp_sdwa_ops.h', 561, 'set_vgpr_write_mask(previous_ & mask)'),
    (VM + 'wavefront.h', 1395, 'vgpr_write_mask_ = lane_mask()'),
    (SH + 'rj_arith_compare_exec.h', 91, 'gfx950_constant_compare_reads_inputs'),
    (SH + 'mma_exec.h', 646, 'permute_a_lane'),
    (ARITH_INC + 'detail/rj_arith_mfma.h', 74, 'rj_arith_mfma_a_source_lane'),
    (ARITH_INC + 'internal/compatibility.h', 18, 'mul_f32_compatibility_staged'),
    (SH + 'fp_mode.h', 53, 'ScalarAtomicOp::FCMPSWAP'),
    (SH + 'fp_mode.h', 78, 'volatile Float old_value'),
    (SH + 'fp_mode.h', 80, 'old_value + source_value'),
    (SH + 'fp_mode.h', 84, 'ScalarAtomicOp::FMIN'),
    (SH + 'fp_mode.h', 122, 'select_source'),
    (SH + 'fp_mode.h', 161, 'bf16_to_f32(a) + util::bf16_to_f32(b)'),
    (SH + 'fp_mode.h', 168, 'left + right'),
    (VM + 'memory_pipeline.cpp', 1322, 'apply_fp_atomic'),
    (VM + 'memory_pipeline.cpp', 1636, 'atomic_add_packed_16'),
    (VM + 'memory_pipeline.cpp', 709, 'd.buffer_components'),
    (VM + 'atomic_op.h', 60, 'atomic_is_floating_point'),
    (VM + 'buffer_format.cpp', 136, 'uint32_t pack('),
    (VM + 'buffer_format.cpp', 195, '}'),
    (VM + 'buffer_format.cpp', 553, 'capture_buffer_format_store'),
    (VM + 'buffer_format.cpp', 881, 'complete_buffer_format_load'),
    (VM + 'buffer_format_detail.h', 42, 'unpack_buffer_component'),
    (VM + 'buffer_format_detail.h', 85, '}'),
]

# Sources outside the indexed headers (and outside the generated bodies) that call rj-arith or
# use the arithmetic semantics; anything else found by the sweep fails the run.
SWEEP_ALLOW = {
    'vm/amdgpu/arithmetic_policy.cpp': 'builds the arithmetic flags (rj_arith_limit_cpu_flags)',
    'vm/amdgpu/compute_unit.h': 'the arithmetic_flags() accessor',
    'vm/amdgpu/instruction_compute_unit_view.h': 'the arithmetic_flags() accessor',
    'vm/amdgpu/memory_wait_scoreboard.cpp': 'gfx1150 constant-compare operand reads',
    'vm/graphics/bvh_intersection.cpp': 'image BVH intersection (no CDNA encoding reaches it)',
    'vm/graphics/image_filter.h': 'image filtering (no CDNA encoding reaches it)',
}
_SWEEP = re.compile(r'\brj_arith_[a-z0-9_]+\s*\(|rocjitsu::arith::|RJ_ARITH_SEMANTICS|'
                    r'arithmetic_flags\(\)')

# Files of the memory-side host_fp/fp_policy routes; they must not read the arithmetic semantics.
MODE_FREE = [SH + 'fp_mode.h', VM + 'memory_pipeline.cpp', VM + 'buffer_format.cpp',
             VM + 'buffer_format_detail.h']

_STAGED = {
    'routes': [{
        'kind': 'internal', 'symbol': 'mul_f32_compatibility_staged',
        'arg': ('compatibility_mul', 'true'), 'binds_write_mask': True, 'modes': ('7',),
        'cond': 'DPP leaves EXEC lanes unwritten (write_mask != exec)',
        'cite': [SH + 'rj_arith_float_exec.h:642-643', SH + 'rj_arith_float_exec.h:659-662',
                 SH + 'dpp_sdwa_ops.h:557-561', VM + 'wavefront.h:1395'],
        'lean': 'none: C++ bridge outside the C API (' + ARITH_INC +
                'internal/compatibility.h:18)',
        'why_not': {'arg': 'compatibility_mul is false',
                    'binds_write_mask': 'no DPP write mask, so write_mask == exec'}}],
    'semantics': ['rj_arith_float_exec.h:643'],
}

_ALL_EXEC = {
    'notes': [{'arg': ('compatibility_all_exec', 'true'), 'modes': ('7',),
               'note': 'compatibility_all_exec: in Compatibility the entry runs on every EXEC lane, '
                       'DPP-suppressed writes included (their status is reported)',
               'cite': SH + 'rj_arith_float_exec.h:377-381'}],
    'semantics': ['rj_arith_float_exec.h:380'],
}

_CONST_CMP = {
    'notes': [{'modes': ('3', '7'),
               'note': 'constant predicates (F/TRU) read their operands, for FP status, when '
                       'DX10_CLAMP is clear',
               'cite': SH + 'rj_arith_compare_exec.h:89-95'}],
    'semantics': ['rj_arith_compare_exec.h:93', 'rj_arith_compare_exec.h:94'],
}


def _e(symbol, targs=None, cond=None):
    return {'kind': 'entry', 'symbol': symbol, 'targs': targs, 'cond': cond}


# Keyed by the name of the function the body calls. `targs`: the route needs these template
# arguments; `arg`: a /*name=*/ argument with this value; `binds_write_mask`: the body binds a DPP
# VGPR write mask; `cond`: a further condition, recorded in `when`; `modes`: the modes in which
# the route can run (others are `absent`).
HELPER_RULES = {
    'execute_ds_swizzle': {'routes': [_e('rj_arith_ds_swizzle_b32_w64')]},
    'execute_fmac64': {
        'routes': [_e('rj_arith_v_fmac_f64_w64_gfx950', targs=['true'])],
        'excluded': {
            'rj_arith_v_fmac_f64_w64_gfx942': 'CDNA3 only (' + SH +
                                              'rj_arith_fma64_variants_exec.h:38)',
            'rj_arith_v_fmac_f64_w32_gfx942': 'CDNA3 only (' + SH +
                                              'rj_arith_fma64_variants_exec.h:38)',
            'rj_arith_v_fmac_f64_w32_gfx1250': 'OldCdna = false only (' + SH +
                                               'rj_arith_fma64_variants_exec.h:50)'}},
    'execute_move32': {'routes': [_e('rj_arith_v_mov_b32_w64')]},
    'execute_pair_move': {'routes': [_e('rj_arith_v_pk_mov_b32_w64', targs=['true']),
                                     _e('rj_arith_v_mov_b64_w64', targs=['false'])]},
    'execute_permlane_swap': {'routes': [_e('rj_arith_v_permlane16_swap_b32_w64', targs=['16']),
                                         _e('rj_arith_v_permlane32_swap_b32_w64', targs=['32'])]},
    'execute_read_lane': {'routes': [_e('rj_arith_v_readfirstlane_b32_w64', targs=['true']),
                                     _e('rj_arith_v_readlane_b32_w64', targs=['false'])]},
    'execute_screen_partition': {'routes': [_e('rj_arith_v_screen_partition_4se_b32_w64')]},
    'execute_swap': {'routes': [_e('rj_arith_v_swap_b16_w64', targs=['true']),
                                _e('rj_arith_v_swap_b32_w64', targs=['false'])]},
    'execute_write_lane': {'routes': [_e('rj_arith_v_writelane_b32_w64')]},
    'try_cdna4_perm_b32': {'routes': [
        _e('rj_arith_v_perm_b32_w64', cond='selector (src2) is a VGPR'),
        _e('rj_arith_v_perm_b32_uniform_w64', cond='selector (src2) is uniform: SGPR or constant')]},
    'permute_a_lane': {'routes': [{
        'kind': 'internal', 'symbol': 'rj_arith_mfma_a_source_lane',
        'cite': [SH + 'mma_exec.h:646-649', ARITH_INC + 'detail/rj_arith_mfma.h:74-86'],
        'lean': '@mfmaASourceLane'}]},
    'execute_float_binary32': _STAGED,
    'execute_sdwa_binary32': _STAGED,
    'execute_sdwa_selection': _STAGED,
    'execute_float_unary32': _ALL_EXEC,
    'execute_cdna_float_unary': _ALL_EXEC,
    'gfx950_constant_compare_reads_inputs': _CONST_CMP,
}

# Floating-point memory atomics (atomic_op.h atomic_is_floating_point); the memory pipeline
# applies them (memory_pipeline.cpp apply_fp_atomic, atomic_add_packed_16).
FP_ATOMICS = {
    'FADD': ('host_fp', 'fp_mode::atomic_scalar FADD',
             'NaN, infinity and denormal cases in integer code; the sum is a host float/double add '
             '(round to nearest even by the host default)',
             [SH + 'fp_mode.h:78-80', VM + 'memory_pipeline.cpp:1320-1327']),
    'PK_ADD_F16': ('host_fp', 'fp_mode::atomic_add_packed_16 F16',
                   'each half: host _Float16 -> float add -> _Float16 (NaN and infinity cases in '
                   'integer code)', [SH + 'fp_mode.h:166-168', VM + 'memory_pipeline.cpp:1636']),
    'PK_ADD_BF16': ('host_fp', 'fp_mode::atomic_add_packed_16 BF16',
                    'each half: host float add of the widened BF16 values, rounded to BF16 '
                    '(NaN and infinity cases in integer code)',
                    [SH + 'fp_mode.h:161', VM + 'memory_pipeline.cpp:1636']),
    'FMIN': ('fp_policy', 'fp_mode::atomic_scalar FMIN',
             'bit-pattern ordering and NaN selection, no host floating point',
             [SH + 'fp_mode.h:84-122']),
    'FMAX': ('fp_policy', 'fp_mode::atomic_scalar FMAX',
             'bit-pattern ordering and NaN selection, no host floating point',
             [SH + 'fp_mode.h:84-122']),
    'FCMPSWAP': ('fp_policy', 'fp_mode::atomic_scalar FCMPSWAP',
                 'integer equality with NaN and signed-zero classification, no host floating point',
                 [SH + 'fp_mode.h:53-61']),
}

BUFFER_FORMAT = {
    'store': ('buffer format store conversion',
              'pack(): SNORM, USCALED, SSCALED, small floats and UNORM widths without a hwfloat '
              'model convert with host float/double',
              [VM + 'buffer_format.cpp:136-195', VM + 'buffer_format.cpp:553']),
    'load': ('buffer format load conversion',
             'unpack_buffer_component(): UNORM, SNORM, USCALED, SSCALED and 10/11-bit floats '
             'convert with host float',
             [VM + 'buffer_format_detail.h:42-85', VM + 'buffer_format.cpp:881',
              VM + 'memory_pipeline.cpp:709-710']),
}

# Host floating-point conversions in generated bodies.
HOST_FP_TEXT = {
    'double(std::bit_cast<float>(const_acc))': (
        'host FP32 -> FP64 widening of a non-VGPR src2',
        'src2 is one 32-bit word (an inline constant or an SGPR) widened by the host, where other '
        'modes read a 64-bit operand; exact for every non-NaN value, but the host conversion '
        '(x86 cvtss2sd) quiets a signalling NaN from an SGPR'),
}


# ---------------------------------------------------------------------------------------------
# Pinned inputs


def git_head(path):
    return subprocess.run(['git', '-C', path, 'rev-parse', 'HEAD'], check=True,
                          capture_output=True, text=True).stdout.strip()


def rs_path(rj, rel):
    return os.path.join(rj, '..', '..', rel)


def check_cites(rj):
    for rel, line, needle in CITES:
        with open(rs_path(rj, rel), encoding='utf-8') as f:
            lines = f.read().split('\n')
        if line > len(lines) or needle not in lines[line - 1]:
            raise RoutesError(f'citation {rel}:{line} does not contain {needle!r}')
    for rel in MODE_FREE:
        with open(rs_path(rj, rel), encoding='utf-8') as f:
            text = f.read()
        if 'RJ_ARITH_SEMANTICS' in text or 'arithmetic_flags' in text:
            raise RoutesError(f'{rel} reads the arithmetic semantics')


def sweep(rj, arch):
    """Sources the helper index does not cover that mention rj-arith or the semantics."""
    base = os.path.join(rj, 'lib/rocjitsu/src/rocjitsu')
    found = set()
    for dirpath, dirnames, files in os.walk(base):
        dirnames.sort()
        parts = os.path.relpath(dirpath, base).split(os.sep)
        amd = parts[:3] == ['isa', 'arch', 'amdgpu']
        if amd and len(parts) >= 4 and parts[3] not in ('shared', 'generated', arch):
            continue
        if amd and len(parts) >= 5 and parts[3] == 'generated' and parts[4] != 'shared':
            continue
        indexed = amd and len(parts) >= 4 and parts[3] in ('shared', 'generated', arch)
        for f in sorted(files):
            if not f.endswith(('.h', '.cpp', '.inc')) or (indexed and f.endswith('.h')):
                continue
            with open(os.path.join(dirpath, f), encoding='utf-8', errors='replace') as fh:
                if _SWEEP.search(fh.read()):
                    found.add(os.path.relpath(os.path.join(dirpath, f), base))
    if found != set(SWEEP_ALLOW):
        raise RoutesError(f'sources outside the helper index that mention rj-arith: unexpected '
                          f'{sorted(found - set(SWEEP_ALLOW))}, stale {sorted(set(SWEEP_ALLOW) - found)}')


def semantics_values(rj):
    path = rs_path(rj, ARITH_INC + 'detail/rj_arith_common.h')
    with open(path, encoding='utf-8') as f:
        text = f.read()
    out = {}
    for m in re.finditer(r'constexpr uint64_t (RJ_ARITH_SEMANTICS_\w+) = (\d+)ULL(?: << 16)?;',
                         text):
        if m.group(1) != 'RJ_ARITH_SEMANTICS_MASK':
            out[m.group(1)] = m.group(2)
    if sorted(out.values()) != sorted(MODES):
        raise RoutesError(f'unexpected semantics values {out}')
    return out


def fp_atomic_ops(rj):
    with open(rs_path(rj, VM + 'atomic_op.h'), encoding='utf-8') as f:
        text = f.read()
    m = re.search(r'atomic_is_floating_point\(AtomicOp op\) \{(.*?)\}', text, re.S)
    return set(re.findall(r'AtomicOp::(\w+)', m.group(1)))


class Arith:
    """The pinned lean-rj-arith inventory."""

    def __init__(self, root):
        with open(os.path.join(root, 'inventory', 'upstream.lock.json')) as f:
            self.lock = json.load(f)
        pkg = os.path.join(root, '.lake', 'packages', 'lean-rj-arith')
        self.commit = git_head(pkg)
        if self.commit != self.lock['lean_rj_arith']['commit']:
            raise RoutesError(f'lean-rj-arith package is at {self.commit}, the lock wants '
                              f'{self.lock["lean_rj_arith"]["commit"]}')
        base = os.path.join(pkg, 'inventory')
        with open(os.path.join(base, 'lean_status.json')) as f:
            st = json.load(f)
        if st['upstream_commit'] != self.lock['rocm_systems']['commit']:
            raise RoutesError('lean_status.json was generated at another rocm-systems commit')
        self.status = st['entries']
        self.modes = {}
        with open(os.path.join(base, 'db', 'semantic_mapping.jsonl')) as f:
            for line in f:
                d = json.loads(line)
                self.modes[d['entry']] = d.get('modes') or {}
        self.decided = {}
        self.decisions = {}
        with open(os.path.join(base, 'db', 'gaps.jsonl')) as f:
            for n, line in enumerate(f, 1):
                d = json.loads(line)
                if d.get('gap') not in ('G1', 'G3'):
                    continue
                if d.get('entry'):
                    self.decided.setdefault((d['entry'], str(d['mode'])), set()).add(
                        f'{d["gap"]} {d.get("function", "")}'.strip())
                elif d.get('decision'):
                    # the text is a numbered SPEC.md list item; drop its number
                    text = re.sub(r'^\d+\.\s+', '', d['decision']['text'])
                    self.decisions[d['gap']] = (d['title'], text, d['decision']['source'])
        partial = {e for e, v in self.status.items() if v['status'] == 'partial'}
        undecided = sorted(e for e in partial if not any(k[0] == e for k in self.decided))
        if undecided:
            raise RoutesError(f'partial entries without a decided gap pair: {undecided[:5]}')
        self.partial = partial
        layout = os.path.join(pkg, 'RjArith', 'Matrix', 'Layout.lean')
        with open(layout, encoding='utf-8') as f:
            for n, line in enumerate(f, 1):
                if line.startswith('def mfmaASourceLane '):
                    self.mfma_lane = f'RjArith/Matrix/Layout.lean:{n} mfmaASourceLane'
                    break
            else:
                raise RoutesError('mfmaASourceLane not found in the pinned lean-rj-arith')


# ---------------------------------------------------------------------------------------------
# Conditions in three-valued logic: True, False, or None (depends on operands)


def _toks(text):
    return spellings(tokenize(text))


def _split(ss, op):
    parts, cur, depth = [], [], 0
    for s in ss:
        if s in ('(', '[', '{'):
            depth += 1
        elif s in (')', ']', '}'):
            depth -= 1
        if s == op and depth == 0:
            parts.append(cur)
            cur = []
        else:
            cur.append(s)
    parts.append(cur)
    return parts


def _wrapped(ss):
    return len(ss) >= 2 and ss[0] == '(' and match_close(ss, 0) == len(ss) - 1


class Env:
    """Body locals that carry the arithmetic semantics."""

    def __init__(self, sem):
        self.sem = sem
        self.vars = set()   # flags & RJ_ARITH_SEMANTICS_MASK
        self.bools = {}     # a semantics condition
        self.facts = {}     # atoms a preceding guard decided (DPP/SDWA after the dispatch)

    def mentions(self, ss):
        return any(s in self.sem or s in self.vars or s in self.bools or
                   s == 'RJ_ARITH_SEMANTICS_MASK' for s in ss)

    def is_semantics(self, ss):
        while _wrapped(ss):
            ss = ss[1:-1]
        if len(ss) == 1:
            return ss[0] in self.vars
        return (len(ss) >= 5 and ss[-1] == 'RJ_ARITH_SEMANTICS_MASK' and ss[-2] == '&' and
                ss[-5:-2] == ['arithmetic_flags', '(', ')'] and
                not any(s in ('&&', '||', '?', '==', '!=', '|') for s in ss[:-2]))

    def bind(self, p):
        """A declaration: record a semantics local; True when it is one."""
        init = p.get('init')
        if not isinstance(init, str):
            return False
        ss = _toks(init)
        if not self.mentions(ss):
            return False
        if self.is_semantics(ss):
            self.vars.add(p['name'])
        else:
            for m in MODES:
                self.eval(ss, m)        # must be a condition the evaluator understands
            self.bools[p['name']] = ss
        return True

    def eval(self, ss, mode):
        if len(_split(ss, '?')) > 1:
            if self.mentions(ss):
                raise RoutesError(f'semantics condition with a ternary: {" ".join(ss)}')
            return None
        for op, any_, all_ in (('||', True, False), ('&&', False, True)):
            parts = _split(ss, op)
            if len(parts) > 1:
                vals = [self.eval(p, mode) for p in parts]
                if any_ in vals:
                    return any_
                if all(v is all_ for v in vals):
                    return all_
                return None
        if ss[0] == '!' and (len(ss) == 2 or _wrapped(ss[1:])):
            v = self.eval(ss[1:], mode)
            return None if v is None else not v
        if _wrapped(ss):
            return self.eval(ss[1:-1], mode)
        if tuple(ss) in self.facts:
            return self.facts[tuple(ss)]
        if len(ss) == 1 and ss[0] in self.bools:
            return self.eval(self.bools[ss[0]], mode)
        for op in ('==', '!='):
            parts = _split(ss, op)
            if len(parts) == 2:
                a, b = parts
                if self.is_semantics(b):
                    a, b = b, a
                if self.is_semantics(a) and len(b) == 1 and b[0] in self.sem:
                    eq = self.sem[b[0]] == mode
                    return eq if op == '==' else not eq
        if self.mentions(ss):
            raise RoutesError(f'semantics condition outside the evaluator: {" ".join(ss)}')
        return None

    def eval_path(self, path, mode):
        v = True
        for ss, neg in path:
            x = self.eval(ss, mode)
            if neg and x is not None:
                x = not x
            if x is False:
                return False
            if x is None:
                v = None
        return v


def ternaries(ss):
    """(condition start, `?`, `:`, end) of every conditional expression in a token list."""
    out = []
    for q, s in enumerate(ss):
        if s != '?':
            continue
        depth, start = 0, 0
        for k in range(q - 1, -1, -1):
            t = ss[k]
            if t in (')', ']', '}'):
                depth += 1
            elif t in ('(', '[', '{'):
                if depth == 0:
                    start = k + 1
                    break
                depth -= 1
            elif depth == 0 and t in (',', '=', 'return', ';', '?', ':', '&&', '||'):
                start = k + 1
                break
        depth, nested, colon, end = 0, 0, None, len(ss)
        for k in range(q + 1, len(ss)):
            t = ss[k]
            if t in ('(', '[', '{'):
                depth += 1
            elif t in (')', ']', '}'):
                if depth == 0:
                    end = k
                    break
                depth -= 1
            elif depth == 0 and t == '?':
                nested += 1
            elif depth == 0 and t == ':':
                if nested:
                    nested -= 1
                elif colon is None:
                    colon = k
            elif depth == 0 and colon is not None and t in (',', ';'):
                end = k
                break
        if colon is None:
            raise RoutesError(f'unbalanced conditional expression: {" ".join(ss)}')
        out.append((start, q, colon, end))
    return out


def arm_conditions(terns, ss, i):
    out = []
    for start, q, colon, end in terns:
        if q < i < colon:
            out.append((ss[start:q], False))
        elif colon < i < end:
            out.append((ss[start:q], True))
    return out


def _cond_text(ss, neg):
    t = pretty(ss)
    return f'!({t})' if neg else t


# ---------------------------------------------------------------------------------------------
# Helper closures


class Helpers:
    def __init__(self, rj, arch):
        s = os.path.join(rj, 'lib/rocjitsu/src/rocjitsu/isa/arch/amdgpu')
        dirs = [os.path.join(s, 'shared'), os.path.join(s, 'generated', 'shared'),
                os.path.join(s, arch)]
        self.defs = helper_index.index([d for d in dirs if os.path.isdir(d)],
                                       os.path.join(rj, '..', '..'))
        self.cache = {}
        self.checked = set()
        self.used = set()
        self.external = collections.defaultdict(set)

    def closure(self, name):
        if name not in self.cache:
            self.cache[name] = helper_index.closure(self.defs, name)
        return self.cache[name]

    def relevant(self, name):
        c = self.closure(name)
        return bool(c['entries'] or c['internal'] or c['semantics'] or c['host_fp'])

    def check(self, name):
        """The closure of `name` against its HELPER_RULES annotation."""
        if name in self.checked:
            return
        self.checked.add(name)
        c = self.closure(name)
        rule = HELPER_RULES.get(name)
        if rule is None:
            raise RoutesError(f'{name}: closure reaches {sorted(c["entries"])} '
                              f'{sorted(c["internal"])} {c["semantics"]} {c["host_fp"]}; '
                              'add a HELPER_RULES entry')
        routed = {r['symbol'] for r in rule.get('routes', ())}
        excluded = set(rule.get('excluded', {}))
        names = dict(c['entries'])
        names.update(c['internal'])
        for sym, sites in sorted(names.items()):
            if sym in routed or sym in excluded or wave32_arm(sym, sites, c):
                continue
            raise RoutesError(f'{name}: {sym} at {sites} is not annotated in HELPER_RULES')
        for sym in sorted(routed | excluded):
            if sym not in names:
                raise RoutesError(f'{name}: HELPER_RULES names {sym}, the closure does not')
        sites = {os.path.basename(s.split()[0]) for s in c['semantics']}
        want = set(rule.get('semantics', ()))
        if sites != want:
            raise RoutesError(f'{name}: semantics uses {sorted(sites)}, annotated {sorted(want)}')
        if c['host_fp']:
            raise RoutesError(f'{name}: host floating point in the closure: {c["host_fp"]}')


def wave32_arm(sym, sites, clo):
    if not re.search(r'_w32(?:_gfx\d+)?$', sym):
        return False
    sibling = set(clo['entries'].get(re.sub(r'_w32(?=$|_gfx)', '_w64', sym), ()))
    waves = set()
    for s in clo['wave']:
        f, n = s.rsplit(':', 1)
        waves.add((f, int(n)))
    for s in sites:
        f, n = s.rsplit(':', 1)
        if s in sibling or any((f, k) in waves for k in range(int(n) - 3, int(n) + 1)):
            continue
        return False
    return True


# ---------------------------------------------------------------------------------------------
# One record


def _texts(p):
    """(text, role) of a part's expressions; role `arg` for call arguments."""
    if p['k'] == 'raw':
        return [(p['text'], 'expr')]
    if p['k'] == 'call':
        return ([(p['fn'] + '()', 'fn')] + [(t, 'targ') for t in p.get('targs', ())] +
                [(a['v'], 'arg') for a in p['args'] if 'v' in a])
    return [(t, 'expr') for t in shapes.texts(p) if isinstance(t, str)]


def _call_spans(ss):
    """(callee path, name index, open paren, close paren) of the calls in a token list."""
    out = []
    for path, i in callees(ss):
        j = i + 1
        if j < len(ss) and ss[j] == '<' and opens_template(ss, j):
            j = template_close(ss, j) + 1
        out.append((path, i, j, match_close(ss, j)))
    return out


def _targs(ss, i):
    j = i + 1
    if j < len(ss) and ss[j] == '<' and opens_template(ss, j):
        c = template_close(ss, j)
        return [' '.join(a) for a in split_top(ss[j + 1:c])]
    return None


def _host_fp_sites(ss):
    """(start, end) of host floating-point conversions: `float(`/`double(` functional casts and
    static_cast<float|double>; outermost only."""
    spans = []
    for k, s in enumerate(ss):
        if s in ('float', 'double') and k + 1 < len(ss) and ss[k + 1] == '(' and \
                (k == 0 or ss[k - 1] != '<'):
            spans.append((k, match_close(ss, k + 1)))
        elif s == 'static_cast' and ss[k + 1:k + 4] in (['<', 'float', '>'],
                                                         ['<', 'double', '>']):
            spans.append((k, match_close(ss, k + 4)))
    return [sp for sp in spans if not any(o[0] < sp[0] and sp[1] <= o[1] for o in spans)]


class Record:
    def __init__(self, rec, env, helpers, arith, fp_ops):
        self.rec = rec
        self.env = env
        self.helpers = helpers
        self.arith = arith
        self.fp_ops = fp_ops
        self.state = {m: 'runs' for m in MODES}
        self.routes = {}
        self.excluded = set()
        self.notes = []
        self.binds_write_mask = any(
            p['k'] == 'call' and p['fn'] == 'dpp_write_mask_scope_.bind'
            for p in shapes.walk(rec['parts']))
        self.direct = set()
        self.dead = 0

    # -- walk ----------------------------------------------------------------------------------

    def walk(self, parts, path):
        for p in parts:
            k = p['k']
            consumed = None
            if k == 'guard' and p['g'] == 'semantics_decl':
                self.env.vars.add('semantics')
                consumed = 'all'
            elif k == 'guard' and p['g'].startswith('modifier_dispatch_'):
                # the body returns after execute_modifier_impl for these encodings
                for enc in p['g'][len('modifier_dispatch_'):].split('_'):
                    self.env.facts[('inst_', '.', p['v']['f'], '==', 'amdgpu', '::',
                                    'SRC_' + enc.upper())] = False
            elif k == 'decl' and self.env.bind(p):
                consumed = 'all'
            elif k == 'guard' and p['g'] == 'reject':
                consumed = p['v']['if']
            elif k == 'if':
                consumed = p['cond']
            self.visit(p, path, consumed)
            if k == 'guard' and p['g'] == 'reject':
                self.reject(path + [(_toks(p['v']['if']), False)])
            elif k == 'if':
                c = _toks(p['cond'])
                self.walk(p['then'], path + [(c, False)])
                if 'elif' in p:
                    self.walk([p['elif']], path + [(c, True)])
                elif 'else' in p:
                    self.walk(p['else'], path + [(c, True)])
            elif k in ('for', 'block'):
                self.walk(p['body'], path)
            for v in shapes.values_of(p):
                if isinstance(v, dict) and v.get('t') == 'lambda':
                    self.walk(v['body'], path)

    def reject(self, path):
        if not any(self.env.mentions(ss) for ss, _ in path):
            return
        for m in MODES:
            v = self.env.eval_path(path, m)
            if v is True:
                self.state[m] = 'rejected'
            elif v is None and self.state[m] == 'runs':
                self.state[m] = 'conditional'

    def snapshot(self, path, allowed=None):
        out = {}
        for m in MODES:
            if (allowed is not None and m not in allowed) or self.env.eval_path(path, m) is False:
                out[m] = 'absent'
            else:
                out[m] = self.state[m]
        return out

    def when(self, path):
        return [_cond_text(ss, neg) for ss, neg in path if not self.env.mentions(ss)]

    # -- routes --------------------------------------------------------------------------------

    def add(self, kind, symbol, via, path, extra=None, allowed=None, **info):
        when = self.when(path) + ([extra] if extra else [])
        key = (kind, symbol, via, tuple(when))
        modes = self.snapshot(path, allowed)
        if key in self.routes:
            old = self.routes[key]['modes']
            for m in MODES:
                if PATH_ORDER.index(modes[m]) > PATH_ORDER.index(old[m]):
                    old[m] = modes[m]
            return
        self.routes[key] = dict(kind=kind, symbol=symbol, via=via, when=when, modes=modes, **info)

    def visit(self, p, path, consumed):
        texts = _texts(p)
        self.part_names = {s for t, _ in texts for s in _toks(t) if s.startswith('rj_arith_')}
        for text, role in texts:
            ss = _toks(text)
            terns = ternaries(ss)
            if self.env.mentions(ss) and consumed != 'all' and text != consumed:
                inside = set()
                for start, q, _, _ in terns:
                    inside.update(range(start, q))
                if any(self.env.mentions([s]) for k, s in enumerate(ss) if k not in inside):
                    raise RoutesError(f'{self.rec["class"]} {self.rec["body"]}: semantics use '
                                      f'outside the routing analysis: {text}')
            spans = None
            for i, s in enumerate(ss):
                if not (s.startswith('rj_arith_') and (i + 1 == len(ss) or ss[i + 1] in VALUE_NEXT)):
                    continue
                if spans is None:
                    spans = _call_spans(ss)
                here = path + arm_conditions(terns, ss, i)
                if i + 1 < len(ss) and ss[i + 1] == '(':
                    via = 'direct'
                elif role == 'arg':
                    via = p['fn']
                else:
                    inner = [c for c in spans if c[2] < i < c[3]]
                    via = max(inner, key=lambda c: c[2])[0] if inner else '?'
                self.entry(s, via, here)
            for cpath, i, *_ in (spans if spans is not None else _call_spans(ss)):
                if '.' in cpath or '->' in cpath or cpath.startswith('std::'):
                    continue
                name = cpath.split('::')[-1]
                if name not in self.helpers.defs:
                    if not (name.startswith('rj_arith_') or _CASTS.fullmatch(name)):
                        self.helpers.external[cpath].add(self.rec['class'])
                    continue
                if not self.helpers.relevant(name):
                    continue
                self.helpers.check(name)
                self.helpers.used.add(name)
                call = p if p['k'] == 'call' and p['fn'] == cpath and role == 'fn' else None
                targs = (call.get('targs') if call else _targs(ss, i))
                self.helper(name, cpath, targs, call, path + arm_conditions(terns, ss, i))
            for a, b in _host_fp_sites(ss):
                site = _compact(ss[a:b + 1])
                if site not in HOST_FP_TEXT:
                    raise RoutesError(f'{self.rec["class"]}: host floating point outside the '
                                      f'annotations: {site}')
                symbol, note = HOST_FP_TEXT[site]
                self.add('host_fp', symbol, 'direct', path + arm_conditions(terns, ss, a),
                         note=note, site=site, cite=[self.rec['upstream']])
        if p['k'] == 'assign' and p['lhs'].endswith('atomic_op') and isinstance(p['rhs'], str):
            op = p['rhs'].split('::')[-1]
            if op in self.fp_ops:
                if op not in FP_ATOMICS:
                    raise RoutesError(f'floating-point atomic {op} is not annotated')
                kind, symbol, note, cite = FP_ATOMICS[op]
                self.add(kind, symbol, 'memory pipeline', path, note=note, cite=cite)

    def entry(self, sym, via, path):
        self.direct.add(sym)
        m = re.fullmatch(r'(rj_arith_\w+?)_w(32|64)(?:_gfx\d+)?', sym)
        if m and m.group(2) == '32':
            sib = re.compile(re.escape(m.group(1)) + r'_w64(?:_gfx\d+)?')
            if not any(sib.fullmatch(n) for n in self.part_names):
                raise RoutesError(f'{self.rec["class"]}: {sym} without its Wave64 sibling')
            self.excluded.add((sym, 'Wave32 entry; the helper selects by wf_size()'))
            return
        self.add('entry', sym, via, path)

    def helper(self, name, cpath, targs, call, path):
        rule = HELPER_RULES[name]
        clo = self.helpers.closure(name)
        names = dict(clo['entries'])
        names.update(clo['internal'])
        chosen = set()
        for r in rule.get('routes', ()):
            why = None
            if r.get('targs') is not None and targs != r['targs']:
                why = f'template arguments <{", ".join(targs or [])}>'
            elif r.get('arg'):
                if call is None:
                    raise RoutesError(f'{self.rec["class"]}: {name} needs named arguments')
                named = {a.get('name'): a.get('v') for a in call['args']}
                if named.get(r['arg'][0]) != r['arg'][1]:
                    why = r['why_not']['arg']
            if why is None and r.get('binds_write_mask') and not self.binds_write_mask:
                why = r['why_not']['binds_write_mask']
            if why is not None:
                self.excluded.add((r['symbol'], f'{name}: {why}'))
                continue
            chosen.add(r['symbol'])
            cite = list(r.get('cite') or [])
            cite += [s for s in names.get(r['symbol'], ()) if not _covered(s, cite)]
            info = {'cite': sorted(set(cite))}
            if r['kind'] == 'internal':
                info['lean'] = (self.arith.mfma_lane if r['lean'] == '@mfmaASourceLane'
                                else r['lean'])
            self.add(r['kind'], r['symbol'], cpath, path, extra=r.get('cond'),
                     allowed=r.get('modes'), **info)
        for sym, reason in rule.get('excluded', {}).items():
            self.excluded.add((sym, f'{name}: {reason}'))
        for sym, sites in names.items():
            if sym not in chosen and sym not in rule.get('excluded', {}) and \
                    wave32_arm(sym, sites, clo):
                self.excluded.add((sym, f'{name}: Wave32 arm (wf_size() == 32)'))
        for n in rule.get('notes', ()):
            if n.get('arg'):
                named = {a.get('name'): a.get('v') for a in (call or {}).get('args', ())}
                if named.get(n['arg'][0]) != n['arg'][1]:
                    continue
            note = {'via': cpath, 'modes': list(n['modes']), 'note': n['note'], 'cite': n['cite']}
            if note not in self.notes:
                self.notes.append(note)

    def buffer_format(self):
        cs = set()
        for p in shapes.walk(self.rec['parts']):
            for text, _ in _texts(p):
                cs.update(c for c, _ in callees(_toks(text)))
        if 'amdgpu::capture_buffer_format_store' in cs:
            kind = 'store'
        elif 'amdgpu::prepare_buffer_format' in cs:
            kind = 'load'
        else:
            return
        symbol, note, cite = BUFFER_FORMAT[kind]
        self.add('host_fp', symbol, 'memory pipeline', [],
                 extra='number format UNORM, SNORM, USCALED, SSCALED or a 10/11-bit float',
                 note=note, cite=cite)

    def run(self):
        self.walk(self.rec['parts'], [])
        self.buffer_format()
        if self.direct != set(self.rec['entries']):
            raise RoutesError(f'{self.rec["class"]} {self.rec["body"]}: rj_arith references '
                              f'{sorted(self.direct)} differ from the record\'s entries '
                              f'{sorted(self.rec["entries"])}')
        routes = []
        for key in sorted(self.routes, key=lambda k: (('entry', 'internal', 'host_fp',
                                                       'fp_policy').index(k[0]), k[1], k[2], k[3])):
            r = self.routes[key]
            if all(v == 'absent' for v in r['modes'].values()):
                # a branch a preceding guard rules out (SDWA after the DPP/SDWA dispatch)
                self.excluded.add((r['symbol'], 'dead branch: ' + ' && '.join(r['when']) +
                                   ' cannot hold after the DPP/SDWA dispatch'))
                self.dead += 1
                continue
            routes.append(self.join(r))
        return routes

    def join(self, r):
        out = {'kind': r['kind'], 'symbol': r['symbol'], 'via': r['via'], 'when': r['when']}
        if r['kind'] == 'entry':
            m = re.fullmatch(r'rj_arith_(\w+?)(?:_w(32|64))?(?:_(gfx\d+))?', r['symbol'])
            st = self.arith.status.get(r['symbol'])
            if st is None:
                raise RoutesError(f'{r["symbol"]} is not a registered lean-rj-arith entry')
            out['wave'] = int(m.group(2)) if m.group(2) else None
            out['arch_suffix'] = m.group(3)
            out['registered'] = True
            out['lean_status'] = st['status']
            sm = self.arith.modes.get(r['symbol'], {})
            modes = {}
            for mode in MODES:
                d = sm.get(mode, {})
                modes[mode] = {'path': r['modes'][mode], 'support': d.get('support'),
                               'gaps': d.get('gaps', []),
                               'lean': ('notTranslated' if (r['symbol'], mode) in self.arith.decided
                                        else 'translated')}
            out['modes'] = modes
        else:
            out['registered'] = False
            out['modes'] = {m: {'path': r['modes'][m]} for m in MODES}
        for k in ('lean', 'note', 'site', 'cite'):
            if k in r:
                out[k] = r[k]
        return out


def _covered(site, cites):
    f, n = site.rsplit(':', 1)
    for c in cites:
        cf, rng = c.rsplit(':', 1)
        lo, _, hi = rng.partition('-')
        if cf == f and int(lo) <= int(n) <= int(hi or lo):
            return True
    return False


def _compact(ss):
    out = []
    for i, s in enumerate(ss):
        if i and is_ident(s) and is_ident(ss[i - 1]):
            out.append(' ')
        out.append(s)
    return ''.join(out)


# ---------------------------------------------------------------------------------------------
# The matrix


def build(arch, rj, root):
    if arch not in TARGETS:
        raise RoutesError(f'no target for {arch} (known: {sorted(TARGETS)})')
    target, wave = TARGETS[arch]
    check_cites(rj)
    sweep(rj, arch)
    sem = semantics_values(rj)
    fp_ops = fp_atomic_ops(rj)
    if not fp_ops <= set(FP_ATOMICS):
        raise RoutesError(f'floating-point atomics without annotation: {fp_ops - set(FP_ATOMICS)}')
    arith = Arith(root)
    helpers = Helpers(rj, arch)
    base = os.path.join(root, 'inventory', 'isa', arch)
    forms = {}
    with open(os.path.join(base, 'forms.jsonl')) as f:
        for line in f:
            d = json.loads(line)
            forms[d['id']] = d
    rows = []
    with open(os.path.join(base, 'execspec.jsonl')) as f:
        recs = [json.loads(line) for line in f]
    for rec in recs:
        form = forms[rec['id']]
        if form['class'] != rec['class']:
            raise RoutesError(f'{rec["id"]}: execspec {rec["class"]}, forms {form["class"]}')
        r = Record(rec, Env(sem), helpers, arith, fp_ops)
        routes = r.run()
        rows.append({
            'arch': arch, 'target': target, 'wave': wave, 'id': rec['id'], 'class': rec['class'],
            'mnemonic': form['mnemonic'], 'encoding': form['encoding'], 'body': rec['body'],
            'shape': rec['shape'], 'upstream': rec['upstream'], 'routes': routes,
            'excluded': [{'symbol': s, 'why': w} for s, w in sorted(r.excluded)],
            'notes': r.notes,
        })
    unused = sorted(set(HELPER_RULES) - helpers.used)
    if unused:
        raise RoutesError(f'HELPER_RULES entries no body reaches: {unused}')
    return rows, recs, forms, arith, helpers, sem


def write_jsonl(path, rows):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w') as f:
        for r in rows:
            f.write(json.dumps(r, separators=(',', ':')) + '\n')


# ---------------------------------------------------------------------------------------------
# Report


def _reachable(mode):
    return mode['path'] in ('runs', 'conditional')


def report(arch, rows, recs, forms, arith, helpers, sem, root, rj):
    target, wave = TARGETS[arch]
    L = []
    w = L.append
    w(f'# {arch} reachable arithmetic routes ({target}, Wave{wave})')
    w('')
    w(f'Generated by `tools/execspec/routes.py --arch {arch}` (do not edit) from '
      f'`inventory/isa/{arch}/execspec.jsonl`, the pinned rocjitsu helper headers and the '
      f'lean-rj-arith inventory at {arith.commit[:7]}. Matrix: '
      f'`inventory/isa/{arch}/arith_routes.jsonl` (one line per class and body); field '
      'meanings in the generator\'s docstring.')
    w('')
    # -- totals
    classes = {r['id'] for r in rows}
    with_routes = {r['id'] for r in rows if r['routes']}
    by_kind = collections.Counter()
    syms = collections.defaultdict(set)
    for r in rows:
        for x in r['routes']:
            by_kind[x['kind']] += 1
            syms[x['kind']].add(x['symbol'])
    excl = collections.Counter()
    for r in rows:
        for e in r['excluded']:
            excl['Wave32' if 'Wave32' in e['why'] else
                 'dead' if e['why'].startswith('dead branch') else 'other'] += 1
    w('## Totals')
    w('')
    w('| | count |')
    w('|---|---|')
    w(f'| classes / bodies | {len(classes):,} / {len(rows):,} |')
    w(f'| classes with an arithmetic route | {len(with_routes):,} |')
    for k in ('entry', 'internal', 'host_fp', 'fp_policy'):
        w(f'| {k} routes (distinct symbols) | {by_kind[k]:,} ({len(syms[k]):,}) |')
    w(f'| entry references the target cannot reach: Wave32 / dead branch / other | '
      f'{excl["Wave32"]:,} / {excl["dead"]:,} / {excl["other"]:,} |')
    w('')
    none = collections.Counter()
    for r in rows:
        if r['body'] == 'impl' and r['id'] not in with_routes:
            none[r['shape'].split(':')[0]] += 1
    w('Classes without an arithmetic route, by execute_impl shape: ' +
      ', '.join(f'{k} {v}' for k, v in sorted(none.items())) + '.')
    dead = sorted({(r['class'], r['body']) for r in rows for e in r['excluded']
                   if e['why'].startswith('dead branch')})
    if dead:
        w('')
        w(f'{len(dead)} bodies keep a branch that a preceding guard rules out (an SDWA branch '
          'after `if (src0 == SRC_DPP || src0 == SRC_SDWA) { execute_modifier_impl(wf); return; }`); '
          'its entry is listed under `excluded` as a dead branch: ' +
          ', '.join(f'{c} ({b})' for c, b in dead[:5]) + (', ...' if len(dead) > 5 else '') + '.')
    w('')
    # -- not translated
    pairs = collections.defaultdict(set)
    path_of = collections.defaultdict(set)
    for r in rows:
        for x in r['routes']:
            if x['kind'] != 'entry':
                continue
            for m, d in x['modes'].items():
                if _reachable(d) and d['lean'] == 'notTranslated':
                    pairs[(x['symbol'], m)].add((r['mnemonic'] + ' ' + r['encoding'], r['body']))
                    path_of[(x['symbol'], m)].add(d['path'])
    w('## Reachable (entry, mode) pairs that are notTranslated')
    w('')
    w('A pair is notTranslated when lean-rj-arith decided it (gaps.jsonl G1/G3: host libm '
      'dependence; the Lean mirror returns `RjError.notTranslated`). Reachable: some path to the '
      'entry runs in the mode (`runs` or `conditional`).')
    for g, (title, text, source) in sorted(arith.decisions.items()):
        w(f'- {g} ({title}): {text} ({source})')
    w('')
    w('| entry | mode | gap | path | instructions (bodies) |')
    w('|---|---|---|---|---|')
    for (sym, m) in sorted(pairs, key=lambda k: (k[0], int(k[1]))):
        who = sorted(pairs[(sym, m)])
        names = ', '.join(f'{n} ({b})' if b == 'modifier' else n for n, b in who)
        w(f'| `{sym}` | {m} | {"; ".join(sorted(arith.decided[(sym, m)]))} | '
          f'{"/".join(sorted(path_of[(sym, m)]))} | {names} |')
    w('')
    w(f'{len(pairs)} pairs over {len({s for s, _ in pairs})} entries.')
    w('')
    # -- partial entries
    reach = collections.defaultdict(lambda: collections.defaultdict(set))
    for r in rows:
        for x in r['routes']:
            if x['kind'] == 'entry':
                for m, d in x['modes'].items():
                    reach[x['symbol']][m].add(d['path'])
    reach_partial = sorted(s for s in reach if s in arith.partial)
    w('## Reachable partial entries')
    w('')
    w(f'lean-rj-arith marks {len(arith.partial)} of {len(arith.status):,} entries partial '
      f'library-wide; {len(reach_partial)} of them are reachable on {target}. '
      f'{len([s for s in reach if s not in arith.partial])} reachable entries are passing.')
    w('')
    w('| entry | notTranslated modes | their path on ' + target + ' |')
    w('|---|---|---|')
    for s in reach_partial:
        nt = sorted((m for (e, m) in arith.decided if e == s), key=int)
        w(f'| `{s}` | {", ".join(nt)} | ' +
          '; '.join(f'{m}: {"/".join(sorted(reach[s][m]))}' for m in nt) + ' |')
    w('')
    # -- modes
    w('## Modes on the paths')
    w('')
    w('Path state per mode of every route (0 loose, 1 best effort, 2 strict, 3 strict with '
      'FP status, 7 compatibility):')
    w('')
    sig = collections.Counter()
    sig_cls = collections.defaultdict(set)
    for r in rows:
        for x in r['routes']:
            k = tuple(x['modes'][m]['path'] for m in MODES)
            sig[(x['kind'], k)] += 1
            sig_cls[(x['kind'], k)].add(r['id'])
    w('| route kind | ' + ' | '.join(f'mode {m}' for m in MODES) + ' | routes | classes |')
    w('|---|' + '---|' * (len(MODES) + 2))
    for (kind, k), n in sorted(sig.items(), key=lambda kv: (-kv[1], kv[0])):
        w(f'| {kind} | ' + ' | '.join(k) + f' | {n:,} | {len(sig_cls[(kind, k)]):,} |')
    w('')
    conds = collections.Counter()
    for rec in recs:
        for p in shapes.walk(rec['parts']):
            if p['k'] == 'guard' and p['g'] == 'reject' and 'SEMANTICS' in p['v']['if']:
                conds[p['v']['if']] += 1
    w('Semantics guards in the bodies (`reject`, evaluated per mode):')
    w('')
    w('| guard condition | bodies |')
    w('|---|---|')
    for c, n in sorted(conds.items(), key=lambda kv: (-kv[1], kv[0])):
        w(f'| `{c}` | {n} |')
    w('')
    sup = collections.Counter()
    for r in rows:
        for x in r['routes']:
            if x['kind'] == 'entry':
                for m, d in x['modes'].items():
                    if _reachable(d) and d['support'] != 'ok':
                        sup[(m, d['support'])] += 1
    w('Reachable entry routes whose entry does not accept the mode itself (semantic_mapping '
      '`support`; the entry returns an error the body reports): ' +
      (', '.join(f'mode {m} {s}: {n}' for (m, s), n in sorted(sup.items())) or 'none') + '.')
    w('')
    # -- outside the registered entries
    w('## Arithmetic outside the registered entries')
    w('')
    w('| route | symbol | via | when | modes | instructions (bodies) | Lean | cite |')
    w('|---|---|---|---|---|---|---|---|')
    groups = collections.defaultdict(list)
    for r in rows:
        for x in r['routes']:
            if x['kind'] == 'entry':
                continue
            runs = [m for m in MODES if _reachable(x['modes'][m])]
            key = (x['kind'], x['symbol'], x['via'].split('::')[-1], tuple(runs),
                   x.get('lean', ''))
            groups[key].append((r, x))
    for key in sorted(groups):
        kind, sym, via, runs, lean = key
        items = groups[key]
        cite = sorted({c for _, x in items for c in x.get('cite', ())})
        when = sorted({'; '.join(x['when']) for _, x in items if x['when']})
        bodies = collections.Counter(r['body'] for r, _ in items)
        n_cls = len({r['id'] for r, _ in items})
        w(f'| {kind} | `{sym}` | {via} | {" / ".join(f"`{t}`" for t in when[:3])}'
          f'{" ..." if len(when) > 3 else ""} | {",".join(runs)} | {n_cls} classes '
          f'({", ".join(f"{b} {n}" for b, n in sorted(bodies.items()))}) | {lean or "-"} | '
          f'{"; ".join(cite)} |')
    w('')
    seen = set()
    for key in sorted(groups):
        x = groups[key][0][1]
        if x.get('note') and (key[1], x['note']) not in seen:
            seen.add((key[1], x['note']))
            w(f'- `{key[1]}`: {x["note"]}')
    w('')
    # comparison with p0-inventory
    join = []
    with open(os.path.join(root, 'inventory', 'isa', arch, 'arith_join.jsonl')) as f:
        join = [json.loads(line) for line in f]
    cand = collections.defaultdict(set)
    direct_inv = collections.defaultdict(set)
    for j in join:
        (cand if j['reference'] == 'helper_candidate' else direct_inv)[j['class']].add(j['symbol'])
    routed = collections.defaultdict(set)
    named = collections.defaultdict(set)
    for r in rows:
        for x in r['routes']:
            routed[r['class']].add(x['symbol'])
    for rec in recs:
        named[rec['class']].update(rec['entries'])
    diff_direct = sorted(c for c in set(direct_inv) | set(named) if direct_inv[c] != named[c])
    n_cand = sum(len(v) for v in cand.values())
    n_sel = sum(len(v & routed[c]) for c, v in cand.items())
    w('Comparison with p0-inventory (`inventory/isa/' + arch + '/arith_join.jsonl`): the rj_arith '
      f'symbols the bodies name agree with its `direct` rows for '
      f'{len(set(direct_inv) | set(named)) - len(diff_direct)} of '
      f'{len(set(direct_inv) | set(named))} classes' +
      (f' (differences: {", ".join(diff_direct[:10])})' if diff_direct else '') +
      f'; of its {n_cand} `helper_candidate` rows (an over-approximation), {n_sel} are reachable '
      f'here and {n_cand - n_sel} are not (Wave32 arms, other instantiations or targets).')
    staged_forms = sorted(f['class'] for f in forms.values()
                          if any('mul_f32_compatibility_staged' in s
                                 for s in f.get('internal_arith', []) +
                                 f.get('helper_internal_arith', [])))
    staged_here = sorted({r['class'] + (' (modifier)' if r['body'] == 'modifier' else '')
                          for r in rows for x in r['routes']
                          if x['symbol'] == 'mul_f32_compatibility_staged'})
    w(f'forms.jsonl lists `mul_f32_compatibility_staged` in the helper closure of '
      f'{len(staged_forms)} classes; it is reachable in {", ".join(staged_here) or "none"} '
      '(the others pass compatibility_mul = false or bind no DPP write mask).')
    w('')
    # -- notes
    w('## Mode-dependent helper behaviour on reachable routes')
    w('')
    w('| via | modes | behaviour | bodies | cite |')
    w('|---|---|---|---|---|')
    nb = collections.Counter()
    for r in rows:
        for n in r['notes']:
            k = (n['via'].split('::')[-1], ','.join(n['modes']), n['note'], n['cite'])
            nb[k] += 1
    for k, n in sorted(nb.items()):
        w(f'| {k[0]} | {k[1]} | {k[2]} | {n} | {k[3]} |')
    w('')
    # -- helper rules
    w('## Entries chosen inside helpers')
    w('')
    w('Every rj_arith reference and `rocjitsu::arith::` call in the closure of a helper a body '
      'calls (helper_index.py) is annotated: a route with its selector, or an exclusion. Wave32 '
      'arms are excluded automatically after the check described in the generator.')
    w('')
    w('| helper | selector | reachable | excluded |')
    w('|---|---|---|---|')
    for name in sorted(helpers.used):
        rule = HELPER_RULES[name]
        clo = helpers.closure(name)
        names = dict(clo['entries'])
        names.update(clo['internal'])
        for rr in rule.get('routes', ()):
            sel = []
            if rr.get('targs') is not None:
                sel.append('<' + ', '.join(rr['targs']) + '>')
            if rr.get('arg'):
                sel.append(f'{rr["arg"][0]} = {rr["arg"][1]}')
            if rr.get('binds_write_mask'):
                sel.append('DPP write mask bound')
            if rr.get('modes'):
                sel.append('mode ' + ','.join(rr['modes']))
            if rr.get('cond'):
                sel.append(rr['cond'])
            others = sorted(s for s in names if s not in {x['symbol'] for x in rule['routes']})
            w(f'| {name} | {"; ".join(sel) or "-"} | `{rr["symbol"]}` | ' +
              ', '.join(f'`{s}`' for s in others) + ' |')
    w('')
    # -- direct targets
    suffix = collections.Counter()
    for r in rows:
        for x in r['routes']:
            if x['kind'] == 'entry':
                suffix[x['arch_suffix'] or '-'] += 1
    w('Entry routes by target suffix: ' +
      ', '.join(f'{k} {v:,}' for k, v in sorted(suffix.items())) + '.')
    w('')
    w('## Inputs')
    w('')
    w(f'- rocm-systems {arith.lock["rocm_systems"]["commit"][:12]} (inventory/upstream.lock.json), '
      f'lean-rj-arith {arith.commit[:12]} (`.lake/packages/lean-rj-arith/inventory`)')
    w('- arithmetic modes from `' + ARITH_INC + 'detail/rj_arith_common.h`: ' +
      ', '.join(f'{k.replace("RJ_ARITH_SEMANTICS_", "")} = {v}'
                for k, v in sorted(sem.items(), key=lambda kv: int(kv[1]))))
    w(f'- {len(CITES)} hand citations checked against the pinned source; memory-side files '
      'checked to read no semantics: ' + ', '.join(f'`{os.path.basename(p)}`' for p in MODE_FREE))
    w('- helper index: the headers of `isa/arch/amdgpu/shared`, `isa/arch/amdgpu/generated/shared` '
      f'and `isa/arch/amdgpu/{arch}` ({len(helpers.defs):,} function names)')
    w('- other sources under `lib/rocjitsu/src/rocjitsu` that call rj-arith or use the arithmetic '
      'semantics (the sweep fails on any other): ' +
      '; '.join(f'`{k}` ({v})' for k, v in sorted(SWEEP_ALLOW.items())))
    w('- callees of the bodies defined outside the index, so reaching no rj-arith call: ' +
      ', '.join(f'`{c}` ({len(v)})' for c, v in sorted(helpers.external.items())))
    w('')
    return '\n'.join(L)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--arch', default='cdna4')
    ap.add_argument('--out', default=ROOT, help='repository root to write into')
    a = ap.parse_args(argv)
    rj = os.environ.get('RJ') or os.path.expanduser(
        '~/rj-arith-upstream/rocm-systems/emulation/rocjitsu')
    try:
        rows, recs, forms, arith, helpers, sem = build(a.arch, rj, ROOT)
    except RoutesError as e:
        print(f'routes: {e}', file=sys.stderr)
        return 1
    out = os.path.join(a.out, 'inventory', 'isa', a.arch, 'arith_routes.jsonl')
    write_jsonl(out, rows)
    text = report(a.arch, rows, recs, forms, arith, helpers, sem, ROOT, rj)
    rp = os.path.join(a.out, 'reports', 'isa', f'{a.arch}_arith_routes.md')
    os.makedirs(os.path.dirname(rp), exist_ok=True)
    with open(rp, 'w') as f:
        f.write(text)
    n = sum(len(r['routes']) for r in rows)
    print(f'routes: {a.arch}: {len(rows)} bodies, {n} routes -> '
          f'{os.path.relpath(out, a.out)}, {os.path.relpath(rp, a.out)}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
