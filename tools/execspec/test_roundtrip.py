#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Seeded-fault check of the ExecSpec round trip (plan section 2.6, item 4).

The committed records must pass render_cpp's check, and the check must notice a wrong record:
for every round-trip-exact record of inventory/isa/<arch>/execspec.jsonl that has one, a wrong
operand argument, a wrong modifier bit and a wrong rj-arith entry symbol each make the rendered
C++ differ from the pinned source. Three named cases pin the plan's example (V_ADD_F32 VOP3).

Usage: test_roundtrip.py [--arch cdna4]   (environment: RJ, as for render_cpp.py)
"""
import argparse
import copy
import os
import sys
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import render_cpp  # noqa: E402
import shapes  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(HERE))
ARCH = 'cdna4'
RJ = os.environ.get('RJ') or os.path.expanduser(
    '~/rj-arith-upstream/rocm-systems/emulation/rocjitsu')
BITS = ('RJ_ARITH_ALU_ABS_A', 'RJ_ARITH_ALU_NEG_A', 'RJ_ARITH_ALU_CLAMP', 'RJ_ARITH_ALU_HIGH_A')


def _args(rec):
    for p in shapes.walk(rec['parts']):
        for key in ('args', 'ctor', 'brace'):
            for a in p.get(key, ()):
                yield a


def _terms(rec):
    for p in shapes.walk(rec['parts']):
        if p['k'] == 'modifiers':
            for t in p['terms']:
                if 'bit' in t:
                    yield t


def wrong_operand(rec):
    for a in _args(rec):
        if a.get('t') == 'op':
            others = [o for o in rec['operands'] if o != a['v']]
            a['v'] = others[0] if others else a['v'] + '_seeded'
            return True
    return False


def wrong_bit(rec):
    for t in _terms(rec):
        t['bit'] = next(b for b in BITS if b != t['bit'])
        return True
    return False


def wrong_entry(rec):
    for a in _args(rec):
        if a.get('t') == 'entry':
            a['v'] = 'rj_arith_v_sub_f32_w64' if a['v'] != 'rj_arith_v_sub_f32_w64' else \
                'rj_arith_v_add_f32_w64'
            return True
    for p in shapes.walk(rec['parts']):
        if p['k'] == 'decl' and isinstance(p.get('init'), str) and \
                p['init'].startswith('rj_arith_'):
            name = p['init'][:p['init'].index('(')]
            seeded = 'rj_arith_s_sub_u32' if name != 'rj_arith_s_sub_u32' else 'rj_arith_s_add_u32'
            p['init'] = seeded + p['init'][len(name):]
            return True
    return False


class RoundTrip(unittest.TestCase):
    recs = None

    @classmethod
    def setUpClass(cls):
        cls.recs = render_cpp.load(os.path.join(ROOT, 'inventory', 'isa', ARCH,
                                                'execspec.jsonl'))

    def _record(self, cls, body='impl'):
        for r in self.recs:
            if r['class'] == cls and r['body'] == body:
                return r
        self.fail(f'no record for {cls} {body}')

    def _seeded(self, rec, fault):
        r = copy.deepcopy(rec)
        self.assertTrue(fault(r), f'{rec["class"]}: nothing to seed')
        return render_cpp.check_record(r, RJ)

    def test_committed_records_pass(self):
        bad = [(r['class'], r['body'], p) for r in self.recs
               for p in render_cpp.check_record(r, RJ)]
        self.assertEqual(bad, [])

    def test_example_wrong_operand(self):
        rec = self._record('VAddF32Vop3') if ARCH == 'cdna4' else self.recs[0]
        problems = self._seeded(rec, wrong_operand)
        self.assertTrue(problems and problems[0].startswith('render differs'), problems)

    def test_example_wrong_modifier_bit(self):
        rec = self._record('VAddF32Vop3') if ARCH == 'cdna4' else self.recs[0]
        problems = self._seeded(rec, wrong_bit)
        self.assertTrue(problems and problems[0].startswith('render differs'), problems)

    def test_example_wrong_entry(self):
        rec = self._record('VAddF32Vop3') if ARCH == 'cdna4' else self.recs[0]
        problems = self._seeded(rec, wrong_entry)
        self.assertTrue(problems and problems[0].startswith('render differs'), problems)

    def test_every_exact_record_detects_each_fault(self):
        counts = {}
        for fault in (wrong_operand, wrong_bit, wrong_entry):
            n = 0
            for rec in self.recs:
                if rec['roundtrip'] != 'exact':
                    continue
                r = copy.deepcopy(rec)
                if not fault(r):
                    continue
                n += 1
                problems = render_cpp.check_record(r, RJ)
                self.assertTrue(problems and problems[0].startswith('render differs'),
                                f'{fault.__name__} not detected in {rec["class"]} {rec["body"]}')
            counts[fault.__name__] = n
            self.assertGreater(n, 0)
        print(f'\nseeded faults detected: {counts}', file=sys.stderr)


def main():
    global ARCH
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--arch', default='cdna4')
    a, rest = ap.parse_known_args()
    ARCH = a.arch
    prog = unittest.main(argv=[sys.argv[0]] + rest, exit=False, verbosity=2)
    return 0 if prog.result.wasSuccessful() else 1


if __name__ == '__main__':
    sys.exit(main())
