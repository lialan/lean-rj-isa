#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Tests of o1.py's full-corpus resolution and recording guard (P162): the records dir comes from
--records, $ISAREC_*_RECORDS, this checkout or the main checkout; a missing or mismatching corpus
is an error naming --records; only --record records one, into an explicitly named records dir,
with the recorder built in a private $ISAREC_*_BUILD (never the shared ~/rjisa-builds one).
Commands are stubbed: nothing is built or recorded.

  python3 -I tools/o1_cdna5/test_corpus_paths.py
"""

import io
import os
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from unittest import mock

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import o1  # noqa: E402

REAL_ROOT, REAL_MAIN_CHECKOUT = o1.ROOT, o1.main_checkout
VARS = ('ISAREC_CDNA5_RECORDS', 'ISAREC_MEM_CDNA5_RECORDS', 'ISAREC_CDNA5_BUILD',
        'ISAREC_MEM_CDNA5_BUILD')


class Sh:
    """Stub of o1.sh: records the commands; `gen ... check` fails until `gen ... run` ran."""

    def __init__(self, check_ok=False):
        self.cmds, self.check_ok = [], check_ok

    def __call__(self, cmd, **kw):
        self.cmds.append(cmd)
        rc = 0
        if 'check' in cmd:
            rc = 0 if self.check_ok else 1
        if 'run' in cmd:
            self.check_ok = True
        return mock.Mock(returncode=rc)

    def built(self):
        return [c for c in self.cmds if c[0].endswith('.sh')]


class CorpusPaths(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        env = {k: v for k, v in os.environ.items() if k not in VARS}
        p = mock.patch.dict(os.environ, env, clear=True)
        p.start()
        self.addCleanup(p.stop)
        self.root = os.path.join(self.tmp.name, 'wt')
        self.main = os.path.join(self.tmp.name, 'main')
        os.makedirs(self.root)
        for target, value in (('ROOT', self.root), ('main_checkout', lambda: self.main)):
            p = mock.patch.object(o1, target, value)
            p.start()
            self.addCleanup(p.stop)

    def mkdir(self, base, rel):
        os.makedirs(os.path.join(base, rel))
        return os.path.join(base, rel)

    def exit_message(self, f, *args):
        out = io.StringIO()
        with self.assertRaises(SystemExit) as e, redirect_stdout(out):
            f(*args)
        return str(e.exception.code)

    def test_resolution(self):
        rel = 'oracle/isarec/records_cdna5'
        self.assertEqual(o1.corpus_spec('full')['records'], None)
        main = self.mkdir(self.main, rel)
        s = o1.corpus_spec('full')
        self.assertEqual((s['records'], s['explicit']), (main, False))
        local = self.mkdir(self.root, rel)
        s = o1.corpus_spec('full')
        self.assertEqual((s['records'], s['explicit']), (local, False))
        os.environ['ISAREC_CDNA5_RECORDS'] = '/x/env'
        s = o1.corpus_spec('full')
        self.assertEqual((s['records'], s['explicit']), ('/x/env', True))
        s = o1.corpus_spec('full', '/x/arg')
        self.assertEqual((s['records'], s['explicit']), ('/x/arg', True))
        mem = self.mkdir(self.main, 'oracle/isarec/records_mem_cdna5')
        self.assertEqual(o1.corpus_spec('mem')['records'], mem)

    def test_missing_corpus_names_records(self):
        sh = Sh()
        with mock.patch.object(o1, 'sh', sh):
            for name, flag in (('full', '--records'), ('mem', '--mem-records')):
                for record in (False, True):
                    msg = self.exit_message(o1.check_corpus, o1.corpus_spec(name), 1, record)
                    self.assertIn(flag + ' DIR', msg)
            msg = self.exit_message(o1.shards_of, o1.corpus_spec('full'), None)
            self.assertIn('--records DIR', msg)
        self.assertEqual(sh.built(), [])

    def test_mismatch_without_record_does_not_record(self):
        self.mkdir(self.main, 'oracle/isarec/records_cdna5')
        sh = Sh()
        with mock.patch.object(o1, 'sh', sh):
            msg = self.exit_message(o1.check_corpus, o1.corpus_spec('full'), 1)
        self.assertIn('--records DIR', msg)
        self.assertEqual(len(sh.cmds), 1)
        self.assertEqual(sh.built(), [])

    def test_matching_main_corpus_is_used(self):
        main = self.mkdir(self.main, 'oracle/isarec/records_cdna5')
        sh = Sh(check_ok=True)
        with mock.patch.object(o1, 'sh', sh):
            o1.check_corpus(o1.corpus_spec('full'), 1)
        self.assertEqual(len(sh.cmds), 1)
        self.assertIn(main, sh.cmds[0])

    def test_record_needs_private_build_and_explicit_records(self):
        shared = os.path.expanduser('~/rjisa-builds/isarec-cdna5')
        sh = Sh()
        with mock.patch.object(o1, 'sh', sh):
            spec = o1.corpus_spec('full', os.path.join(self.tmp.name, 'rec'))
            self.assertIn('private', self.exit_message(o1.check_corpus, spec, 1, True))
            os.environ['ISAREC_CDNA5_BUILD'] = shared
            self.assertIn('private', self.exit_message(o1.check_corpus, spec, 1, True))
            os.environ['ISAREC_CDNA5_BUILD'] = os.path.join(self.tmp.name, 'build')
            self.mkdir(self.main, 'oracle/isarec/records_cdna5')
            msg = self.exit_message(o1.check_corpus, o1.corpus_spec('full'), 1, True)
            self.assertIn('--records DIR', msg)
            os.environ['ISAREC_MEM_CDNA5_BUILD'] = os.path.expanduser(
                '~/rjisa-builds/isarec-mem-cdna5')
            spec = o1.corpus_spec('mem', os.path.join(self.tmp.name, 'mrec'))
            self.assertIn('ISAREC_MEM_CDNA5_BUILD', self.exit_message(o1.check_corpus, spec, 1,
                                                                      True))
        self.assertEqual(sh.built(), [])

    def test_record_into_explicit_dir(self):
        rec = os.path.join(self.tmp.name, 'rec')
        os.environ['ISAREC_CDNA5_BUILD'] = os.path.join(self.tmp.name, 'build')
        sh = Sh()
        with mock.patch.object(o1, 'sh', sh), redirect_stdout(io.StringIO()):
            o1.check_corpus(o1.corpus_spec('full', rec), 1, True)
        self.assertEqual(sh.built(), [['oracle/isarec/build_cdna5.sh']])
        run = [c for c in sh.cmds if 'run' in c]
        self.assertEqual(len(run), 1)
        self.assertIn(rec, run[0])

    def test_main_checkout(self):
        with mock.patch.object(o1, 'ROOT', REAL_ROOT):
            m = REAL_MAIN_CHECKOUT()
        self.assertTrue(m and os.path.isdir(os.path.join(m, '.git')), m)


if __name__ == '__main__':
    unittest.main(verbosity=2)
