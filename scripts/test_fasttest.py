#!/usr/bin/env python3
"""Tests of scripts/fasttest.py: the reading of the curve files, the comparisons and the option
sets, with stand-ins for the two programs.

usage: python3 -m unittest discover -s scripts -p 'test_*.py'
"""
import contextlib
import io
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import fasttest as ft  # noqa: E402

CURVES = """# a comment
1 4 3 -8 2 8 7;30;a sextic

0 1 2 -1 3 1 1;30;reversed
"""
RICH = """# rich
1 1 -2 -15 13 2 1;300;ratpoints testdata-many.h #28
"""

# A stand-in prints the text `before`, two fixed points and the text `after`, and exits with the
# status `code` (`Runs.prog`).
STAND_IN = '#!/bin/sh\n%secho "(1, 2, 3, 4)"\necho "(5, 6, 7, 8)"\n%sexit %d\n'


class Reading(unittest.TestCase):
    def test_curves(self):
        self.assertEqual(ft.curves(CURVES), ['1 4 3 -8 2 8 7', '0 1 2 -1 3 1 1'])
        self.assertEqual(ft.curves(RICH), ['1 1 -2 -15 13 2 1'])

    def test_option_sets(self):
        self.assertEqual(ft.OPTION_SETS, [[], ['-a'], ['-w', '10'], ['-a', '-w', '100'], ['-1']])


class Compare(unittest.TestCase):
    def check(self, got, want):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            res = ft.compare('x', got, want)
        return res, out.getvalue()

    def test_equal(self):
        res, out = self.check(['a', 'b'], ['a', 'b'])
        self.assertTrue(res)
        self.assertIn('ok x: 2 points', out)

    def test_missing_and_extra(self):
        res, out = self.check(['a', 'c'], ['a', 'b'])
        self.assertFalse(res)
        self.assertIn("missing: ['b']", out)
        self.assertIn("extra:   ['c']", out)
        self.assertNotIn('another order', out)

    def test_reordered(self):
        res, out = self.check(['b', 'a'], ['a', 'b'])
        self.assertFalse(res)
        self.assertIn('the same points in another order', out)


class Runs(unittest.TestCase):
    """A git repository with the two curve files and shell stand-ins for the two programs."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        d = Path(self.tmp.name)
        repo = d / 'repo'
        repo.mkdir()
        (repo / 'testcurves2').write_text(CURVES)
        (repo / 'testcurves-rich').write_text(RICH)
        env = dict(os.environ, GIT_AUTHOR_NAME='t', GIT_AUTHOR_EMAIL='t@t',
                   GIT_COMMITTER_NAME='t', GIT_COMMITTER_EMAIL='t@t')
        for cmd in (['init', '-q'], ['add', '.'], ['commit', '-qm', 'x'], ['tag', 'v1']):
            subprocess.run(['git', '-C', str(repo)] + cmd, check=True, env=env)
        self.repo = str(repo)
        self.d = d

    def tearDown(self):
        self.tmp.cleanup()

    def prog(self, name, before='', after='', code=0):
        p = self.d / name
        p.write_text(STAND_IN % (before, after, code))
        p.chmod(0o755)
        return str(p)

    def run_main(self, fast, c, extra=()):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = ft.main(['--repo', self.repo, '--rev', 'v1', '--fast', fast,
                            '--jpoints', c] + list(extra))
        return code, out.getvalue()

    def test_all_ok(self):
        p = self.prog('good')
        code, out = self.run_main(p, p)
        self.assertEqual(code, 0, out)
        self.assertIn('fasttest: all ok', out)
        # 2 curves at 2 heights, 1 rich curve at 1 height, 5 option sets
        self.assertEqual(out.count('ok j-points-lean'), 5 * 5)

    def test_heights(self):
        p = self.prog('good')
        code, out = self.run_main(p, p, ['--heights', '7', '--rich-heights', ''])
        self.assertEqual(code, 0, out)
        self.assertEqual(out.count('ok j-points-lean'), 2 * 5)
        self.assertIn("'1 4 3 -8 2 8 7' 7 -a ", out + ' ')

    def test_missing_extra(self):
        code, out = self.run_main(self.prog('extra', after='echo "(9, 9, 9, 9)"\n'),
                                  self.prog('good'))
        self.assertEqual(code, 1)
        self.assertIn('FAIL j-points-lean', out)
        self.assertIn('extra:   [\'(9, 9, 9, 9)\']', out)
        self.assertIn('fasttest: FAILED', out)

    def test_reordered(self):
        fast_p = self.d / 'rev2'
        fast_p.write_text('#!/bin/sh\necho "(5, 6, 7, 8)"\necho "(1, 2, 3, 4)"\n')
        fast_p.chmod(0o755)
        code, out = self.run_main(str(fast_p), self.prog('good'))
        self.assertEqual(code, 1)
        self.assertIn('the same points in another order', out)

    def test_exit_status(self):
        code, out = self.run_main(self.prog('bad', code=3), self.prog('good'))
        self.assertEqual(code, 1)
        self.assertIn('exit 3', out)
        self.assertIn('fasttest: FAILED', out)

    def test_standard_error(self):
        noisy = self.prog('noisy', after='echo PANIC >&2\n')
        code, out = self.run_main(noisy, self.prog('good'))
        self.assertEqual(code, 1)
        self.assertIn('j-points-lean: standard error: PANIC', out)

    def test_abort_variables(self):
        # the fast stand-in prints the two variables, the C stand-in their values
        f = self.d / 'fenv'
        f.write_text('#!/bin/sh\necho "$LEAN_ABORT_ON_PANIC $LEAN_ABORT_ON_NONLINEAR"\n')
        f.chmod(0o755)
        c = self.d / 'cenv'
        c.write_text('#!/bin/sh\necho "1 1"\n')
        c.chmod(0o755)
        code, out = self.run_main(str(f), str(c), ['--heights', '5', '--rich-heights', ''])
        self.assertEqual(code, 0, out)

    def test_options_passed(self):
        # the C stand-in prints its arguments after the height: -q, then the option set
        c = self.d / 'cargs'
        c.write_text('#!/bin/sh\nshift 2\necho $(echo $*)\n')
        c.chmod(0o755)
        f = self.d / 'fargs'
        f.write_text('#!/bin/sh\nshift 2\necho $(echo -q $*)\n')
        f.chmod(0o755)
        code, out = self.run_main(str(f), str(c), ['--heights', '5', '--rich-heights', ''])
        self.assertEqual(code, 0, out)

    def test_time(self):
        p = self.prog('good')
        code, out = self.run_main(p, p, ['--heights', '5', '--rich-heights', '', '--time'])
        self.assertEqual(code, 0, out)
        self.assertIn('total time: j-points-lean', out)

    def test_no_repository(self):
        saved = os.environ.pop('JPOINTS_REPO', None)
        try:
            with contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(ft.main(['--jpoints', 'x']), 2)
        finally:
            if saved is not None:
                os.environ['JPOINTS_REPO'] = saved


if __name__ == '__main__':
    unittest.main()
