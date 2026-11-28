#!/usr/bin/env python3
"""The fast search `j-points-lean` against j-points.

usage: scripts/fasttest.py --jpoints PATH [--fast PATH] [--repo PATH] [--rev REV]
                           [--heights H,...] [--rich-heights H,...] [--time]

For every curve of `testcurves2` of the C repository (`--repo`, default `$JPOINTS_REPO`) at the
revision `--rev` (default: the commit of the pin in `correspondence/j-points.toml`) at each height
of `--heights` (default 30,100), and of `testcurves-rich` at each height of `--rich-heights`
(default 30), and for each of the option sets of `OPTION_SETS`: the output of
`j-points-lean COEFFS H OPTS` (`--fast`, default `.lake/build/bin/j-points-lean`) against that of
`j-points COEFFS H -q OPTS` (`--jpoints`, the C program at that revision). Both must exit with
status 0, write nothing to the standard error and print the same lines, blank lines aside, in the
same order. `j-points-lean` runs with `LEAN_ABORT_ON_PANIC=1` and `LEAN_ABORT_ON_NONLINEAR=1`, so
that a panic of the Lean runtime (an index out of bounds, after which the program would go on with
a default value) or a copy of an array that the search updates in place ends it. With `--time` the
wall time of both programs is printed per run and in total.

Prints a line per comparison, `ok`, or `FAIL` followed by the difference, and exits 1 if any fails.
"""
import argparse
import os
import resource
import subprocess
import sys
import time
import tomllib
from pathlib import Path

OPTION_SETS = [[], ['-a'], ['-w', '10'], ['-a', '-w', '100'], ['-1']]
RECORD = Path(__file__).resolve().parent.parent / 'correspondence' / 'j-points.toml'
MEMORY = 4 << 30
TIMEOUT = 600
FAST_ENV = {'LEAN_ABORT_ON_PANIC': '1', 'LEAN_ABORT_ON_NONLINEAR': '1'}


def pin_commit():
    return tomllib.loads(RECORD.read_text())['pin']['commit']


def git_show(repo, rev, name):
    return subprocess.run(['git', '-C', repo, 'show', f'{rev}:{name}'], check=True,
                          capture_output=True, text=True).stdout


def curves(text):
    """The coefficient strings of the curves of a `testcurves2` text, in their order."""
    out = []
    for line in text.splitlines():
        if line.strip() and not line.startswith('#'):
            out.append(line.split(';')[0].strip())
    return out


def limit_memory():
    hard = resource.getrlimit(resource.RLIMIT_AS)[1]
    limit = MEMORY if hard == resource.RLIM_INFINITY else min(MEMORY, hard)
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))


def run(args, env=None):
    """The output lines and the wall time of a program, or an error text, under 4 GiB, with the
    variables `env` added to the environment: an exit status other than 0 or a standard error
    that is not empty is an error."""
    start = time.monotonic()
    try:
        r = subprocess.run(args, capture_output=True, text=True, timeout=TIMEOUT,
                           preexec_fn=limit_memory, env={**os.environ, **(env or {})})
    except subprocess.TimeoutExpired:
        return None, time.monotonic() - start, f'timeout after {TIMEOUT} s'
    elapsed = time.monotonic() - start
    if r.returncode != 0:
        return None, elapsed, f'exit {r.returncode}: {r.stderr.strip()}'
    if r.stderr:
        return None, elapsed, f'standard error: {r.stderr.strip()[:300]}'
    return [line for line in r.stdout.splitlines() if line.strip()], elapsed, None


def compare(label, got, want):
    """Print the verdict of one comparison of the fast program's lines with j-points'."""
    if got == want:
        print(f'ok {label}: {len(got)} points')
        return True
    print(f'FAIL {label}')
    print(f'  missing: {[p for p in want if p not in got]}')
    print(f'  extra:   {[p for p in got if p not in want]}')
    if sorted(got) == sorted(want):
        print('  (the same points in another order)')
    return False


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('--fast', default='.lake/build/bin/j-points-lean')
    ap.add_argument('--jpoints', required=True)
    ap.add_argument('--repo', default=os.environ.get('JPOINTS_REPO'))
    ap.add_argument('--rev')
    ap.add_argument('--heights', default='30,100')
    ap.add_argument('--rich-heights', default='30')
    ap.add_argument('--time', action='store_true')
    a = ap.parse_args(argv)
    if not a.repo:
        print('no C repository: give --repo or set JPOINTS_REPO', file=sys.stderr)
        return 2
    rev = a.rev or pin_commit()
    heights = [int(h) for h in a.heights.split(',') if h]
    rich_heights = [int(h) for h in a.rich_heights.split(',') if h]
    runs = [(c, h) for c in curves(git_show(a.repo, rev, 'testcurves2')) for h in heights]
    runs += [(c, h) for c in curves(git_show(a.repo, rev, 'testcurves-rich'))
             for h in rich_heights]
    ok, total_fast, total_c = True, 0.0, 0.0
    for coeffs, height in runs:
        for opts in OPTION_SETS:
            label = f"j-points-lean '{coeffs}' {height} {' '.join(opts)}".rstrip()
            got, t_fast, err_fast = run([a.fast, coeffs, str(height)] + opts, FAST_ENV)
            want, t_c, err_c = run([a.jpoints, coeffs, str(height), '-q'] + opts)
            total_fast += t_fast
            total_c += t_c
            if err_fast or err_c:
                print(f'FAIL {label}')
                for who, err in (('j-points-lean', err_fast), ('j-points', err_c)):
                    if err:
                        print(f'  {who}: {err}')
                ok = False
                continue
            ok &= compare(label, got, want)
            if a.time:
                print(f'  time: j-points-lean {t_fast:.2f} s, j-points {t_c:.2f} s')
    if a.time:
        print(f'total time: j-points-lean {total_fast:.1f} s, j-points {total_c:.1f} s')
    print('fasttest: ' + ('all ok' if ok else 'FAILED'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
