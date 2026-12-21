#!/usr/bin/env python3
"""Run the gap monitor of the checkpoint tools on a proposed basis.

native/checkpoints/basis/watch stores restart records for 13 gaps of 25,000 years in a forward
Taylor pilot over 100 million years. native/checkpoints/watch.py restarts the pilot inside a gap
and reports the largest frame and inverse row sums over every quarter-year vertex, for any
supplied initial matrix. This script runs it over all 13 gaps for

    the basis given with --axes (a file written by export_axes.py),
    the basis stored with the test, native/checkpoints/basis/forward.txt,
    the basis adjusted there by column lengths, native/checkpoints/basis/watch/direct.txt,

and prints the three sets of norms side by side. Nothing is integrated by the programs of this
folder. The monitor is floating point and proves nothing.

    python3 watchcheck.py --native ../native --work $W/watch --axes results/axes_fwd_1e8.txt \
        --out results/watch_fwd_1e8.json

Needs the C++20 compiler that watch.py uses. About two CPU seconds per gap and basis.
"""
import argparse
import json
import os
import subprocess
import sys

# The two sets of the watch page: seven gaps used for its adjustment, six left out.
ADJUST = [0, 3697, 3876, 3877, 3987, 3988, 3999]
LEFT_OUT = [1823, 2535, 3100, 3986, 3989, 3998]


def run(cmd, cwd):
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if r.returncode:
        raise SystemExit('failed: %s\n%s' % (' '.join(cmd), r.stderr[-1500:]))
    return r.stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--native', required=True, help='path of applications/sjsu/native')
    ap.add_argument('--work', required=True, help='scratch directory for the build and the reports')
    ap.add_argument('--axes', required=True, help='the proposed basis as a plain matrix')
    ap.add_argument('--years', type=int, default=25000, help='length of one gap')
    ap.add_argument('--design-years', type=float, default=1e8, help='T in C/T')
    ap.add_argument('--out', help='JSON file for the norms of every gap')
    args = ap.parse_args()

    native = os.path.abspath(args.native)
    work = os.path.abspath(args.work)
    watch = os.path.join('checkpoints', 'watch.py')
    gaps = os.path.join('checkpoints', 'basis', 'watch')
    build = os.path.join(work, 'bin')
    if not os.path.exists(os.path.join(build, 'watch')):
        os.makedirs(work, exist_ok=True)
        run([sys.executable, '-I', watch, 'build', '--out', build], native)

    bases = [('proposed', os.path.abspath(args.axes)),
             ('stored', os.path.join(native, 'checkpoints', 'basis', 'forward.txt')),
             ('stored, adjusted', os.path.join(native, gaps, 'direct.txt'))]
    T = args.design_years
    result = {'design_years': T, 'gap_years': args.years, 'mode': 'direct', 'bases': {}}
    for name, path in bases:
        rows = {}
        for i in ADJUST + LEFT_OUT:
            d = json.loads(run([sys.executable, '-I', watch, 'job', '--build', build,
                                '--gap', os.path.join(gaps, '%d.txt' % i), '--years', str(args.years),
                                '--axes', path, '--mode', 'direct'], native))
            rows[i] = {'start': d['start'], 'stop': d['stop'], 'vertices': d['vertices'],
                       'B': d['peaks']['B']['value'], 'B_quarter': d['peaks']['B']['quarter'],
                       'C': d['peaks']['C']['value'], 'C_quarter': d['peaks']['C']['quarter']}
            bits = d.get('significand_bits')
        result['bases'][name] = {'axes_sha256': d['axes'], 'gaps': {str(i): rows[i] for i in sorted(rows)}}
        result['significand_bits'] = bits

    def peak(name, idx):
        g = result['bases'][name]['gaps']
        B = max(g[str(i)]['B'] for i in idx)
        C = max(g[str(i)]['C'] for i in idx)
        return B, C / T, B * C / T

    print('Largest row sums over every quarter-year vertex of the gaps (Taylor pilot, direct inverse)')
    print('| Gaps | Basis | $B$ | $C/T$ | $BC/T$ |')
    print('|---|---|---:|---:|---:|')
    for label, idx in (('Seven used for the adjustment', ADJUST), ('Six left out', LEFT_OUT), ('All 13', ADJUST + LEFT_OUT)):
        for name, _ in bases:
            B, C, P = peak(name, idx)
            result['bases'][name][label] = {'B': B, 'C_over_T': C, 'BC_over_T': P}
            print('| %s | %s | %.5f | %.5f | %s |' % (label, name, B, C, ('**%.4f**' if label == 'All 13' else '%.4f') % P))
    print()
    print('The proposed basis gap by gap')
    print('| Gap | From year | $B$ | $C/T$ |')
    print('|---:|---:|---:|---:|')
    for i, g in sorted(((int(i), g) for i, g in result['bases']['proposed']['gaps'].items())):
        print('| %d | %s | %.4f | %.4f |' % (i, format(g['start'], ','), g['B'], g['C'] / T))
    if args.out:
        json.dump(result, open(args.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
