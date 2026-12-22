#!/usr/bin/env python3
"""Write a fitted basis as the plain matrix read by native/checkpoints/axes.py.

The file has 12 rows of 12 signed decimal integers: the frame at the epoch multiplied by 2^60.
Columns are the initial directions. Rows are the positions of Jupiter, Saturn and Uranus, two
coordinates each, then their velocities, with ordinary velocity signs in both time directions.
These are the `integers` of a basis file, unchanged.

    python3 export_axes.py --basis results/basis_fwd_1e9.json --out results/axes_fwd_1e9.txt
    python3 export_axes.py --all results
    python3 export_axes.py --check ../native --basis results/basis_fwd_1e8.json

--all writes axes_<side>_1e<k>.txt beside every basis_<side>_1e<k>.json of a folder.

--check runs the exact calculation of native/checkpoints/axes_exact.py on the 11 samples of the
forward Taylor pilot stored in native/checkpoints/basis, for the given forward basis and for the
basis stored there. It prints the norms that calculation reports. The samples are 10 million
years apart and cover 100 million years, so this is a test of the file format and a coarse
comparison only.
"""
import argparse
import glob
import json
import os
import subprocess
import sys
import tempfile


def rows_of(basis):
    rows = [[int(x) for x in row] for row in basis['integers']]
    if len(rows) != 12 or any(len(r) != 12 for r in rows):
        raise SystemExit('the basis does not hold a 12 by 12 integer matrix')
    return rows


def write(basis, out):
    with open(out, 'w', encoding='ascii') as f:
        for row in rows_of(basis):
            f.write(' '.join(str(x) for x in row) + '\n')


def exact(native, axes, million_years):
    """Largest frame and inverse row sums on the stored samples, from axes_exact.py."""
    tool = os.path.join(native, 'checkpoints', 'axes_exact.py')
    snaps = os.path.join(native, 'checkpoints', 'basis', 'samples.txt')
    r = subprocess.run([sys.executable, '-I', tool, '--side', 'F', '--million-years', str(million_years),
                        '--axes', axes, '--snapshots', snaps], capture_output=True, text=True)
    if r.returncode:
        raise SystemExit('axes_exact.py failed:\n' + r.stderr[-800:])
    d = json.loads(r.stdout[r.stdout.index('{'):])
    return d['peaks']['B'], d['peaks']['C']


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--basis', help='a basis file written by basis.py')
    ap.add_argument('--out', help='the matrix file to write')
    ap.add_argument('--all', metavar='DIR', help='write a matrix beside every basis_*.json of DIR')
    ap.add_argument('--check', metavar='NATIVE', help='path of applications/sjsu/native')
    args = ap.parse_args()

    if args.all:
        for p in sorted(glob.glob(os.path.join(args.all, 'basis_*.json'))):
            out = os.path.join(args.all, 'axes_' + os.path.basename(p)[len('basis_'):-len('.json')] + '.txt')
            write(json.load(open(p)), out)
            print('wrote', out)
        for p in sorted(glob.glob(os.path.join(args.all, 'adjusted_*.json'))):      # from adjust.py
            out = os.path.join(args.all, 'axes_' + os.path.basename(p)[len('adjusted_'):-len('.json')] + '_adjusted.txt')
            write(json.load(open(p)), out)
            print('wrote', out)
    basis = json.load(open(args.basis)) if args.basis else None
    if basis and args.out:
        write(basis, args.out)
        print('wrote', args.out)
    if args.check:
        if not basis or int(basis['direction']) != 1:
            raise SystemExit('--check needs a forward --basis: the stored samples are forward')
        T = int(basis['years'])
        with tempfile.TemporaryDirectory() as tmp:
            mine = os.path.join(tmp, 'axes.txt')
            write(basis, mine)
            stored = os.path.join(args.check, 'checkpoints', 'basis', 'forward.txt')
            print('axes_exact.py on the 11 stored samples of a forward Taylor pilot, 0 to 100 million years')
            print('| Basis | Largest frame row sum | at year | Largest inverse row sum | at year | $C/T$ for $T=%d$ years |' % T)
            print('|---|---:|---:|---:|---:|---:|')
            for name, path in (('this basis, fitted for %d years' % T, mine), ('the stored basis, fitted for 100 million years', stored)):
                B, C = exact(args.check, path, max(100, T // 10**6))
                print('| %s | %.4f | %s | %.0f | %s | %.4f |' % (name, B['value'], B['year'], C['value'], C['year'], C['value'] / T))


if __name__ == '__main__':
    main()
