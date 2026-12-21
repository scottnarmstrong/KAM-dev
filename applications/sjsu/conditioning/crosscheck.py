#!/usr/bin/env python3
"""Evaluate a proposed basis on the Taylor pilot of `applications/sjsu/native/checkpoints`.

That pilot (`pilot.cpp`) integrates the same equations by a different method: Taylor series at
quarter-year steps, with the low orders of the state in 96-bit fixed point. Run it once from any
seed frame S and keep its samples S(t) = U(t) S. For another epoch frame G the transported frame
is S(t) S^{-1} G, so the samples give its B and C on the pilot's flow at the sampled dates.

When the pilot runs from the proposed basis itself, its last line also gives the largest row sum
of the frame over every quarter-year tick, not only at the samples.

A binary64 experiment. Nothing here is validated arithmetic or a Lean claim.

    c++ -std=c++20 -O3 -ffp-contract=off -fwrapv ../native/checkpoints/pilot.cpp -o pilot
    python3 crosscheck.py frame --basis results/basis_fwd_1e8.json --out frame.txt
    ./pilot 1 0 100000000 5000 frame.txt > snaps.txt       (use -1 for the backward direction)
    python3 crosscheck.py check --snaps snaps.txt --seed frame.txt --basis results/basis_fwd_1e8.json

`seed --frames results/fwd_h0.5.json --k 8` writes the frame of a ladder result instead. The pilot
takes ordinary velocity signs in both directions, so the files hold the `integers` of the basis.

For a long horizon `run` does the same in pieces that restart from the last sample of the piece
before, so an interrupted run resumes, and each piece reports its own largest row sum:

    python3 crosscheck.py run --pilot ./pilot --basis results/basis_fwd_1e9.json --dir DIR
    python3 crosscheck.py check --snaps DIR --seed DIR/frame.txt --basis results/basis_fwd_1e9.json
"""
import argparse
import glob
import json
import os
import subprocess

import mpmath as mp
import numpy as np

K = 12


def load_snaps(path, tmax):
    """Samples of one pilot output, or of the pieces chunk-*.txt of a directory in order."""
    ts, Fs, ends = [], [], []
    for name in (sorted(glob.glob(os.path.join(path, 'chunk-*.txt'))) if os.path.isdir(path) else [path]):
        with open(name) as f:
            for line in f:
                p = line.split()
                if p and p[0] == 'END':
                    ends.append({'year': int(p[1]), 'max_row_sum': float(p[2]), 'at_year': int(p[3]) / 4.0})
                if len(p) < 158 or p[0] != 'SNAP' or int(p[1]) > tmax or (ts and int(p[1]) <= ts[-1]):
                    continue
                ts.append(int(p[1]))
                Fs.append([float.fromhex(a) for a in p[14:158]])
    end = None
    if ends:
        top = max(ends, key=lambda e: e['max_row_sum'])
        end = {'year': ends[-1]['year'], 'max_row_sum': top['max_row_sum'], 'at_year': top['at_year'],
               'by_piece': [e['max_row_sum'] for e in ends]}
    return np.array(ts), np.array(Fs).reshape(-1, K, K), end


def run_in_pieces(args, basis):
    T, sign = int(basis['years']), int(basis['direction'])
    piece = T // args.pieces
    assert piece * args.pieces == T and piece % args.span == 0
    os.makedirs(args.dir, exist_ok=True)
    frame = os.path.join(args.dir, 'frame.txt')
    with open(frame, 'w') as f:
        f.write(' '.join(str(int(x)) for row in basis['integers'] for x in row) + '\n')
    restart = frame
    for i in range(args.pieces):
        out = os.path.join(args.dir, 'chunk-%03d.txt' % i)
        if not os.path.exists(out):
            with open(out + '.part', 'w') as f:
                subprocess.run([args.pilot, str(sign), str(i * piece), str(piece), str(args.span), restart],
                               check=True, stdout=f)
            os.rename(out + '.part', out)
        with open(out) as f:
            lines = f.read().splitlines()
        assert lines[-1].split()[:2] == ['END', str((i + 1) * piece)], 'incomplete piece ' + out
        print('%s  largest row sum %s' % (os.path.basename(out), lines[-1].split()[2]), flush=True)
        restart = os.path.join(args.dir, 'restart.txt')
        with open(restart, 'w') as f:
            f.write(lines[-2] + '\n')


def norms_on_samples(Fs, seed_integers, frame_integers):
    mp.mp.dps = 60
    S = mp.matrix([[mp.mpf(int(x)) for x in row] for row in seed_integers])
    G = mp.matrix([[mp.mpf(int(x)) for x in row] for row in frame_integers])
    tofloat = lambda A: np.array([[float(A[i, j]) for j in range(K)] for i in range(K)])
    M, Minv = tofloat((S ** -1) * G), tofloat((G ** -1) * S)
    B = np.abs(Fs @ M).sum(-1).max(-1)
    C = np.abs(Minv @ np.linalg.inv(Fs)).sum(-1).max(-1)
    return B, C


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    a = sub.add_parser('seed', help='write a seed frame for the Taylor pilot from a ladder result')
    a.add_argument('--frames', required=True)
    a.add_argument('--k', type=int, required=True)
    a.add_argument('--out', required=True)
    c = sub.add_parser('frame', help='write the frame of a basis file for the Taylor pilot')
    c.add_argument('--basis', required=True)
    c.add_argument('--out', required=True)
    r = sub.add_parser('run', help='run the Taylor pilot from a basis in restartable pieces')
    r.add_argument('--pilot', required=True)
    r.add_argument('--basis', required=True)
    r.add_argument('--dir', required=True)
    r.add_argument('--pieces', type=int, default=20)
    r.add_argument('--span', type=int, default=50000, help='years between samples')
    b = sub.add_parser('check', help='evaluate a basis on stored pilot samples')
    b.add_argument('--snaps', required=True)
    b.add_argument('--seed', required=True)
    b.add_argument('--basis', required=True)
    b.add_argument('--out', default=None)
    args = ap.parse_args()
    if args.cmd == 'seed':
        with open(args.frames) as f:
            rec = [r for r in json.load(f)['decades'] if r['log10_years'] == args.k][0]
        Z = np.rint(np.array(rec['frame']) * 2.0 ** 60)
        assert np.abs(Z).max() < 2.0 ** 62
        with open(args.out, 'w') as f:
            f.write(' '.join(str(int(z)) for z in Z.ravel()) + '\n')
        return
    with open(args.basis) as f:
        basis = json.load(f)
    if args.cmd == 'frame':
        Z = [int(x) for row in basis['integers'] for x in row]
        assert len(Z) == K * K and max(abs(z) for z in Z) < 2 ** 62
        with open(args.out, 'w') as f:
            f.write(' '.join(str(z) for z in Z) + '\n')
        return
    if args.cmd == 'run':
        run_in_pieces(args, basis)
        return
    T = basis['years']
    ts, Fs, end = load_snaps(args.snaps, T)
    with open(args.seed) as f:
        seed = np.array(f.read().split(), dtype=object).reshape(K, K)
    own = [int(x) for x in seed.ravel()] == [int(x) for row in basis['integers'] for x in row]
    B, C = norms_on_samples(Fs, seed, basis['integers'])
    n = len(ts)
    out = {'basis': args.basis.split('/')[-1], 'years': T, 'samples': n, 'last_sample_year': int(ts[-1]),
           'pilot_ran_from_this_basis': own,
           'B_every_quarter_year_tick': end['max_row_sum'] if own and end and end['year'] == T else None,
           'B_every_tick_year': end['at_year'] if own and end and end['year'] == T else None,
           'B_every_tick_by_piece': end.get('by_piece') if own and end and end['year'] == T else None,
           'B': float(B.max()), 'B_year': int(ts[B.argmax()]), 'C': float(C.max()), 'C_year': int(ts[C.argmax()]),
           'BC_over_T': float(B.max() * C.max() / T),
           'B_by_tenth_of_run': [float(B[i * n // 10:(i + 1) * n // 10].max()) for i in range(10)],
           'C_by_tenth_of_run': [float(C[i * n // 10:(i + 1) * n // 10].max()) for i in range(10)],
           'fit_sampled_on_own_flow': basis['fit']['sampled'],
           'own_checks_every_step': [{k: ch[k] for k in ('scheme', 'h', 'B', 'C', 'BC_over_T')} for ch in basis['checks']]}
    print(json.dumps(out, indent=1))
    if args.out:
        with open(args.out, 'w') as f:
            json.dump(out, f, indent=1)


if __name__ == '__main__':
    main()
