#!/usr/bin/env python3
"""Does the quadratic chart of the moving-frame note stay bounded over a long horizon?

A binary64 experiment. Nothing here is validated arithmetic or a Lean claim.

The note's quadratic method uses the chart x = X + Y w + Z[w, w]. With Z(0) = 0 the tensor Z grows
without bound, and the note removes the growth by adding a homogeneous solution F(t) W with a
constant tensor W fitted to a sampled history. This script repeats that for a basis proposed by
`basis.py`:

1. transport Y and Z from Z(0) = 0 with `sjsu_curvature.cpp` and sample them,
2. choose W by least squares over the samples, then lower the largest row sum by reweighting,
3. transport again from Z(0) = F(0) W and record H, the largest sum over ordered pairs of
   absolute values in one row of Z, at every step. If this H exceeds the sampled value that the
   fit predicted by more than the factor `--accept`, fit and transport once more.

`--init` starts from the fitted tensor of a shorter horizon, rewritten in the new frame. This
saves the pass from zero, whose values reach 10^7 at ten million years.

`--segments N` makes the first pass leave N restart records (time, state, frame and chart as the
program holds them). With `--jobs J` every later pass then runs as N pieces side by side: piece
k starts from record k-1 with F(t) W added to its chart, where W is the change of the epoch
chart since the first pass. This is the same solution, because the equation for Z is linear with
a forcing that does not depend on Z. `--efficiency-jobs` adds workers on the efficiency cores
of an Apple machine.

`--records PREFIX --records-result FILE` takes the restart records of another run of the same
orbit and flow instead of a first pass. The basis here may differ from the basis of that run:
with new frame = old frame times M, a record's frame becomes Y M and its chart Z[M., M.]. This
serves a basis whose columns were rescaled by `adjust.py`. The first pass here starts from the
last tensor of that run, rewritten in the new frame. With `--records-samples FILE`, a kept copy
of the samples of that first pass, the tensor is fitted to those samples in the new frame instead.
(`run` deletes the samples of a pass; a hard link made while the pass runs keeps them.)

The pieces inherit the rounding errors of the first pass, which are proportional to the size of
its chart. Start the first pass from a fitted tensor of a shorter horizon (`--init`), not from zero.

Usage: python3 curvature.py --work DIR --basis results/basis_fwd_1e7.json --out results/curvature_fwd_1e7.json
"""
import argparse
import json
import os
import queue
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

import mpmath as mp
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pilot  # noqa: E402

K, NPAIR = 12, 78
SRC = os.path.join(HERE, 'sjsu_curvature.cpp')
PAIRS = [(a, b) for a in range(K) for b in range(a, K)]
MULT = np.array([1.0 if a == b else 2.0 for a, b in PAIRS])


def build(workdir):
    exe = os.path.join(workdir, 'sjsu_curvature')
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(SRC):
        subprocess.check_call([os.environ.get('CXX', 'clang++'), '-O3', '-mcpu=native', '-std=c++17', '-o', exe, SRC])
    return exe


def run(workdir, tag, scheme, h, nblocks, spb, kappa, c, q, w, Y0, Z0=None, restart_every=0, prefix_cmd=()):
    """Y0 and Z0 are in (q, w) coordinates. Returns times, F(t) and Z(t) in physical coordinates."""
    exe = build(workdir)
    hx = lambda x: float(x).hex()
    inp = os.path.join(workdir, tag + '.in')
    with open(inp, 'w') as f:
        f.write('scheme %d\nh %s\nkappa %s\nnblocks %d\nsteps_per_block %d\n' % (scheme, hx(h), hx(kappa), nblocks, spb))
        if restart_every:
            f.write('restart_every %d\n' % restart_every)
        f.write('c ' + ' '.join(hx(x) for x in c) + '\n')
        f.write('q ' + ' '.join(hx(x) for x in np.asarray(q).ravel()) + '\n')
        f.write('w ' + ' '.join(hx(x) for x in np.asarray(w).ravel()) + '\n')
        f.write('Y ' + ' '.join(hx(x) for x in Y0.ravel()) + '\n')
        if Z0 is not None:
            f.write('Z ' + ' '.join(hx(x) for x in Z0.ravel()) + '\n')
    prefix = os.path.join(workdir, tag)
    subprocess.check_call([*prefix_cmd, exe, inp, prefix])
    a = np.fromfile(prefix + '.samples.bin').reshape(-1, 1 + K * K + K * NPAIR)
    os.remove(prefix + '.samples.bin')
    summ = {}
    with open(prefix + '.summary.txt') as f:
        for line in f:
            p = line.split()
            summ[p[0]] = [float(x) for x in p[1:]] if len(p) > 2 else float(p[1])
    blocks = np.loadtxt(prefix + '.blocks.txt', ndmin=2)
    return a[:, 0], a[:, 1:1 + K * K].reshape(-1, K, K), a[:, 1 + K * K:].reshape(-1, K, NPAIR), summ, blocks


def run_segments(workdir, tag, scheme, h, nblocks, spb, kappa, c, q, w, Y0, Z0, restart, shift, jobs, efficiency_jobs):
    """The same pass as `run`, in pieces that start from the restart records of an earlier pass.

    `restart` is the array of records, one row [t, q, w, Y, Z] per piece boundary. `shift` is the
    12 x 78 array W: the chart of this pass is the recorded one plus Y W. Piece 0 starts from the
    epoch values Y0, Z0. Returns what `run` returns."""
    build(workdir)
    nseg = len(restart)
    per = nblocks // nseg
    assert per * nseg == nblocks
    slots = queue.Queue()
    for _ in range(jobs):
        slots.put(())
    for _ in range(efficiency_jobs):
        slots.put(('taskpolicy', '-c', 'utility'))

    def piece(k):
        if k == 0:
            qk, wk, Yk, Zk = q, w, Y0, Z0
        else:
            r = restart[k - 1]
            qk, wk = r[1:7], r[7:13]
            Yk = r[13:13 + K * K].reshape(K, K)
            Zk = r[13 + K * K:].reshape(K, NPAIR) + Yk @ shift
        slot = slots.get()
        try:
            return run(workdir, '%s_p%03d' % (tag, k), scheme, h, per, spb, kappa, c, qk, wk, Yk, Zk, prefix_cmd=slot)
        finally:
            slots.put(slot)

    with ThreadPoolExecutor(max_workers=jobs + efficiency_jobs) as pool:
        parts = list(pool.map(piece, range(nseg)))
    span = h * per * spb
    t = np.concatenate([p[0][(k > 0):] + k * span for k, p in enumerate(parts)])
    F = np.concatenate([p[1][(k > 0):] for k, p in enumerate(parts)])
    Z = np.concatenate([p[2][(k > 0):] for k, p in enumerate(parts)])
    blocks = np.concatenate([p[4] + [k * span, 0, 0] for k, p in enumerate(parts)])
    summ = {'B': max(p[3]['B'] for p in parts), 'H': max(p[3]['H'] for p in parts),
            'Hrow': list(np.max([p[3]['Hrow'] for p in parts], axis=0)),
            'kepler_fail': sum(p[3].get('kepler_fail', 0) for p in parts)}
    return t, F, Z, summ, blocks


def row_sums(Z):
    return (np.abs(Z) * MULT).sum(axis=-1)


def fit_tensor(F, Z, rounds=30):
    """W (12 x 78) lowering the largest row sum of Z(t) + F(t) W over the samples.

    Start from least squares. Then repeat weighted least squares with weights raised on the samples
    and rows that carry the largest row sums. Keep the best iterate."""
    n = len(F)
    A = F.reshape(n * K, K)
    Bm = Z.reshape(n * K, NPAIR)
    W = -np.linalg.lstsq(A, Bm, rcond=None)[0]
    best, bestH = W, row_sums(Z + F @ W).max()
    first = bestH
    wt = np.ones(n * K)
    for _ in range(rounds):
        s = row_sums(Z + F @ W).reshape(n * K)
        wt = wt * (s / s.max()) ** 2 + 1e-6
        wt /= wt.max()
        sw = np.sqrt(wt)[:, None]
        W = -np.linalg.lstsq(A * sw, Bm * sw, rcond=None)[0]
        H = row_sums(Z + F @ W).max()
        if H < bestH:
            best, bestH = W, H
    return best, first, bestH


def frame_change(old_integers, new_integers):
    """M with new frame = old frame times M, so that old coordinates are w = M w'."""
    mp.mp.dps = 60
    A = mp.matrix([[mp.mpf(int(x)) for x in row] for row in old_integers])
    Bn = mp.matrix([[mp.mpf(int(x)) for x in row] for row in new_integers])
    Mm = (A ** -1) * Bn
    return np.array([[float(Mm[i, j]) for j in range(K)] for i in range(K)])


def pairs_change(P_old, M):
    """Quadratic forms stored on pairs a <= b along the last axis, in the coordinates w = M w'."""
    P_old = np.asarray(P_old, dtype=np.float64)
    ia, ib = np.array(PAIRS).T
    S = np.zeros(P_old.shape[:-1] + (K, K))
    S[..., ia, ib] = P_old
    S[..., ib, ia] = P_old
    return (M.T @ S @ M)[..., ia, ib]


def change_frame(P_old, old_integers, new_integers):
    """The same quadratic chart at the epoch in the coordinates of another frame: w = M w'."""
    return pairs_change(P_old, frame_change(old_integers, new_integers))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--work', required=True)
    ap.add_argument('--basis', required=True)
    ap.add_argument('--init', default=None, help='curvature result of a shorter horizon to start from')
    ap.add_argument('--out', required=True)
    ap.add_argument('--scheme', type=int, default=864)
    ap.add_argument('--h', type=float, default=0.5)
    ap.add_argument('--blocks', type=int, default=10000)
    ap.add_argument('--passes', type=int, default=3, help='largest number of transport passes')
    ap.add_argument('--accept', type=float, default=1.2,
                    help='stop after a pass whose H is within this factor of the sampled value the fit before it predicted')
    ap.add_argument('--segments', type=int, default=0, help='restart records left by the first pass')
    ap.add_argument('--jobs', type=int, default=1, help='pieces of a later pass that run side by side')
    ap.add_argument('--efficiency-jobs', type=int, default=0, help='further pieces through `taskpolicy -c utility`')
    ap.add_argument('--records', default=None,
                    help='prefix of the first pass of another run; its restart records replace a first pass here')
    ap.add_argument('--records-result', default=None, help='result file of that run')
    ap.add_argument('--records-samples', default=None, help='kept samples file of that first pass, to fit the tensor from')
    args = ap.parse_args()
    os.makedirs(args.work, exist_ok=True)
    with open(args.basis) as f:
        basis = json.load(f)
    T, direction = basis['years'], basis['direction']
    side = 'fwd' if direction > 0 else 'bwd'
    kappa, c, q, w = pilot.planar_center()
    Lam, _, _ = pilot.mats(c, 2)
    F0 = np.array(basis['integers'], dtype=np.float64) * 2.0 ** -60
    Y0 = np.linalg.solve(Lam, F0)
    nsteps = int(round(T / args.h))
    nblocks = min(nsteps, args.blocks)
    assert nsteps % nblocks == 0
    tag = 'curv_%s_T%d_s%d_h%g' % (side, basis['log10_years'], args.scheme, args.h)
    check = [ch for ch in basis['checks'] if ch['scheme'] == args.scheme and ch['h'] == args.h]
    C = check[0]['C'] if check else basis['fit']['sampled']['C']
    out = {'model': basis['model'], 'log10_years': basis['log10_years'], 'years': T, 'direction': direction,
           'basis': os.path.basename(args.basis), 'basis_integers': basis['integers'],
           'scheme': args.scheme, 'h': args.h, 'C': C, 'init': None, 'rounds': []}
    P = np.zeros((K, NPAIR))                    # the quadratic part of the chart at the epoch, physical rows
    if args.init:
        with open(args.init) as f:
            old = json.load(f)
        assert old['direction'] == direction
        P = change_frame(np.array(old.get('next_tensor_physical') or old['initial_tensor_physical']),
                         old['basis_integers'], basis['integers'])
        out['init'] = os.path.basename(args.init)
    predicted = None
    restart, shift = None, np.zeros((K, NPAIR))      # records of the first pass, and the change of W since
    if args.records:
        assert args.jobs + args.efficiency_jobs > 1 and not args.init
        with open(args.records_result) as f:
            other = json.load(f)
        assert (other['direction'], other['years'], other['scheme'], other['h']) == (direction, T, args.scheme, args.h)
        first = other.get('first_pass_tensor_physical')
        if first is None:                       # a file written after the first pass only
            assert len(other['rounds']) == 1
            first = other['initial_tensor_physical']
        M = frame_change(other['basis_integers'], basis['integers'])
        restart = np.fromfile(args.records + '.restart.bin').reshape(-1, 13 + K * K + K * NPAIR).copy()
        for r in restart:
            r[13 + K * K:] = pairs_change(r[13 + K * K:].reshape(K, NPAIR), M).ravel()
            r[13:13 + K * K] = (r[13:13 + K * K].reshape(K, K) @ M).ravel()
        args.segments = len(restart)
        P_first = pairs_change(first, M)        # the chart the records hold, in the new coordinates
        out['records'] = {'result': os.path.basename(args.records_result), 'basis': other['basis'],
                          'segments': len(restart)}
        if args.records_samples:
            a = np.fromfile(args.records_samples).reshape(-1, 1 + K * K + K * NPAIR)
            assert len(a) == nblocks + 1 and abs(abs(a[-1, 0]) - T) < 1e-6 * T
            Fs = a[:, 1:1 + K * K].reshape(-1, K, K) @ M
            Zs = np.concatenate([pairs_change(a[i:i + 500, 1 + K * K:].reshape(-1, K, NPAIR), M)
                                 for i in range(0, len(a), 500)])
            del a
            H_first = float(row_sums(Zs).max())
            shift, Hls, predicted = fit_tensor(Fs, Zs)
            del Fs, Zs
            P = P_first + F0 @ shift
            out['records'].update(first_pass_sampled_H=H_first, fit_sampled_H_least_squares=float(Hls),
                                  fit_sampled_H=float(predicted))
            print('%s 1e%d records: sampled H %.4f in the new frame -> fit sampled H %.4f (least squares %.4f)' % (
                side, basis['log10_years'], H_first, predicted, Hls), flush=True)
        else:
            P = pairs_change(other.get('next_tensor_physical') or other['initial_tensor_physical'], M)
            shift = np.linalg.solve(F0, P - P_first)
        out['first_pass_tensor_physical'] = P_first.tolist()
    assert not args.segments or nblocks % args.segments == 0
    for rnd in range(args.passes):
        t0 = time.time()
        if restart is not None and args.jobs + args.efficiency_jobs > 1:
            _, F, Z, summ, blocks = run_segments(args.work, '%s_r%d' % (tag, rnd), args.scheme, direction * args.h,
                                                 nblocks, nsteps // nblocks, kappa, c, q, w, Y0, np.linalg.solve(Lam, P),
                                                 restart, shift, args.jobs, args.efficiency_jobs)
        else:
            _, F, Z, summ, blocks = run(args.work, '%s_r%d' % (tag, rnd), args.scheme, direction * args.h, nblocks,
                                        nsteps // nblocks, kappa, c, q, w, Y0, np.linalg.solve(Lam, P),
                                        restart_every=nblocks // args.segments if args.segments else 0)
            if args.segments:
                restart = np.fromfile(os.path.join(args.work, '%s_r%d.restart.bin' % (tag, rnd))).reshape(args.segments, -1)
                shift = np.zeros((K, NPAIR))
                out['first_pass_tensor_physical'] = P.tolist()      # the chart the restart records hold
        secs = time.time() - t0
        n = len(blocks)
        rec = {'round': rnd, 'B': summ['B'], 'H': summ['H'], 'H_rows': summ['Hrow'],
               'H_by_tenth_of_run': [float(blocks[i * n // 10:(i + 1) * n // 10, 2].max()) for i in range(10)],
               'initial_row_sum_max': float(row_sums(P).max()), 'seconds': secs}
        done = rnd == args.passes - 1 or (predicted is not None and summ['H'] <= args.accept * predicted)
        Pnext = None
        if not done:
            dW, Hls, Hfit = fit_tensor(F, Z)
            Pnext = P + F0 @ dW
            shift = shift + dW
            predicted = Hfit
            rec['fit_sampled_H_least_squares'] = float(Hls)
            rec['fit_sampled_H'] = float(Hfit)
        out['rounds'].append(rec)
        with open(args.out + '.partial', 'w') as f:     # the tensor of this pass and the refitted one
            json.dump(dict(out, initial_tensor_physical=P.tolist(),
                           next_tensor_physical=None if done else Pnext.tolist(),
                           shift_since_restart_records=None if done else shift.tolist()), f, indent=1)
        print('%s 1e%d round %d: B %.4f H %.6g%s [%.0fs]' % (
            side, basis['log10_years'], rnd, summ['B'], summ['H'],
            '' if done else '  -> fit sampled H %.4f (least squares %.4f)' % (Hfit, Hls), secs), flush=True)
        del F, Z
        if done:
            break
        P = Pnext
    H = out['rounds'][-1]['H']
    out['H'] = H
    out['C_times_H'] = C * H
    # the note's join condition 2 C H R < 0.413 at the million-year run, with physical radius R / C
    out['frame_radius_at_2CHR_0.413'] = 0.413 / (2 * C * H)
    out['physical_radius_at_2CHR_0.413'] = 0.413 / (2 * C * C * H)
    out['initial_tensor_physical'] = P.tolist()
    with open(args.out, 'w') as f:
        json.dump(out, f, indent=1)
    os.remove(args.out + '.partial')
    print('%s 1e%d: H %.4f, C %.4g, physical radius at 2CHR = 0.413: %.3g' % (
        side, basis['log10_years'], H, C, out['physical_radius_at_2CHR_0.413']), flush=True)


if __name__ == '__main__':
    main()
