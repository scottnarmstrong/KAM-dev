#!/usr/bin/env python3
"""Frame and inverse at every quarter-year vertex of the Taylor pilot, from the records of `crosscheck.py run`.

`crosscheck.py run` leaves a restart record of the Taylor pilot every 50,000 years. The gap monitor
of the checkpoint tools, native/checkpoints/watch.cpp, restarts the pilot from one record, follows
it to the next, and reports the largest row sums of the frame and of its inverse over every
quarter-year vertex in between. It inverts the frame directly at each vertex. It also checks that
the restart reproduces the next record byte for byte.

native/checkpoints/watch.py drives that program for a pilot that started from the stored frame of
the checkpoint tools. This script drives the same program, built by `watch.py build`, for a pilot
that started from a basis of this folder, and uses the routines of watch.py for the change of
basis and for reading the report. With `--axes` equal to the frame of the pilot the change of
basis is the identity. Another basis of the same direction can be evaluated on the same records.

The report holds the largest sum of each of the twelve rows of the inverse in every block. A
rescaling of the columns of the frame divides row j of the inverse by the factor of column j, so
these maxima give the inverse norm of every such rescaling.

A binary64 experiment with the state in 96-bit fixed point. Nothing here is a Lean claim.

    python3 ../native/checkpoints/watch.py build --out $W/watch/bin          (from this folder, once)
    python3 taylorcheck.py --native ../native --build $W/watch/bin --snaps $W/P/fwd9 \
        --basis results/basis_fwd_1e9.json --axes results/axes_fwd_1e9.txt --jobs 4 \
        --out $W/TC/taylor_fwd_1e9.json --summary results/taylor_fwd_1e9.json

`--from-year`, `--to-year` and `--list FILE` (start years, one per line) restrict the blocks.
An existing output file is extended, so an interrupted run resumes. About three CPU seconds per block.

The output holds every block. `--summary FILE` also writes a short record: the largest norms, the
maxima of the twelve rows, the start years of the blocks, the maxima of each hundredth of the run
and the twenty blocks with the largest inverse. `--rescaled results/adjusted_fwd_1e9.json` adds the
inverse norm of that basis on the same blocks, when it is the pilot's basis with rescaled columns,
and the column factors that the rule of adjust.py gives on these row maxima. `--own FILE` adds the
maxima of the symplectic flow over the same blocks, from the `.blocks.txt` file that basis.py wrote
for the same frame. `--mode both` also forms the inverse from the symplectic form and keeps the
consistency diagnostics of watch.cpp for every block.
"""
import argparse
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

K = 12


def read_records(folder, years):
    """Restart lines of the pilot for the given years, as bytes, from the pieces of `crosscheck.py run`."""
    want, found = set(years), {}
    names = sorted(f for f in os.listdir(folder) if f.startswith('chunk-') and f.endswith('.txt'))
    first = last = None
    for name in names:
        with open(os.path.join(folder, name), 'rb') as f:
            head = f.readline().split()             # PILOT direction start stop span ...
            assert head[0] == b'PILOT'
            lo, hi = int(head[2]), int(head[3])
            f.seek(0, os.SEEK_END)
            f.seek(max(0, f.tell() - 200))
            assert f.read().splitlines()[-1].split()[:2] == [b'END', b'%d' % hi], 'incomplete piece ' + name
            first = lo if first is None else first
            last = hi
            if not any(lo <= y <= hi for y in want - set(found)):
                continue
            f.seek(0)
            for line in f:
                if line.startswith(b'SNAP '):
                    y = int(line.split(None, 2)[1])
                    if y in want and y not in found:
                        found[y] = line
    return found, first, last


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--native', required=True, help='path of applications/sjsu/native')
    ap.add_argument('--build', required=True, help='folder made by `watch.py build`')
    ap.add_argument('--snaps', required=True, help='folder of `crosscheck.py run`')
    ap.add_argument('--basis', required=True, help='the basis file the pilot started from')
    ap.add_argument('--axes', required=True, help='the basis to evaluate, as a plain matrix')
    ap.add_argument('--span', type=int, default=50000, help='years between restart records')
    ap.add_argument('--from-year', type=int, default=0)
    ap.add_argument('--to-year', type=int, default=None)
    ap.add_argument('--list', default=None, help='file of block start years')
    ap.add_argument('--jobs', type=int, default=1)
    ap.add_argument('--efficiency-jobs', type=int, default=0, help='further workers through `taskpolicy -c utility`')
    ap.add_argument('--out', required=True)
    ap.add_argument('--summary', default=None, help='short record of the result')
    ap.add_argument('--mode', choices=('direct', 'both'), default='direct',
                    help='both: also the inverse from the symplectic form, and the consistency diagnostics of watch.cpp')
    ap.add_argument('--rescaled', default=None, help='a basis made from the pilot basis by adjust.py')
    ap.add_argument('--own', default=None,
                    help='.blocks.txt that basis.py check wrote for the same frame on the symplectic flow, with blocks of --span years')
    args = ap.parse_args()

    sys.path.insert(0, os.path.join(os.path.abspath(args.native), 'checkpoints'))
    import axes
    import watch

    build = Path(args.build).resolve()
    info = json.loads((build / 'build.json').read_text(encoding='ascii'))
    assert info['sources'] == watch.sources() and info['binary'] == axes.sha(build / 'watch'), 'rebuild watch'
    with open(args.basis) as f:
        basis = json.load(f)
    T, sign = int(basis['years']), int(basis['direction'])
    started = [int(x) for row in basis['integers'] for x in row]
    with open(os.path.join(args.snaps, 'frame.txt')) as f:
        assert [int(x) for x in f.read().split()] == started, 'the pilot did not start from this basis'
    d, digest = axes.load(Path(args.axes))

    # the routine of watch.py for the change from the frame of the pilot to the basis under test
    stored = axes.signed_seed
    axes.signed_seed = lambda seed, side: [0] * K + [x << 36 for x in started]
    try:
        change, coef = watch.coefficients(None, 'F' if sign > 0 else 'B', d)
    finally:
        axes.signed_seed = stored

    if args.list:
        with open(args.list) as f:
            starts = sorted({int(x) for x in f.read().split()})
    else:
        starts = list(range(args.from_year, args.to_year if args.to_year is not None else T, args.span))
    assert all(a % args.span == 0 and 0 <= a < T for a in starts)

    out = {'basis': os.path.basename(args.basis), 'axes': os.path.basename(args.axes), 'axes_sha256': digest,
           'years': T, 'direction': sign, 'span': args.span, 'mode': args.mode, 'watch': info, 'blocks': {}}
    if os.path.exists(args.out):
        with open(args.out) as f:
            old = json.load(f)
        assert all(old[k] == out[k] for k in ('basis', 'axes_sha256', 'years', 'direction', 'span'))
        assert old['watch']['binary'] == info['binary'] and old.get('mode', 'direct') == args.mode
        out['blocks'] = old['blocks']
    todo = [a for a in starts if str(a) not in out['blocks']]
    records, first, last = read_records(args.snaps, [a for a in todo] + [a + args.span for a in todo])
    assert first == 0 and last == T, 'the pilot run is incomplete'
    epoch, _, _ = read_records(args.snaps, [0])
    values = [float.fromhex(x) for x in epoch[0].decode('ascii').split()[14:]]
    assert all(int(values[j] * 2 ** 96) + int(values[K * K + j] * 2 ** 96) == started[j] << 36 for j in range(K * K)), \
        'the first record does not hold the basis'

    import queue
    slots = queue.Queue()
    for _ in range(args.jobs):
        slots.put(())
    for _ in range(args.efficiency_jobs):
        slots.put(('taskpolicy', '-c', 'utility'))

    def block(a):
        b = a + args.span
        data = ('%d %d %d %d\n' % (sign, watch.MODES.index(args.mode), a, b)).encode() + coef + records[a]
        slot = slots.get()
        try:
            run = subprocess.run([*slot, str(build / 'watch')], input=data, stdout=subprocess.PIPE, check=True)
        finally:
            slots.put(slot)
        s = watch.parse(run.stdout, a, b, records[a], records[b], change, args.mode)
        p = s['peaks']
        rec = {'B': p['B']['value'], 'B_quarter': p['B']['quarter'],
               'C': p['C']['value'], 'C_quarter': p['C']['quarter'],
               'B_rational_at_peak': p['B']['rational_at_candidate']['B'],
               'C_rational_at_peak': p['C']['rational_at_candidate']['C'],
               'inverse_row_max': [r['value'] for r in s['rows']['direct']],
               'cpu_seconds': s['cpu_seconds'], 'significand_bits': s['significand_bits']}
        if args.mode == 'both':             # G is the inverse that the symplectic form gives from the frame
            rec.update(G=p['G']['value'], G_quarter=p['G']['quarter'], **{k: p[k]['value'] for k in watch.DIAGNOSTICS})
        return a, rec

    def save():
        g = out['blocks']
        if g:
            top = lambda key: max(g, key=lambda a: g[a][key])
            out['vertices'] = len(g) * 4 * args.span + 1
            out['B'] = g[top('B')]['B']
            out['B_year'] = g[top('B')]['B_quarter'] / 4.0
            out['C'] = g[top('C')]['C']
            out['C_year'] = g[top('C')]['C_quarter'] / 4.0
            out['BC_over_T'] = out['B'] * out['C'] / T
            out['inverse_row_max'] = [max(g[a]['inverse_row_max'][j] for a in g) for j in range(K)]
            out['complete'] = len(g) == T // args.span
            if args.mode == 'both':
                out['G'] = max(r['G'] for r in g.values())
                for k in watch.DIAGNOSTICS:
                    out[k] = max(r[k] for r in g.values())
        tmp = args.out + '.tmp'
        with open(tmp, 'w') as f:
            json.dump(out, f)
        os.replace(tmp, args.out)

    done = 0
    with ThreadPoolExecutor(max_workers=args.jobs + args.efficiency_jobs) as pool:
        for a, rec in pool.map(block, todo):
            out['blocks'][str(a)] = rec
            done += 1
            if done % 200 == 0:
                save()
                print('%d of %d blocks' % (done, len(todo)), flush=True)
    save()
    if out['blocks']:
        print('%s on the Taylor pilot, %d blocks, %d quarter-year vertices: B %.6f at %.2f, C/T %.6f at %.2f, BC/T %.4f' % (
            out['axes'], len(out['blocks']), out['vertices'], out['B'], out['B_year'], out['C'] / T, out['C_year'],
            out['BC_over_T']))
    if args.summary and out['blocks']:
        g = {int(a): r for a, r in out['blocks'].items()}
        parts, per = 100, T // 100

        def by_part(value):
            best = [None] * parts
            for a, r in g.items():
                i, v = a // per, value(r)
                best[i] = v if best[i] is None else max(best[i], v)
            return best

        count = [0] * parts
        for a in g:
            count[a // per] += 1
        short = {k: out[k] for k in ('basis', 'axes', 'axes_sha256', 'years', 'direction', 'span', 'watch', 'vertices',
                                     'B', 'B_year', 'C', 'C_year', 'BC_over_T', 'inverse_row_max', 'complete')}
        if args.mode == 'both':
            short.update(mode='both', G=out['G'], **{k: out[k] for k in watch.DIAGNOSTICS},
                         blocks=[dict(start=a, B=g[a]['B'], C=g[a]['C'], G=g[a]['G'], **{k: g[a][k] for k in watch.DIAGNOSTICS})
                                 for a in sorted(g)])
        short.update(blocks_checked=len(g), blocks_in_run=T // args.span,
                     block_starts='all' if out['complete'] else sorted(g),
                     blocks_by_hundredth_of_run=count,
                     B_by_hundredth_of_run=by_part(lambda r: r['B']), C_by_hundredth_of_run=by_part(lambda r: r['C']),
                     largest_inverse=[{'start': a, 'B': g[a]['B'], 'C': g[a]['C'], 'C_year': g[a]['C_quarter'] / 4.0}
                                      for a in sorted(g, key=lambda a: -g[a]['C'])[:20]])
        if args.rescaled:
            with open(args.rescaled) as f:
                other = json.load(f)
            assert other['adjusted']['from'] == os.path.basename(args.basis) and args.axes.endswith(
                'axes_%s_1e%d.txt' % ('fwd' if sign > 0 else 'bwd', basis['log10_years'])), 'not a rescaling of the pilot basis'
            fac = other['adjusted']['factors']
            C2 = {a: max(r['inverse_row_max'][j] / fac[j] for j in range(K)) for a, r in g.items()}
            top = max(C2, key=C2.get)
            rows = [x / fac[j] for j, x in enumerate(out['inverse_row_max'])]
            mean = 1.0
            for x in out['inverse_row_max']:
                mean *= x ** (1.0 / K)
            short['rescaled'] = {'basis': os.path.basename(args.rescaled), 'factors': fac, 'C': C2[top], 'C_block_start': top,
                                 'inverse_row_max': rows,
                                 'C_by_hundredth_of_run': by_part(lambda r: max(r['inverse_row_max'][j] / fac[j] for j in range(K))),
                                 'factors_from_these_row_maxima': [x / mean for x in out['inverse_row_max']],
                                 'C_with_those_factors': mean}
        if args.own:                        # the same blocks on the symplectic flow: columns 19 and 20 are B and C
            own = {}
            with open(args.own) as f:
                for line in f:
                    q = line.split()
                    own[int(round(abs(float(q[0])))) - args.span] = (float(q[19]), float(q[20]))
            assert len(own) == T // args.span and all(a in own for a in g)
            mid = lambda v: sorted(v)[len(v) // 2]
            tenth = []
            for i in range(10):
                here = [a for a in g if a * 10 // T == i]
                if here:
                    rb, rc = [g[a]['B'] / own[a][0] for a in here], [g[a]['C'] / own[a][1] for a in here]
                    tenth.append({'tenth': i + 1, 'blocks': len(here), 'B_ratio': [min(rb), mid(rb), max(rb)],
                                  'C_ratio': [min(rc), mid(rc), max(rc)]})
            rest = [a for a in own if a not in g]
            short['symplectic_flow'] = {
                'file': os.path.basename(args.own), 'B_same_blocks': max(own[a][0] for a in g),
                'C_same_blocks': max(own[a][1] for a in g),
                'B_other_blocks': max(own[a][0] for a in rest) if rest else None,
                'C_other_blocks': max(own[a][1] for a in rest) if rest else None,
                'ratio_of_block_maxima_by_tenth_of_run': tenth,
                'note': 'ratios are this file over the symplectic flow, as minimum, median and maximum over the blocks checked'}
        with open(args.summary, 'w') as f:
            json.dump(short, f, indent=1)


if __name__ == '__main__':
    main()
