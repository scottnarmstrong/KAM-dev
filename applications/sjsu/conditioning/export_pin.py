#!/usr/bin/env python3
"""Write a proposed frame and quadratic chart as a starting point for the quadratic driver.

`applications/sjsu/native/tensor` reads a `.pin` file of 21,312 bytes: one first-order checkpoint
row (12 state entries at scale 2^160 and 144 frame entries at scale 2^96, little-endian) followed
by 936 chart entries at scale 2^96, each as twenty six-bit digits. The backward file holds
reversed velocities, and reversed velocity rows of the frame and of the chart.

The state is copied from an epoch row of the checkpoint tables in `native/bench`. The frame is
the `integers` of a basis file, shifted from 2^60 to 2^96. The chart is the
`initial_tensor_physical` of the curvature result for the same basis. `--scale NUM DEN`
multiplies the frame by NUM/DEN and the chart by its square, as the driver's own fit does.

The values are proposals from binary64 experiments. Only the Lean replay of the driver can
accept them. Nothing here is validated arithmetic or a Lean claim.

`--selftest ../native` rebuilds the two starting points of the driver's own example from its
stored integers and compares their hashes with the ones it recorded.

Usage: python3 export_pin.py --basis results/basis_fwd_1e8.json --chart results/curvature_fwd_1e8.json \
           --table ../native/bench/1000-F.hex --out results/chart_fwd_1e8.pin [--scale 15 16]
       python3 export_pin.py --selftest ../native
"""
import argparse
import hashlib
import json
import os

WIDTHS = (24,) * 12 + (16,) * 144
PAIRS = [(i, j) for i in range(12) for j in range(i, 12)]


def unpack(row):
    out, i = [], 0
    for n in WIDTHS:
        out.append(int.from_bytes(row[i:i + n], 'little', signed=True))
        i += n
    return out


def pack(values):
    return b''.join(x.to_bytes(n, 'little', signed=True) for x, n in zip(values, WIDTHS))


def encode(values):
    out = bytearray()
    for z in values:
        assert -(1 << 119) <= z < 1 << 119
        v = z + (1 << 119)
        for _ in range(20):
            out.append((v & 63) + 33)
            v >>= 6
    return bytes(out)


def decode(b):
    return [sum((c - 33) << (6 * i) for i, c in enumerate(b[j:j + 20])) - (1 << 119) for j in range(0, len(b), 20)]


def selftest(native):
    """The example of the driver: its billion-year epoch row with the frame scaled by 15/16, and F.txt or B.txt."""
    with open(os.path.join(native, 'tensor', 'example', 'records.json')) as f:
        saved = {d['span']['side']: d['table'] for d in json.load(f)['diagnostics']
                 if d['span']['design'] == '1000' and (d['span']['start'], d['span']['end']) == (0, 128)}
    for side in 'FB':
        with open(os.path.join(native, 'bench', '1000-%s.hex' % side)) as f:
            v = unpack(bytes.fromhex(f.read().splitlines()[0]))
        with open(os.path.join(native, 'tensor', side + '.txt')) as f:
            cells = [int(a) for a in f.read().split()]
        digest = hashlib.sha256(pack([*v[:12], *(15 * y // 16 for y in v[12:])]) + encode(cells)).hexdigest()
        print('%s example: %s  %s' % (side, digest, 'matches the recorded hash' if digest == saved[side] else 'DIFFERS'))
        assert digest == saved[side]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('--selftest', default=None, metavar='NATIVE')
    ap.add_argument('--basis')
    ap.add_argument('--chart')
    ap.add_argument('--table', help='a native/bench/*.hex table of the same direction')
    ap.add_argument('--out')
    ap.add_argument('--scale', type=int, nargs=2, default=[1, 1], metavar=('NUM', 'DEN'))
    args = ap.parse_args()
    if args.selftest:
        return selftest(args.selftest)
    if not (args.basis and args.chart and args.table and args.out):
        ap.error('--basis, --chart, --table and --out are required')
    with open(args.basis) as f:
        basis = json.load(f)
    with open(args.chart) as f:
        chart = json.load(f)
    assert chart['basis_integers'] == basis['integers'], 'the chart belongs to another basis'
    assert chart['direction'] == basis['direction']
    backward = basis['direction'] < 0
    assert ('-B.' in args.table) == backward, 'table of the other direction'
    with open(args.table) as f:
        state = unpack(bytes.fromhex(f.read().splitlines()[0]))[:12]
    num, den = args.scale
    flip = lambda r: -1 if backward and r >= 6 else 1
    frame = [flip(r) * (int(x) << 36) * num // den for r, row in enumerate(basis['integers']) for x in row]
    P = chart['initial_tensor_physical']
    cells = [flip(r) * int(round(P[r][p] * 2.0 ** 96)) * num * num // (den * den) for r in range(12) for p in range(78)]
    data = pack(state + frame) + encode(cells)
    assert len(data) == 21312 and decode(data[2592:]) == cells and unpack(data[:2592]) == state + frame
    with open(args.out, 'wb') as f:
        f.write(data)
    B0 = max(sum(abs(x) for x in frame[12 * r:12 * r + 12]) for r in range(12)) / 2.0 ** 96
    H0 = max(sum(abs(cells[78 * r + p]) * (1 + (i != j)) for p, (i, j) in enumerate(PAIRS)) for r in range(12)) / 2.0 ** 96
    print('%s: %d bytes, sha256 %s' % (args.out, len(data), hashlib.sha256(data).hexdigest()))
    print('  %s, 10^%d years, scale %d/%d: frame row sum at the epoch %.6f, chart row sum at the epoch %.6f'
          % ('backward' if backward else 'forward', basis['log10_years'], num, den, B0, H0))


if __name__ == '__main__':
    main()
