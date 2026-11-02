#!/usr/bin/env python3
"""MAG-PACKED-GATE: `jet_low_gen.py` (the bit-exact mirror of the packed jet chain, its book and plan) on MAG's
rectangular box, with GMP products. Untrusted tooling; the kernel re-checks everything.

Two changes, both made here by patching the imported modules (the scripts themselves are unchanged):
  - the layouts of `jet_gate_gen.Ctx` (LG00's square box of half-width H) become the rectangular box of the
    extraction JSON (`box = [HK, HL]`): the box `[-HK, HK] x [-HL, HL]` (rows of stride `4 HL + 1`), its product
    window `[-2HK, 2HK] x [-2HL, 2HL]` and the one-slot layout, as the Lean `PackLayout`s `<lo, dims, [S, 1], w, 1>`
    (the core's layouts and checks take per-axis extents; only the generators fixed a square);
  - `jet_gate_gen.pc_mul` multiplies through GMP (`gmpmul.mul`, exact), and `jet_gate_gen.periodic` is computed
    by doubling (shifts and additions, no long division) and cached (the same masks recur at every reduce).
`jet_low_gen`'s module-level `H` (only in its cache check and an import sanity assert) is set to max(HK, HL).
Usage: python3 -I scripts/packed/mag_jet.py MAG_STAGE.json --stage=Low|Full [jet_low_gen options] --cache=PATH
       [--wmin=W]
"""
import functools
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import gmpmul                  # noqa: E402
import jet_gate_gen as JG      # noqa: E402

D = json.load(open(sys.argv[1]))
HK, HL = D["box"]


def _init(self, W, w):
    self.B = JG.A.FixedB(JG.P)
    self.W = W
    self.Lb = JG.Lay((-HK, -HL), (2 * HK + 1, 2 * HL + 1), 4 * HL + 1, w)
    self.Lw = JG.Lay((-2 * HK, -2 * HL), (4 * HK + 1, 4 * HL + 1), 4 * HL + 1, w)
    self.LU0 = JG.Lay((0, 0), (1, 1), 4 * HL + 1, w)
    self.off = self.Lb.slot((0, 0))
    assert self.off == self.Lw.slot((-HK, -HL))


def _pc_mul(x, y):
    m = gmpmul.mul
    return (m(x[0], y[0]) - m(x[1], y[1]), m(x[0], y[1]) + m(x[1], y[0]))


@functools.lru_cache(maxsize=64)
def rep(w, N):
    """`(2^(w N) - 1) / (2^w - 1)` (N digits 1 at width w), by doubling: shifts and additions only."""
    res, L = 0, 0
    for b in bin(N)[2:] if N else "":
        res, L = res + (res << (w * L)), 2 * L
        if b == "1":
            res, L = 1 + (res << w), L + 1
    assert L == N
    return res


@functools.lru_cache(maxsize=32)
def _periodic(w, N, m):                                 # Digits.periodic, exact (cached)
    return gmpmul.mul(m, rep(w, N))


JG.Ctx.__init__ = _init
JG.pc_mul = _pc_mul
JG.periodic = _periodic
import jet_low_gen as JL       # noqa: E402  (reads sys.argv: --stage, ...)
JG.H = JL.H = max(HK, HL)
WMIN = int(next((a.split("=", 1)[1] for a in sys.argv if a.startswith("--wmin=")), "0"))
_book_of = JL.book_of


def book_of(C, st, aC):
    """`jet_low_gen.book_of` with the slot width raised to `--wmin` (a multiple of 8) when it is below: the torsion
    and invariance books share the jet's layout (`layoutEq`), width included, and a wider slot changes no value."""
    bk = _book_of(C, st, aC)
    if bk.w < WMIN:
        bk.w = WMIN + (-WMIN) % 8
    return bk


JL.book_of = book_of

if __name__ == "__main__":
    JL.main()
