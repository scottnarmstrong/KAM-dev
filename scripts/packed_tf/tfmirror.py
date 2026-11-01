#!/usr/bin/env python3
"""HD-LAYER: bit-exact mirror of the Taylor x Fourier kernel blocks (`KAM/CertificateSharp/PackedTF/Block.lean`) and
their Lean emitter (untrusted tooling; the kernel re-checks every block).

A Taylor x Fourier model is a list of M coefficient nodes (packed jet nodes on a rectangular box `Lb`, scale 2^P) and
a remainder `r0` (a `CertFixed P` mantissa). Every mirror function names its Lean counterpart:
  tf_coef   -> tfCoefOk    (the listed pair products summed on the window, one reduce `jRedW`)
  tf_add    -> tfAddOk     (`jAdd`)
  tf_scalez -> tfScaleZOk  (`jMul` with `jConstZ z`, `jRed` to 2^P)
  tf_affz   -> tfAffZOk    (`jAdd` of `jConstZ z` and +-a)
  tf_rad    -> tfMulRadUp  (the remainder of a truncated product)
  tf_sup    -> tfSup, tf_inv_out -> tfInvOk, tf_sqrt_out -> tfSqrtOk, tf_bound -> tfBoundOk
Big products go through GMP (ctypes, libgmp.so.10): CPython's Karatsuba takes 0.5 s per 3.3 Mbit product.
The jet-node mirror itself (`z_part`, `box_ok`, `j_red_w`, `j_red`, `j_add`, `j_up`, `narrow`, `nat_tree`) is
`scripts/packed/jet_gate_gen.py`, reused unchanged. Apache-2.0.
"""
import ctypes
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "scripts", "packed"))
import jet_gate_gen as JG  # noqa: E402
import gram_gate_gen as G  # noqa: E402
import functools  # noqa: E402

JG.periodic = functools.lru_cache(maxsize=256)(JG.periodic)      # the mask constants recur in every reduce

# ---------------------------------------------------------------------------------------------- GMP products
_gmp = ctypes.CDLL("libgmp.so.10")


class _Mpz(ctypes.Structure):
    _fields_ = [("alloc", ctypes.c_int), ("size", ctypes.c_int), ("d", ctypes.c_void_p)]


_gmp.__gmpz_init.argtypes = [ctypes.POINTER(_Mpz)]
_gmp.__gmpz_clear.argtypes = [ctypes.POINTER(_Mpz)]
_gmp.__gmpz_import.argtypes = [ctypes.POINTER(_Mpz), ctypes.c_size_t, ctypes.c_int, ctypes.c_size_t, ctypes.c_int,
                               ctypes.c_size_t, ctypes.c_void_p]
_gmp.__gmpz_export.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_size_t), ctypes.c_int, ctypes.c_size_t,
                               ctypes.c_int, ctypes.c_size_t, ctypes.POINTER(_Mpz)]
_gmp.__gmpz_export.restype = ctypes.c_void_p
_gmp.__gmpz_mul.argtypes = [ctypes.POINTER(_Mpz)] * 3
_gmp.__gmpz_sizeinbase.argtypes = [ctypes.POINTER(_Mpz), ctypes.c_int]
_gmp.__gmpz_sizeinbase.restype = ctypes.c_size_t


def _to_mpz(z, x):
    b = x.to_bytes((x.bit_length() + 7) // 8 or 1, "little")
    _gmp.__gmpz_import(ctypes.byref(z), len(b), -1, 1, 0, 0, b)


def gmul(a, b):
    """a * b for Python ints, through GMP when both are large."""
    if a.bit_length() < 200_000 or b.bit_length() < 200_000:
        return a * b
    sg = (a < 0) != (b < 0)
    a, b = abs(a), abs(b)
    za, zb, zc = _Mpz(), _Mpz(), _Mpz()
    for z in (za, zb, zc):
        _gmp.__gmpz_init(ctypes.byref(z))
    _to_mpz(za, a)
    _to_mpz(zb, b)
    _gmp.__gmpz_mul(ctypes.byref(zc), ctypes.byref(za), ctypes.byref(zb))
    nbytes = (_gmp.__gmpz_sizeinbase(ctypes.byref(zc), 2) + 7) // 8
    buf = ctypes.create_string_buffer(nbytes + 8)
    cnt = ctypes.c_size_t(0)
    _gmp.__gmpz_export(buf, ctypes.byref(cnt), -1, 1, 0, 0, ctypes.byref(zc))
    out = int.from_bytes(buf.raw[:cnt.value], "little")
    for z in (za, zb, zc):
        _gmp.__gmpz_clear(ctypes.byref(z))
    return -out if sg else out


def pc_mul(x, y):                                       # Complex.pcMul
    return (gmul(x[0], y[0]) - gmul(x[1], y[1]), gmul(x[0], y[1]) + gmul(x[1], y[0]))


# ---------------------------------------------------------------------------------------------- context
class Ctx(JG.Ctx):
    """The jet context on the rectangular box (-K0..K0) x (-K1..K1), row stride 4 K1 + 1."""

    def __init__(self, W, w, K0, K1, P, Q):
        self.B = JG.A.FixedB(P)
        self.W, self.P, self.Q = W, P, Q
        S = 4 * K1 + 1
        self.Lb = JG.Lay((-K0, -K1), (2 * K0 + 1, 2 * K1 + 1), S, w)
        self.Lw = JG.Lay((-2 * K0, -2 * K1), (4 * K0 + 1, 4 * K1 + 1), S, w)
        self.LU0 = JG.Lay((0, 0), (1, 1), S, w)
        self.off = self.Lb.slot((0, 0))
        assert self.off == self.Lw.slot((-K0, -K1))

    def wnorm(self, d):                                 # Norm.pcNorm (exact, no carry)
        return sum(abs(c) * JG._wceil(self.W, self.Q, abs(k[0])) * JG._wceil(self.W, self.Q, abs(k[1]))
                   for k, c in d.items())

    def pnorm(self, L, e, x):                           # Enc.pnorm
        nrm = self.wnorm(JG.unpack(L, x[0])) + self.wnorm(JG.unpack(L, x[1]))
        return self.B.ofRatUp(F(nrm, 2 ** (e + 2 * self.Q)))


def zero_node(C):
    """`jZero`-like box node of the zero function at scale 2^P (an exact leaf)."""
    return JG.Node(False, 1, C.P, (0, 0), 0, 0)


def node_bd(C, nd):                                     # Block.nodeBd
    return C.B.upAdd(nd.nb, nd.r)


# ---------------------------------------------------------------------------------------------- blocks
def tf_pair_sum(C, pairs):                              # Block.tfPairSum
    A_, xr, xi, r = 0, 0, 0, 0
    for a, b in pairs:
        A_ += JG.mul_load(C.Lb, C.Lb, a.A, b.A)
        p = pc_mul(a.x, b.x)
        xr += p[0]
        xi += p[1]
        r = C.B.upAdd(C.pmul_rad(a.nb, a.r, b.nb, b.r), r)
    return A_, (xr, xi), r


def tf_coef(C, bk, pairs, st):                          # Block.tfCoefOk (the exported node)
    for a, b in pairs:
        assert not a.u and not b.u and a.e == C.P and b.e == C.P
    A_, x, r = tf_pair_sum(C, pairs)
    return JG.j_red_w(C, bk, A_, 2 * C.P, x, r, C.P, st)


def renorm(C, bk, nd, st):                              # JetWit.jRenorm
    st["aB"] = max(st["aB"], nd.A)
    assert bk is None or nd.A <= bk.aB
    return JG.Node(nd.u, nd.A, nd.e, nd.x, nd.r, C.pnorm(C.lay(nd.u), nd.e, nd.x))


def tf_add(C, bk, a, b, st):                            # Block.tfAddOk (sum, then the norm bound recomputed)
    return renorm(C, bk, JG.j_add(C, a, b), st)


def const_z(C, z):                                      # Block.jConstZ
    return JG.Node(True, abs(z), C.P, (z, 0), 0, C.B.ofRatUp(F(abs(z), 2 ** C.P)))


def tf_scalez(C, bk, z, a, st):                         # Block.tfScaleZOk
    assert not a.u and a.e == C.P
    c = const_z(C, z)
    m = JG.Node(False, JG.mul_load(C.LU0, C.Lb, c.A, a.A), c.e + a.e, pc_mul(c.x, a.x),
                C.pmul_rad(c.nb, c.r, a.nb, a.r), C.B.upMul(c.nb, a.nb))
    st["aB"] = max(st["aB"], m.A)
    return JG.j_red(C, bk, m, C.P, st)


def tf_affz(C, bk, z, neg, a, st):                      # Block.tfAffZOk
    a2 = JG.Node(a.u, a.A, a.e, (-a.x[0], -a.x[1]), a.r, a.nb) if neg else a
    return renorm(C, bk, JG.j_add(C, const_z(C, z), a2), st)


def tf_rad(C, M, tl, na, nb_, r, s):                    # Block.tfMulRadUp (FixedB: upAdd is exact)
    B = C.B
    a = [node_bd(C, x) for x in na]
    b = [node_bd(C, x) for x in nb_]
    t = sum(B.upMul(a[i], b[j]) for i, j in tl)
    sa, sb = sum(a[:M]), sum(b[:M])
    return B.upAdd(B.upAdd(t, B.upMul(sa, s)), B.upMul(r, B.upAdd(sb, s)))


def tf_sup(C, nds, r):                                  # Block.tfSup
    return C.B.upAdd(sum(node_bd(C, x) for x in nds), r)


def tf_inv_out(C, nE, rE, nY, c):                       # Block.tfInvOk: c < 1, sup E <= c, the output remainder
    B = C.B
    dE = tf_sup(C, nE, rE)
    assert c < 1 and B.ble(dE, B.ofRatDown(c)), "inv residual too large"
    return B.upMul(B.upMul(tf_sup(C, nY, 0), dE), B.ofRatUp(1 / (1 - F(c))))


def tf_sqrt_out(C, nA, rA, nS, rS, nE, rE, cA, c1, cS, s0):  # Block.tfSqrtOk
    B = C.B
    assert c1 < cA and s0 > 0
    assert B.ble(tf_sup(C, nA, rA), B.ofRatDown(F(c1))), "sqrt: |f - cA| too large"
    assert B.ble(B.upAdd(tf_sup(C, nS, rS), B.ofRatUp(s0)), B.ofRatDown(cS)), "sqrt: |y - cS| too large"
    return B.upMul(tf_sup(C, nE, rE), B.ofRatUp(1 / F(s0)))


def tf_bound(C, degs, nds, r, s):                       # Block.tfBoundOk: the left side (the bound is ofRatDown eta)
    B = C.B
    return B.upAdd(sum(B.upMul(node_bd(C, x), B.ofRatUp(F(s) ** dg)) for x, dg in zip(nds, degs)), r)


# ---------------------------------------------------------------------------------------------- the book
def book_of(C, st, aC):
    """`JBook` from the observed loads (`jBookOk`'s guards), widths rounded up to a multiple of 8."""
    lb, aW, aB, smax = st["lb"], st["aW"], max(st["aB"], 1), st["smax"]
    Q = C.Q
    lr = (aW + JG.mul_load(C.Lb, C.Lb, 2 ** lb, 2 ** smax)).bit_length()
    lrb = (aB + JG.mul_load(C.Lb, C.LU0, 2 ** lb, 2 ** smax)).bit_length()
    ln = lb + 1
    lc = aC.bit_length() + 1
    lrc = (aB + JG.mul_load(C.LU0, C.LU0, 2 ** lb, 2 ** smax)).bit_length()
    lnc = lb + 1
    ls, lsb = aW.bit_length(), aB.bit_length()
    need = [ls + 2, lsb + 2, lb + 2]
    for L, l in ((C.Lw, lr), (C.Lb, lrb), (C.Lb, ln), (C.LU0, lc), (C.LU0, lrc), (C.LU0, lnc)):
        r, c = G.maxes(C.W, Q, L.lo, L.dims, L.S)
        need += [l + 2, (L.dims[0] * L.S * 2 ** l * r * c).bit_length()]
    w = max(need)
    w += (-w) % 8
    return JG.Book(lb=lb, lr=lr, lrb=lrb, ln=ln, aW=aW, aB=aB, smax=smax, ls=ls, lsb=lsb, off=C.off, w=w, P=C.P,
                   aC=aC, lc=lc, lrc=lrc, lnc=lnc, q=Q)


def book_lit(C, bk):
    return ("def jbk : JBook where\n  Lb := %s\n  LU0 := %s\n  Lw := %s\n  q := %d\n  lb := %d\n  lr := %d\n"
            "  lrb := %d\n  ln := %d\n  aW := %d\n  aB := %d\n  smax := %d\n  ls := %d\n  lsb := %d\n  off := %d\n"
            "  P := %d\n  aC := %d\n  lc := %d\n  lrc := %d\n  lnc := %d\n"
            % (JG.lay_lit(C.Lb), JG.lay_lit(C.LU0), JG.lay_lit(C.Lw), bk.q, bk.lb, bk.lr, bk.lrb, bk.ln, bk.aW, bk.aB,
               bk.smax, bk.ls, bk.lsb, bk.off, bk.P, bk.aC, bk.lc, bk.lrc, bk.lnc))


HEAD = """module

public import KAM.CertificateSharp.PackedTF.Block
public import KAM.CertificateSharp.Packed.JetIngest

/-!
# HD-LAYER probe `%s` (generated, opt-in, not built)

%s

Generated by `scripts/packed_tf/tfmirror.py` (driver `applications/hd11964/scripts/tf_slice.py`).
-/

@[expose] public noncomputable section

namespace KAM.CertificateSharp.PackedTF.Cell.%s

open KAM KAM.Certificate KAM.CertificateSharp.Packed KAM.CertificateSharp.PackedTF

abbrev LGF : Type := CertFixed %d

"""


class Emit(JG.Emit):
    """Node literals (narrow digits spread by `jSpread`, `JetIngest.lean`) and the probe text."""

    def node(self, name, nd, cand=False):
        """`def name : JNode LGF` (as `JG.Emit.node`); a candidate as `jCand gW jbk ⟨re, im⟩` (radius 0, the
        norm bound computed by the kernel)."""
        C = self.C
        if nd.u:
            x = "⟨(%d), (%d)⟩" % nd.x
        else:
            parts = []
            for pi, z in enumerate(nd.x):
                if z == 0:
                    parts.append("0")
                    continue
                wn, Y, L1, L2 = JG.narrow(C, z)
                body, m = JG.nat_tree(Y)
                self.chunks += m
                self.defs.append("def %s_%d : ℕ :=\n%s\n" % (name, pi, body))
                parts.append("jSpread %d %d %d %d %d %d %d %s_%d" % (C.Lb.dims[0], C.Lb.dims[1], C.Lb.S, C.Lb.w,
                                                                       wn, L1, L2, name, pi))
            x = "⟨%s,\n    %s⟩" % tuple(parts)
        if cand:
            assert not nd.u and nd.r == 0
            self.defs.append("def %s : JNode LGF :=\n  jCand gW jbk %s\n" % (name, x))
            return
        al = ("2 ^ %d" % (nd.A.bit_length() - 1)) if nd.A == 2 ** (nd.A.bit_length() - 1) else "%d" % nd.A
        self.defs.append("def %s : JNode LGF :=\n  ⟨%s, %s, %d, %s, ⟨%d⟩, ⟨%d⟩⟩\n" % (
            name, "true" if nd.u else "false", al, nd.e, x, nd.r, nd.nb))

    def write(self, path, name, doc, gW, bk, stmt):
        txt = HEAD % (name, doc, name, self.C.P)
        txt += gW + "\n" + book_lit(self.C, bk) + "\n" + "".join(d + "\n" for d in self.defs)
        txt += "set_option profiler true\nset_option profiler.threshold 1\n\ntheorem probe :\n    %s := by\n" \
               "  decide +kernel\n\nend KAM.CertificateSharp.PackedTF.Cell.%s\n" % (stmt, name)
        with open(path, "w") as f:
            f.write(txt)
