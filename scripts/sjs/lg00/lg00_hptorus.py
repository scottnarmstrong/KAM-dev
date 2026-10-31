#!/usr/bin/env python3
"""LG00-PREP P1, part 2: the invariant torus of h~ (sqrt form) or of the Taylor model h_K, in multiprecision
(mixed-precision Newton).

Untrusted tooling.  The double-precision torus of lg00_torus.py (for the exact h; h_K differs by ~1e-23 relative)
is the start.  Each step:
  * residual E = X_{h_K}(K) - d_omega K on the N x N grid in 520-bit fixed point (numpy object arrays of Python ints,
    scripts/spin_orbit/hpfft.py read-only for the FFTs; e^{i u_j} by mpmath; h_K and its gradient from the exact
    action-angle table of lg00_chart; the sqrt form evaluates sqrt((2I_1)(2I_2)) by an exact integer square root,
    the Taylor form uses T_K);
  * correction by the double-precision Haro-Luque frame of the current torus (lg00_torus.newton_step's formulas,
    1/3 cut), added to the fixed-point Fourier coefficients.  Double-precision noise is never injected: the starting
    coefficients below 1e-14 of their maximum (the double solve's own accuracy) and each correction's coefficients below 1e-15 of its maximum are
    dropped (they are rounding noise; the true values there are far smaller and are filled in by later steps).
The frequency omega = omega_2 (r, 1) is evaluated at 520 bits from r = (A + sqrt 5)/D (lg00_cf.json).
Output (results/lg00_hptorus_sqrt_N{N}.pkl, Taylor form: results/lg00_hptorus_N{N}.pkl): the Fourier coefficients
of u and v (2 pi chart; complex, as int mantissas at 2^-520, |k_i| < N/3), I0 (fixed point), the residual history, the
chart (s, kappa, ell, K, form).
Usage: python3 -I lg00_hptorus.py [N] [steps] [sqrt|taylor] [start.pkl]   (start: a warm start of the same N)
"""
import os, sys, math, json, time, pickle
import numpy as np
from fractions import Fraction as F
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts", "spin_orbit"))
import hpfft                     # noqa: E402  (read-only use; fixed point at 2^hpfft.P)
import lg00_torus as TT          # noqa: E402
import lg00_chart as CH          # noqa: E402
import lg00_data as D            # noqa: E402

P = hpfft.P
ONE = 1 << P
DENOISE0 = 1e-14      # relative cut of the starting double-precision coefficients (below: rebuilt by Newton)
DENOISE = 1e-15       # relative cut of each double-precision correction (its rounding noise)
mp.mp.prec = P + 64


def fx(x):
    """fixed point of an exact Fraction / int / mpf."""
    if isinstance(x, F):
        return (x.numerator << P) // x.denominator
    return int(mp.nint(mp.mpf(x) * ONE))


def mulfx(a, b):
    return (a * b) >> P


def omega_exact():
    cf = json.load(open(os.path.join(HERE, "results", "lg00_cf.json")))["Gamma1"]
    r = (mp.mpf(cf["A"]) + cf["B"] * mp.sqrt(5)) / cf["D"]
    w2 = mp.mpf(D.GAMMA_P["omega2"])
    return [r * w2, w2], cf


class HPModel:
    """h~(phi, I) (sqrt form) or h_K(phi, I) and the gradient on a grid, fixed point; the chart's exact table."""

    def __init__(self, chart):
        self.ch = chart
        self.terms = [(m1, m2, k1, k2, fx(C)) for (m1, m2, k1, k2), C in sorted(chart.table.items())]
        self.b = [fx(c) for c in CH.binom_half(chart.K)]
        self.s = [fx(x) for x in chart.s]
        self.Ic = [fx(x) for x in chart.Ic]
        self.invIc = [fx(1 / x) for x in chart.Ic]
        self.two_s1s2 = fx(2 * chart.s[0] * chart.s[1])

    def taylor(self, x):
        """T_K(x), T_K'(x) for a fixed-point array x."""
        b = self.b
        T = np.full(x.shape, b[-1], dtype=object)
        dT = np.zeros(x.shape, dtype=object)
        for c in reversed(b[:-1]):
            dT = mulfx(dT, x) + T
            T = mulfx(T, x) + c
        return T, dT

    def grad(self, ephi, I):
        """ephi[j] = (cos phi_j, sin phi_j) fixed-point arrays; I[j] fixed point.  Returns (h, dphi1, dphi2, dI1, dI2)."""
        sh = I[0].shape
        # powers of 2I and e^{i k phi} by recurrence
        twoI = [2 * I[0], 2 * I[1]]
        pw = [[np.full(sh, ONE, dtype=object)] for _ in range(2)]
        for j in range(2):
            for e in range(1, 4):
                pw[j].append(mulfx(pw[j][-1], twoI[j]))
        cis = []
        for j in range(2):
            c, s = ephi[j]
            lst = {0: (np.full(sh, ONE, dtype=object), np.zeros(sh, dtype=object))}
            for k in range(1, TT.KM + 1):
                pc, ps = lst[k - 1]
                lst[k] = (mulfx(pc, c) - mulfx(ps, s), mulfx(pc, s) + mulfx(ps, c))
                lst[-k] = (lst[k][0], -lst[k][1])
            cis.append(lst)
        if self.ch.form == "sqrt":
            # S = sqrt((2I_1)(2I_2)) (the product is at 2^{2P}, its integer root at 2^P); dS/dI_1 = 2I_2/S
            S12 = np.vectorize(math.isqrt, otypes=[object])(twoI[0] * twoI[1])
            dS1 = (twoI[1] << P) // S12
            dS2 = (twoI[0] << P) // S12
        else:
            x = [mulfx(I[j] - self.Ic[j], self.invIc[j]) for j in range(2)]
            T1, dT1 = self.taylor(x[0]); T2, dT2 = self.taylor(x[1])
            S12 = mulfx(self.two_s1s2, mulfx(T1, T2))
            dS1 = mulfx(self.two_s1s2, mulfx(mulfx(dT1, self.invIc[0]), T2))
            dS2 = mulfx(self.two_s1s2, mulfx(T1, mulfx(dT2, self.invIc[1])))
        z = lambda: np.zeros(sh, dtype=object)
        acc = {g: [z(), z(), z(), z(), z()] for g in ("A", "B")}
        for m1, m2, k1, k2, C in self.terms:
            g = "B" if m1 % 2 else "A"
            e1, e2 = m1 // 2, m2 // 2
            c1, s1 = cis[0][k1]; c2, s2 = cis[1][k2]
            ck = mulfx(c1, c2) - mulfx(s1, s2)           # cos(k.phi)
            sk = mulfx(s1, c2) + mulfx(c1, s2)           # sin(k.phi)
            R = mulfx(pw[0][e1], pw[1][e2])
            CR = mulfx(C, R)
            a = acc[g]
            a[0] += mulfx(CR, ck)
            a[1] += -k1 * mulfx(CR, sk)
            a[2] += -k2 * mulfx(CR, sk)
            if e1:
                a[3] += mulfx(mulfx(C, 2 * e1 * mulfx(pw[0][e1 - 1], pw[1][e2])), ck)
            if e2:
                a[4] += mulfx(mulfx(C, 2 * e2 * mulfx(pw[0][e1], pw[1][e2 - 1])), ck)
        A, B = acc["A"], acc["B"]
        h = A[0] + mulfx(S12, B[0])
        d1 = A[1] + mulfx(S12, B[1]); d2 = A[2] + mulfx(S12, B[2])
        dI1 = A[3] + mulfx(S12, B[3]) + mulfx(dS1, B[0])
        dI2 = A[4] + mulfx(S12, B[4]) + mulfx(dS2, B[0])
        return h, d1, d2, dI1, dI2


def to_grid(C):
    """complex coefficients (re, im) int arrays (N, N), standard FFT order -> grid values (inverse DFT)."""
    re, im = hpfft.fft2(C[0].copy(), C[1].copy(), +1)
    return re, im


def to_coef(re, im):
    N = re.shape[0]
    R, I = hpfft.fft2(re.copy(), im.copy(), -1)
    return np.vectorize(lambda x: x // (N * N), otypes=[object])(R), np.vectorize(lambda x: x // (N * N), otypes=[object])(I)


def neg_index(A):
    """A[-k1, -k2] in standard FFT order."""
    return np.roll(np.flip(np.roll(np.flip(A, 0), 1, 0), 1), 1, 1)


def hermitian_half(A, sign):
    """(A_k + sign A_{-k}) / 2, exact integers (floor): sign -1 for imaginary parts, +1 for real parts."""
    B = neg_index(A)
    return np.vectorize(lambda x, y: (int(x) + sign * int(y)) // 2, otypes=[object])(A, B)


def flt(a):
    return np.vectorize(lambda x: float(F(int(x), ONE)) if x else 0.0, otypes=[float])(a)


def cut_mask(N):
    k = np.fft.fftfreq(N, 1 / N)
    k1, k2 = np.meshgrid(k, k, indexing="ij")
    return (np.abs(k1) < N / 3) & (np.abs(k2) < N / 3)


class HPTorus:
    def __init__(self, N, chart, npz, start=None):
        d = np.load(npz)
        assert d["u"].shape[0] <= N or True
        self.N = N
        self.ch = chart
        self.M = HPModel(chart)
        om, self.cf = omega_exact()
        self.om_mp = om
        self.om_f = np.array([float(x) for x in om])
        self.om_fx = [fx(x) for x in om]
        # start from the double torus, resampled to N
        u0, v0 = d["u"], d["v"]
        N0 = u0.shape[0]
        self.U = [None, None]; self.V = [None, None]
        mask = cut_mask(N)
        for j in range(2):
            for src, dst in ((u0[..., j], self.U), (v0[..., j], self.V)):
                C0 = np.fft.fft2(src) / N0 ** 2
                C = np.zeros((N, N), complex)
                C0 = np.where(np.abs(C0) >= DENOISE0 * np.abs(C0).max(), C0, 0)   # double FFT noise: drop
                k0 = np.fft.fftfreq(N0, 1 / N0).astype(int)
                for a in range(N0):
                    for b in range(N0):
                        ka, kb = k0[a], k0[b]
                        if abs(ka) < N / 3 and abs(kb) < N / 3 and abs(ka) < N0 / 3 and abs(kb) < N0 / 3:
                            C[ka % N, kb % N] = C0[a, b]
                re = np.vectorize(lambda x: int(round(x * 2.0 ** 60)) << (P - 60), otypes=[object])(C.real)
                im = np.vectorize(lambda x: int(round(x * 2.0 ** 60)) << (P - 60), otypes=[object])(C.imag)
                dst[j] = [re, im]
        self.I0 = [fx(F(float(x)).limit_denominator(10 ** 18)) for x in d["I0"]]
        if start is not None:
            st = pickle.load(open(start, "rb"))
            assert st["N"] == N and st["P"] == P
            self.U, self.V, self.I0 = st["U"], st["V"], list(st["I0"])
        self.symmetrize()
        th = np.arange(N) / N
        self.cis_grid = []
        for j in range(2):
            c = np.array([fx(mp.cos(2 * mp.pi * t)) for t in th], dtype=object)
            s = np.array([fx(mp.sin(2 * mp.pi * t)) for t in th], dtype=object)
            self.cis_grid.append((c, s))
        k = np.fft.fftfreq(N, 1 / N).astype(int)
        self.k1, self.k2 = np.meshgrid(k, k, indexing="ij")
        self.k1 = self.k1.astype(object); self.k2 = self.k2.astype(object)
        self.hist = []

    def symmetrize(self):
        """reversibility: h(-phi, I) = h(phi, I) (only cosines), so the zero-average torus has u odd and v even, i.e.
        purely imaginary u and real v coefficients; project exactly (removes double-precision noise that would
        otherwise give the witnesses complex coefficients and the packed products four non-empty parts)."""
        for j in range(2):
            self.U[j][0] = np.zeros_like(self.U[j][0])
            self.V[j][1] = np.zeros_like(self.V[j][1])
            # exact Hermitian symmetry (u, v real): the double-precision corrections are Hermitian only to ~1e-17,
            # and the grid sees only the real part, i.e. (X_k + conj X_{-k})/2; the stored coefficients must be that
            self.U[j][1] = hermitian_half(self.U[j][1], -1)
            self.V[j][0] = hermitian_half(self.V[j][0], +1)

    def grid_state(self):
        N = self.N
        u = [to_grid(self.U[j])[0] for j in range(2)]
        v = [to_grid(self.V[j])[0] for j in range(2)]
        eiu = []
        for j in range(2):
            vals = u[j].ravel()
            cs = np.array([fx(mp.cos(mp.mpf(int(x)) / ONE)) for x in vals], dtype=object).reshape(N, N)
            sn = np.array([fx(mp.sin(mp.mpf(int(x)) / ONE)) for x in vals], dtype=object).reshape(N, N)
            eiu.append((cs, sn))
        ephi = []
        for j in range(2):
            c0, s0 = self.cis_grid[j]
            C0 = c0[:, None] if j == 0 else c0[None, :]
            S0 = s0[:, None] if j == 0 else s0[None, :]
            C0 = np.broadcast_to(C0, (N, N)); S0 = np.broadcast_to(S0, (N, N))
            cu, su = eiu[j]
            ephi.append((mulfx(C0, cu) - mulfx(S0, su), mulfx(S0, cu) + mulfx(C0, su)))
        I = [self.I0[j] + v[j] for j in range(2)]
        return u, v, eiu, ephi, I

    def residual(self):
        u, v, eiu, ephi, I = self.grid_state()
        h, d1, d2, dI1, dI2 = self.M.grad(ephi, I)
        # d_omega K: angles omega + d_omega u, actions d_omega v  (spectral, fixed point)
        def dom(Cpair):
            re, im = Cpair
            kw = self.k1 * self.om_fx[0] + self.k2 * self.om_fx[1]            # fixed point (ints)
            nre = -((im * kw) >> P); nim = (re * kw) >> P                      # i (k.w) c
            return to_grid((nre, nim))[0]
        E = [dI1 - self.om_fx[0] - dom(self.U[0]), dI2 - self.om_fx[1] - dom(self.U[1]),
             -d1 - dom(self.V[0]), -d2 - dom(self.V[1])]
        return E, h, (u, v, eiu)

    def step(self, log=print):
        t = time.time()
        E, h, st = self.residual()
        Ef = np.stack([flt(e) for e in E], -1)
        err = float(np.abs(Ef).max())
        energy = float(F(int(sum(h.ravel())), ONE * self.N * self.N))
        # double-precision frame of the current torus (double copies of u, v)
        uf = np.stack([flt(x) for x in st[0]], -1); vf = np.stack([flt(x) for x in st[1]], -1)
        I0f = np.array([float(F(x, ONE)) for x in self.I0])
        dK, dI0 = correction(self.N, self.om_f, uf, vf, I0f, Ef, self.ch)
        # add the correction (coefficients, 1/3 cut)
        mask = cut_mask(self.N)
        for j in range(2):
            for comp, dst in ((dK[..., j], self.U[j]), (dK[..., 2 + j], self.V[j])):
                C = np.fft.fft2(comp) / self.N ** 2
                C[~mask] = 0
                C[0, 0] = 0
                C[np.abs(C) < DENOISE * np.abs(C).max()] = 0                  # double rounding noise: drop
                re = np.vectorize(lambda x: int(round(x * 2.0 ** 200)) << (P - 200), otypes=[object])(C.real)
                im = np.vectorize(lambda x: int(round(x * 2.0 ** 200)) << (P - 200), otypes=[object])(C.imag)
                dst[0] = dst[0] + re; dst[1] = dst[1] + im
        for j in range(2):
            self.I0[j] += int(round(dI0[j] * 2.0 ** 200)) << (P - 200)
        self.symmetrize()
        self.hist.append(dict(err=err, energy=energy, seconds=round(time.time() - t, 1)))
        log("  hp step: |E| before = %.3e  <h(K)> = %.17e  (%.0f s)" % (err, energy, time.time() - t))
        return err


def correction(N, om, u, v, I0, E, chart):
    """the double-precision Newton correction dK (grid, 4 comps) and the shift of I0, for the residual E, using
    lg00_torus's frame (exact-h derivatives: differs from h_K by ~1e-23 relative, irrelevant for a correction)."""
    G = TT.Grid(N)
    Kt = np.concatenate([u, v], -1)
    L = np.zeros((N, N, 4, 2))
    for j in range(2):
        L[..., :, j] = G.d(Kt, j)
        L[..., j, j] += 1.0
    B = np.linalg.inv(np.einsum("...ki,...kj->...ij", L, L))
    Nm = np.einsum("ab,...bk,...kj->...aj", TT.J4, L, B)
    P_ = np.concatenate([L, Nm], -1)
    Pi = np.linalg.inv(P_)
    form = TT.action_angle_form(np.array([[float(x) for x in r] for r in chart.Q]))
    Hm = TT.AAHam(form)
    phi = np.stack([G.t1 + u[..., 0], G.t2 + u[..., 1]], -1)
    _, g, Hs = Hm.derivs(phi, I0 + v)
    DX = np.einsum("ab,...bc->...ac", TT.J4, Hs.real)
    dN = G.dth(Nm.reshape(Nm.shape[:2] + (8,)), om).reshape(Nm.shape)
    Tm = np.einsum("...ab,...bc->...ac", Pi, np.einsum("...ab,...bc->...ac", DX, Nm) - dN)[..., :2, :]
    eta = np.einsum("...ab,...b->...a", Pi, E)
    etaL, etaN = eta[..., :2], eta[..., 2:]
    xiN = G.solve(etaN - etaN.mean(axis=(0, 1)), om)
    rhs = etaL + np.einsum("...ab,...b->...a", Tm, xiN)
    xiN0 = np.linalg.solve(Tm.mean(axis=(0, 1)), -rhs.mean(axis=(0, 1)))
    xiN = xiN + xiN0
    rhs = etaL + np.einsum("...ab,...b->...a", Tm, xiN)
    xiL = G.solve(rhs - rhs.mean(axis=(0, 1)), om)
    dK = np.einsum("...ab,...b->...a", P_, np.concatenate([xiL, xiN], -1))
    dK = dK - 0                                      # angles: zero-average phase normalisation below
    dI0 = dK[..., 2:].mean(axis=(0, 1))
    dK[..., 2:] -= dI0
    dK[..., :2] -= dK[..., :2].mean(axis=(0, 1))
    return dK, dI0


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 128
    steps = int(sys.argv[2]) if len(sys.argv) > 2 else 4
    form = sys.argv[3] if len(sys.argv) > 3 else "sqrt"
    start = sys.argv[4] if len(sys.argv) > 4 else None
    d = np.load(os.path.join(HERE, "results", "lg00_torus_N128.npz"))
    chart = CH.default_chart(d["I0"], form=form)
    T = HPTorus(N, chart, os.path.join(HERE, "results", "lg00_torus_N128.npz"), start)
    print("form", form, "start", start)
    print("omega =", [mp.nstr(x, 30) for x in T.om_mp])
    for i in range(steps):
        T.step()
    E, h, st = T.residual()
    err = max(float(np.abs(flt(e)).max()) for e in E)
    T.hist.append(dict(err=err, final=True))
    print("final |E| = %.3e" % err)
    out = os.path.join(HERE, "results", ("lg00_hptorus_sqrt_N%d.pkl" if form == "sqrt" else "lg00_hptorus_N%d.pkl") % N)
    with open(out, "wb") as f:
        pickle.dump(dict(N=N, P=P, U=T.U, V=T.V, I0=T.I0, hist=T.hist, s=[str(x) for x in chart.s],
                         kappa=str(chart.kappa), ell=str(chart.ell), K=chart.K, form=form,
                         Q=[[str(x) for x in r] for r in chart.Q]), f)
    print("saved", out)


if __name__ == "__main__":
    main()
