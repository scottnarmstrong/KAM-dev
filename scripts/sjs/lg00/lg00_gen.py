#!/usr/bin/env python3
"""LG00-PREP P1, part 3: the LG00 certificate data (`TorusCertificate 2 (CertFixed PB)`) and its exact dry run.

Untrusted tooling.  Builds, from the multiprecision torus (lg00_hptorus.py) and the exact chart (lg00_chart.py),
every field of the landed `TorusCertificate` (KAM/Certificate/Defs.lean) as the Python objects of the SO track's
mirror (scripts/spin_orbit/sofx_*.py, imported read-only), then runs, in exact fixed-point/rational arithmetic and
without the kernel, every sub-check of `checkTorusCertificateSharp` (KAM/CertificateSharp/Sharp.lean):
    checkStatic, checkHamBounds, checkEmbedding, checkInvariance, checkEnergy, checkGram, checkTorsion (sofx_check),
    sharpTest (lg00_sharp.py, the exact transcription of ConstantsQ.lean),
and reports every margin.  Products of genuine models take the landed packed route with generated advice
(sofx_packed.PackedEngine: advice from the exact product, then the landed packed check).
Chart and data:
  * the Hamiltonian of the torus pickle's chart form (lg00_chart): sqrt form h~ = (kappa/ell) [A + sqrt(2I_1) sqrt(2I_2) B]
    = (kappa/ell) [A + 2 s1 s2 sqrt(1 + x1) sqrt(1 + x2) B] (the landed `HamExpr.sqrt`, mirrored by lg00_sqrtmirror.py,
    with two square-root and two reciprocal witnesses), or the
    Taylor form h_K = (kappa/ell) [A + 2 s1 s2 T_K(x1) T_K(x2) B]; jet by the mirror of the landed compiler;
  * embedding K~(theta) = (theta + u/(2 pi), (I0 - I_c + v)/ell): angles stored at angleDeg -1 (the RealPoly holds u),
    actions at actionDeg 0; truncation: the kept set {k : max_comp |c_k| e^{2 pi rho |k|_1} >= 10^-L ref};
  * character witnesses E_k ~ exp(i k.u(theta)) for every char key of the jet (one per +-pair), same truncation;
  * Gram inverse from double precision (48-bit), torsion inverse from the mirror's own averages;
  * frequency box of omega* = (kappa/s) omega_2 (r, 1) (s = 1 + 10^-6; the torus's frequency is s omega* = kappa omega),
    r = (A + sqrt 5)/D from a sqrt 5 enclosure at 10^-110;
  * gamma = (9/40) |kappa omega_2| / s (P2: IsDiophantine (9/40) 1 ![r, 1], scaled by isDiophantine_smul_rP), tau = 1.
Usage: python3 -I lg00_gen.py HPTORUS.pkl L [RHO MU CUTFULL CUTLOW KCAP]
(report results/lg00_dryrun_sqrt_L<L>.json for a sqrt-form torus, results/lg00_dryrun_L<L>.json for a Taylor one)
"""
import os, sys, math, json, time, pickle
import numpy as np
from fractions import Fraction as F
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts", "spin_orbit"))
import sofx_arith as A        # noqa: E402  (read-only use: the SO mirror of the landed checker)
import sofx_model as M        # noqa: E402
import sofx_check as C        # noqa: E402
import sofx_packed as PK      # noqa: E402
import adv_jet                # noqa: E402
import hpfft                  # noqa: E402
import lg00_chart as CH       # noqa: E402
import lg00_sharp as SH       # noqa: E402
import lg00_data as D         # noqa: E402
import lg00_sqrtmirror as SQ  # noqa: E402

SQ.install()                  # the sqrt primitive for the mirror (wraps adv_jet / toy_arith / sofx_model in-process)

PB = int(os.environ.get("LG00_PB", "192"))     # CertFixed precision (LG00-CERT: env LG00_PB)
TP = 2 * math.pi
GAMMA_DIR = F(7, 100) if D.GAMMA_SEL == "2" else F(9, 40)   # isDiophantine_rPP / _rP
PIN_HALVINGS, PIN_ORDER = 8, 60
EXP_HALV, EXP_ORDER = 12, 30
WIT_DIGITS = int(os.environ.get("LG00_WD", "6"))  # witnesses at L + 6 digits (at L + 2 their radii dominate)


def log(*a):
    print("[%s]" % time.strftime("%H:%M:%S"), *a, flush=True)


def up3(x):
    x = F(x)
    e = math.floor(math.log10(float(x))) - 2
    Dd = F(10) ** e
    return math.ceil(x / Dd) * Dd


def weight_for(rho, s, N, digits=30):
    x = M.ratExpUp(2 * A.PI_UP * F(rho), s, N)
    Dd = 10 ** digits
    return F(-((-x.numerator * Dd) // x.denominator), Dd)


def pi_enclosure(B, k=72, j=21):
    lo, up = A.piLowRat(k, j), A.piUpRat(k, j)
    return A.PiEnclosure(B.ofRatDown((lo + up) / 2), B.upAdd(B.ofRatUp((up - lo) / 2), 4), k, j)


def toy_ops(prog):
    tr = {"const": lambda o: ("C", o[1], o[2], o[3]), "action": lambda o: ("A", o[1]),
          "char": lambda o: ("X", list(o[1])), "add": lambda o: ("+", o[1], o[2]), "mul": lambda o: ("*", o[1], o[2]),
          "inv": lambda o: ("I", o[1]), "sqrt": lambda o: ("S", o[1])}
    return [tr[o[0]](o) for o in prog]


# ---------------------------------------------------------------------------------------------- torus data
class TorusData:
    def __init__(self, pkl):
        d = pickle.load(open(pkl, "rb"))
        self.d = d
        self.N, self.P = d["N"], d["P"]
        self.U, self.V, self.I0 = d["U"], d["V"], d["I0"]
        self.chart = CH.Chart(F(d["kappa"]), F(d["ell"]), [F(x) for x in d["s"]], d["K"], form=d.get("form", "taylor"))
        k = np.fft.fftfreq(self.N, 1 / self.N).astype(int)
        self.k1, self.k2 = np.meshgrid(k, k, indexing="ij")

    def coef(self, arr, a, b):
        """exact Fraction of a coefficient int at 2^-P."""
        return F(int(arr[a, b]), 1 << self.P)

    def floats(self):
        f = lambda x: float(F(int(x), 1 << self.P))
        vf = np.vectorize(f, otypes=[float])
        U = [vf(self.U[j][0]) + 1j * vf(self.U[j][1]) for j in range(2)]
        V = [vf(self.V[j][0]) + 1j * vf(self.V[j][1]) for j in range(2)]
        return U, V

    def kept(self, rho, L, kcap=None):
        """the kept set; kcap (optional) caps |k|_1 (excludes cut-edge values of the numerical torus)."""
        U, V = self.floats()
        ell = float(self.chart.ell)
        w = np.exp(TP * rho * (np.abs(self.k1) + np.abs(self.k2)))
        Amp = np.max([np.abs(U[0]) / TP, np.abs(U[1]) / TP, np.abs(V[0]) / ell, np.abs(V[1]) / ell], axis=0) * w
        ref = Amp.max()
        mask = Amp >= 10.0 ** (-L) * ref
        if kcap is not None:
            mask &= (np.abs(self.k1) + np.abs(self.k2)) <= kcap
        return mask, ref

    def mant(self, x, extra=0):
        """int at 2^-P (Python int) -> mantissa at 2^-PB (nearest)."""
        sh = self.P - PB + extra
        x = int(x)
        return (x + (1 << (sh - 1))) >> sh


def half_keys(mask, k1, k2):
    out = []
    for a, b in zip(*np.nonzero(mask)):
        kk = (int(k1[a, b]), int(k2[a, b]))
        if kk > (0, 0):
            out.append((kk, a, b))
    return sorted(out)


def build_embedding(B, T, mask):
    ch = T.chart
    hk = half_keys(mask, T.k1, T.k2)
    angle = []
    for j in range(2):
        re, im = T.U[j]
        angle.append(M.RealPoly(B.ofInt(0), [(kk, (T.mant(re[a, b]), T.mant(im[a, b]))) for kk, a, b in hk]))
    action = []
    for j in range(2):
        re, im = T.V[j]
        # (I0 - I_c + v)/ell ; mantissa of v_k / ell: exact division of the 2^-P int by ell
        z = (F(int(T.I0[j]), 1 << T.P) - ch.Ic[j]) / ch.ell
        zero = B.ofRatDown(z)
        half = []
        for kk, a, b in hk:
            cr = F(int(re[a, b]), 1 << T.P) / ch.ell
            ci = F(int(im[a, b]), 1 << T.P) / ch.ell
            half.append((kk, (B.ofRatDown(cr), B.ofRatDown(ci))))
        action.append(M.RealPoly(zero, half))
    return M.Embedding([-1, -1], angle, [0, 0], action), len(hk)


def char_keys(prog):
    ks = set()
    for op in prog:
        if op[0] == "char":
            k = tuple(op[1])
            ks.add(max(k, tuple(-x for x in k)))
    return sorted(ks)


def char_witnesses(B, T, keys, rho, L, mask):
    """E_k = exp(i k.u(theta)) at 520 bits on the grid (mpmath for e^{i u_j}), FFT, truncation, mantissas.  u is the
    EMBEDDING's u (the kept set `mask`, at the certificate's mantissas), so that E_k matches the checker's phase."""
    N, P = T.N, T.P
    ONE = 1 << P
    mp.mp.prec = P + 64
    u = []
    sh = P - PB
    for j in range(2):
        re = np.where(mask, np.vectorize(lambda x: T.mant(x) << sh, otypes=[object])(T.U[j][0]), 0).astype(object)
        im = np.where(mask, np.vectorize(lambda x: T.mant(x) << sh, otypes=[object])(T.U[j][1]), 0).astype(object)
        re, im = hpfft.fft2(re, im, +1)
        u.append(re)
    eiu = []
    for j in range(2):
        vals = u[j].ravel()
        cs = np.array([int(mp.nint(mp.cos(mp.mpf(int(x)) / ONE) * ONE)) for x in vals], dtype=object).reshape(N, N)
        sn = np.array([int(mp.nint(mp.sin(mp.mpf(int(x)) / ONE) * ONE)) for x in vals], dtype=object).reshape(N, N)
        eiu.append((cs, sn))
    mulc = lambda a, b: (((a[0] * b[0] - a[1] * b[1]) >> P), ((a[0] * b[1] + a[1] * b[0]) >> P))
    w = np.exp(TP * rho * (np.abs(T.k1) + np.abs(T.k2)))
    out = []
    for k in keys:
        acc = (np.full((N, N), ONE, dtype=object), np.zeros((N, N), dtype=object))
        for j in range(2):
            base = eiu[j] if k[j] >= 0 else (eiu[j][0], -eiu[j][1])
            for _ in range(abs(k[j])):
                acc = mulc(acc, base)
        R, I = hpfft.fft2(acc[0].copy(), acc[1].copy(), -1)
        R = np.vectorize(lambda x: x // (N * N), otypes=[object])(R)
        I = np.vectorize(lambda x: x // (N * N), otypes=[object])(I)
        amp = np.vectorize(lambda x: abs(float(F(int(x), ONE))), otypes=[float])
        Amp = np.maximum(amp(R), amp(I)) * w
        mask = Amp >= 10.0 ** (-L) * Amp.max()
        poly = sorted(((int(T.k1[a, b]), int(T.k2[a, b])), (T.mant(R[a, b]), T.mant(I[a, b])))
                      for a, b in zip(*np.nonzero(mask)))
        out.append((k, (poly, PIN_HALVINGS, PIN_ORDER)))
    return out


def gram_inverse(B, T, mask_cut=1e-15):
    """B = (DK~^T DK~)^{-1} on the real grid (double), coefficients above mask_cut * max, as full sorted polys."""
    U, V = T.floats()
    N = T.N
    ell = float(T.chart.ell)
    grid = lambda C: np.fft.ifft2(C) * N * N
    L = np.zeros((N, N, 4, 2), complex)
    for j in range(2):
        mult = 1j * (T.k1 if j == 0 else T.k2)
        for i in range(2):
            L[..., i, j] = grid(U[i] * mult)
            L[..., 2 + i, j] = TP * grid(V[i] * mult) / ell
        L[..., j, j] += 1
    Bm = np.linalg.inv(np.einsum("...ki,...kj->...ij", L.real, L.real))
    out = []
    for i in range(2):
        row = []
        for j in range(2):
            Cc = np.fft.fft2(Bm[..., i, j]) / N ** 2
            m = np.abs(Cc) > mask_cut * np.abs(Cc).max()
            poly = sorted(((int(T.k1[a, b]), int(T.k2[a, b])),
                           (B.ofRatDown(F(round(Cc[a, b].real * 2 ** 48), 2 ** 48)),
                            B.ofRatDown(F(round(Cc[a, b].imag * 2 ** 48), 2 ** 48))))
                          for a, b in zip(*np.nonzero(m)))
            row.append(poly)
        out.append(row)
    return out


def freq_box(kappa):
    cf = json.load(open(os.path.join(HERE, "results", "lg00_cf.json")))[D.GAMMA_CF]
    Dd = 10 ** 110
    s0 = F(math.isqrt(5 * Dd * Dd), Dd)
    s1 = s0 + F(1, Dd)
    rlo = (cf["A"] + cf["B"] * s0) / F(cf["D"])
    rhi = (cf["A"] + cf["B"] * s1) / F(cf["D"])
    if rlo > rhi:
        rlo, rhi = rhi, rlo
    w2 = F(D.GAMMA["omega2"])
    c0 = kappa * w2 * (rlo + rhi) / 2
    r0 = abs(kappa * w2) * (rhi - rlo) / 2
    return [(c0, r0), (kappa * w2, F(0))]


# ---------------------------------------------------------------------------------------------- the run
def torsion_witness(B, T):
    k = 3
    Cm = np.zeros((k, k), dtype=np.complex128)
    for l in range(k):
        for j in range(k):
            z = C.zeroModeBall(B, 2, C.entry(T, l, j, B))[0]
            Cm[l, j] = complex(float(B.val(z[0])), float(B.val(z[1])))
    S = np.linalg.inv(Cm)
    sc = 2 ** 40
    rows = [[(B.ofRatDown(F(round(S[i, j].real * sc), sc)), B.ofRatDown(F(round(S[i, j].imag * sc), sc)))
             for j in range(k)] for i in range(k)]
    return rows, Cm


LAST = {}          # the final objects of the last run (for the LG00-CERT emitter)


def run(pkl, L, rho, mu, cutFull, cutLow, out, kcap=None):
    t0 = time.time()
    T = TorusData(pkl)
    ch = T.chart
    B = A.FixedB(PB)
    rho, mu = F(rho), F(mu)
    mask, ref = T.kept(float(rho), L, kcap)
    emb, nhalf = build_embedding(B, T, mask)
    log("embedding: L %s, %d half keys (support %d)" % (L, nhalf, 2 * nhalf + 1))
    expr = ch.hamexpr()
    J = adv_jet.jet(2, expr)
    J["prog"] = [tuple(op) if op[0] != "char" else ("char", tuple(op[1])) for op in J["prog"]]
    keys = char_keys(J["prog"])
    log("jet: %d slots, %d char keys (+- pairs)" % (len(J["prog"]), len(keys)))
    wit = M.Witnesses([], [], char_witnesses(B, T, keys, float(rho), L + WIT_DIGITS, mask))
    log("char witnesses: sizes %s" % [len(w[1][0]) for w in wit.charWit])
    gi = gram_inverse(B, T)
    kappa = ch.kappa
    w2 = F(D.GAMMA["omega2"])
    s = 1 + F(1, 10 ** 6)
    s0 = s
    # LG00-T2: a torus solved at lam * omega (lg00_estar.py, exact energy) keeps omega* = (kappa / s0) omega_2,c (r, 1);
    # the certificate's scalar is s = s0 lam, so that s omega* is the torus's frequency
    if T.d.get("lam") is not None:
        s = s0 * F(T.d["lam"]).limit_denominator(10 ** 30)
        log("frequency scale: lam - 1 = %.6e, s = %s" % (float(s / s0 - 1), s))
    # the iso check tests invariance at s omega*: omega* = (kappa / s) omega_2 (r, 1), so that s omega* = kappa omega,
    # the torus's frequency in the scaled chart (as the lunar data: kappa = timeScale / scalar)
    gamma = GAMMA_DIR * abs(kappa * w2) / s0
    box = freq_box(kappa / s0)
    nrm = C.freqNormLo(box)
    nu = up3(F(1, 10 ** 6) * nrm * F(999, 1000)) * F(99, 100)
    # domain from the embedding (sup over the strip of the angle displacement and the actions)
    # LG00-T2: the cfgFull rounding budget is capped below by the precision (CertFixed PB cannot meet less than
    # ~2^-PB per packed product; 10^-(L+12) is 10^-30 at L = 18, finer than 2^-96)
    budgets = {"cfgFull": max(F(1, 10 ** (L + 12)), F(1, 2 ** (PB - 6))), "cfgLow": F(1, 10 ** 12)}
    eng = PK.PackedEngine(budgets)
    cfgFull = M.Cfg("cfgFull", cutFull, EXP_ORDER, EXP_HALV, None, eng)
    cfgLow = M.Cfg("cfgLow", cutLow, EXP_ORDER, EXP_HALV, None, eng)
    c = C.Cert()
    c.B, c.n = B, 2
    c.jet, c.jetOps, c.jetOps_toy = J, J["prog"], toy_ops(J["prog"])
    c.emb, c.wit, c.gramInv = emb, wit, gi
    c.expHalvings, c.expOrder = EXP_HALV, EXP_ORDER
    c.weight = M.Weight(rho, weight_for(rho, EXP_HALV, EXP_ORDER))
    c.piEnc = pi_enclosure(B)
    c.freqBox = box
    c.cfgFull, c.cfgLow = cfgFull, cfgLow
    c.DKc = C.dkCache(B, 2, c.emb, c.weight, c.piEnc)
    sqinfo = {}
    if ch.form == "sqrt":
        # the two square-root nodes sqrt(1 + x_j) (slot order j = 1, 2, as lg00_chart emits them): witnesses
        # W_j ~ sqrt(I_j / I_c,j) keyed by their slots, anchor 1, margin sup|W_j - 1| * 1.1; the reciprocal witnesses
        # Q_j ~ 1/W_j of the nodes' invs, in the order of the inv slots
        slots = [i for i, op in enumerate(J["prog"]) if op[0] == "sqrt"]
        invs = [i for i, op in enumerate(J["prog"]) if op[0] == "inv"]
        assert len(slots) == 2 and invs == [sl + 1 for sl in slots]
        Ws, Qs, sqinfo = SQ.sqrt_inv_witnesses(B, T, mask, float(rho), L + WIT_DIGITS, T.mant, ch.Ic)
        c.wit.invWit, c.wit.sqrtWit, margins = Qs, [], []
        for sl, Wp in zip(slots, Ws):
            ad = M.supBound(B, c.weight, M.model_add(B, c.weight, M.Model(0, Wp, B.ofInt(0)),
                                                      M.constModel(B, 2, F(-1), F(0), 0)))
            margins.append(up3(F(C.val(B, ad)) * F(11, 10)))
            c.wit.sqrtWit.append((sl, (Wp, F(1), margins[-1])))
        sqinfo.update(slots=slots, anchor="1", margins=[str(m) for m in margins])
        log("sqrt witnesses: slots %s, terms %s, inv witnesses %s terms, anchor 1, margins %s; x ranges %s"
            % (slots, sqinfo["W_terms"], sqinfo["Q_terms"], [float(m) for m in margins],
               [sqinfo["x1_range"], sqinfo["x2_range"]]))
    # provisional parameters (generous), measured, then tightened
    big = F(10) ** 12
    c.params = dict(tau=1, rho=rho, rhoInf=rho / 1000, M=big, sK=big, sB=big, sT=big, mu=mu, gbar=gamma,
                    som=F(2), nu=nu, gamma=gamma, s=s, err=F(1), E0=F(0), disp=big)
    # measure the embedding's room: iota and the action deviations with a provisional domain
    c.weightH = M.Weight(rho + F(1, 10), weight_for(rho + F(1, 10), EXP_HALV, EXP_ORDER))
    c.centre, c.radius = [F(0), F(0)], [big, big]
    info = {}
    C.checkEmbedding(B, c, info)
    iota = max(min(a, b) for a, b in info["iota"])
    act = info["action"]
    rhoH = up3(rho + mu + F(iota) * F(101, 100))
    c.weightH = M.Weight(rhoH, weight_for(rhoH, EXP_HALV, EXP_ORDER))
    zeros = [F(int(T.I0[j]), 1 << T.P) - ch.Ic[j] for j in range(2)]
    c.centre = [(zeros[j] / ch.ell).limit_denominator(10 ** 12) for j in range(2)]
    info = {}
    c.radius = [F(10) ** 6, F(10) ** 6]
    C.checkEmbedding(B, c, info)
    c.radius = [up3(F(info["action"][j][0]) * F(101, 100) + mu + F(1, 10 ** 12)) for j in range(2)]
    log("domain: rhoH %s, centre %s, radius %s, iota %.3e" % (float(rhoH), [float(x) for x in c.centre],
                                                            [float(x) for x in c.radius], float(iota)))
    rep = dict(form=ch.form, sqrt_witness=sqinfo,
               L=L, rho=str(rho), mu=str(mu), cutFull=cutFull, cutLow=cutLow, kcap=kcap, PB=PB, support=2 * nhalf + 1,
               char_keys=[list(k) for k in keys], jet_slots=len(J["prog"]),
               remainder=[str(x) for x in ch.remainder_bound(rhoH, c.centre, c.radius)])
    rb = ch.remainder_bound(rhoH, c.centre, c.radius)
    if ch.form == "taylor":
        log("Taylor remainder |h - h_K| <= %.3e on D (x_max %.4f)" % (float(rb[0]), float(rb[1])))
    else:
        log("sqrt form: the certified Hamiltonian is h~ itself (x_max %.4f on D)" % float(rb[1]))
    checks = {}

    def do(name, f):
        t = time.time()
        inf = {}
        ok = f(B, c, inf)
        checks[name] = dict(ok=ok, seconds=round(time.time() - t, 1), info=summ(inf))
        log(name, ok, "%.0fs" % (time.time() - t), json.dumps(summ(inf), default=str)[:500])
        return ok, inf

    _, hb = do("checkHamBounds", C.checkHamBounds)
    Mv = up3(max(F(x) for x in hb["bounds"]) * F(1001, 1000))
    _, em = do("checkEmbedding", C.checkEmbedding)
    sK = up3(max(F(x) for x in em["dkRows"]) * F(1001, 1000) + mu)
    # ONE cfgFull compose for invariance and energy (the bodies of sofx_check.checkInvariance / checkEnergy,
    # verbatim, on the same slot models; Slp.compose is deterministic, so this equals two separate calls)
    t = time.time()
    n, W, pe = 2, c.weight, c.piEnc
    d1 = [M.getD(c.jet["d1"], a) for a in range(n + n)]
    cinfo = {}
    ms = M.compose(B, n, c.jetOps, c.emb, c.wit, W, c.cfgFull, pe, d1 + [c.jet["v0"]], cinfo)
    log("cfgFull compose: %.0fs, %d products generated" % (time.time() - t, len(c.cfgFull.generated)))
    if ch.form == "sqrt":
        sw = [(sl, None if r is None else float(C.val(B, r)), {k: float(C.val(B, v)) for k, v in inf.items()})
              for sl, r, inf in cinfo.get("sqrtWit", [])]
        iw = [(sl, float(C.val(B, r))) for sl, r in cinfo.get("invWit", [])]
        rep["sqrt_compose"] = dict(sqrtWit=sw, invWit=iw)
        log("sqrt slot (radius, sups):", sw, " inv slot radius:", iw)
    DKm = C.dkModels(B, n, c.DKc)
    sups = []
    for a in range(n + n):
        x = C.msGet(ms[:n + n], C.swapNat(n, a), B)
        lhs = x if a < n else M.negM(B, x)
        m = M.addMixed(B, W, pe, lhs, M.negM(B, C.dkFreqModel(B, n, DKm, c.freqBox, c.params["s"], W, c.cfgFull,
                                                               pe, a)))
        sups.append(M.supBound(B, W, m))
    rows = [C.val(B, x) for x in sups]
    if os.environ.get("LG00_DIAG"):
        for a in range(n + n):
            x = C.msGet(ms[:n + n], C.swapNat(n, a), B)
            lhs = x if a < n else M.negM(B, x)
            m = M.addMixed(B, W, pe, lhs, M.negM(B, C.dkFreqModel(B, n, DKm, c.freqBox, c.params["s"], W,
                                                                   c.cfgFull, pe, a)))
            mag = lambda t: abs(float(B.val(t[1][0]))) + abs(float(B.val(t[1][1])))
            top = sorted(m.poly, key=lambda t: -mag(t))[:6]
            z = [t for t in m.poly if all(v == 0 for v in t[0])]
            log("DIAG row %d: deg %d, poly %.3e, rad %.3e; zero mode %s; top %s" % (
                a, m.deg, float(B.val(M.supNormUp(B, W, m.poly))), float(B.val(m.rad)),
                ["%.3e%+.3ei" % (float(B.val(cc[0])), float(B.val(cc[1]))) for _, cc in z],
                [(tuple(k), "%.2e" % mag((k, cc))) for k, cc in top]))
    e0m = M.toDeg(B, W, pe, 0, ms[-1])
    zc = C.zeroModeBall(B, n, e0m)[0]
    E0 = F(C.val(B, zc[0])).limit_denominator(10 ** 70)
    if os.environ.get("LG00_ESTAR"):            # LG00-T2: E0 = (kappa / ell) E*, E* = H11(Table 3) exactly
        x1, x2 = F(D.TABLE3["xi1"]), F(D.TABLE3["xi2"])
        y1, y2 = F(D.TABLE3["eta1"]), F(D.TABLE3["eta2"])
        Es = sum(cc * x1 ** a * x2 ** b * y1 ** e * y2 ** f for cc, (a, b, e, f) in D.coeffs())
        log("E0 := (kappa/ell) E*; the torus's energy is off by %.3e" % float(E0 - ch.kappa / ch.ell * Es))
        E0 = ch.kappa / ch.ell * Es
    dE = M.addMixed(B, W, pe, e0m, M.constModel(B, n, -E0, 0, 0))
    z = C.zeroModeBall(B, n, dE)
    elhs = B.upAdd(B.upAdd(A.normUp(B, z[0]), z[1]), dE.rad)
    err = up3(max(max(rows), C.val(B, elhs)) * F(1001, 1000))
    eB = B.ofRatDown(err)
    inv_ok = all(B.ble(x, eB) for x in sups)
    en_ok = dE.deg == 0 and B.ble(elhs, eB)
    checks["checkInvariance"] = dict(ok=inv_ok, info=dict(rows=[float(x) for x in rows], err=float(err),
                                                          margin=float(err - max(rows))))
    checks["checkEnergy"] = dict(ok=en_ok, info=dict(value=float(C.val(B, elhs)), err=float(err), E0=float(E0),
                                                     margin=float(err - C.val(B, elhs))))
    log("checkInvariance", inv_ok, checks["checkInvariance"]["info"])
    log("checkEnergy", en_ok, checks["checkEnergy"]["info"])
    c.params.update(M=Mv, sK=sK, err=err, E0=E0)
    _, gr = do("checkGram", C.checkGram)
    bG, dG = max(F(x) for x in gr["bRows"]), max(F(x) for x in gr["dRows"])
    sB = up3(bG / (1 - dG) * F(1001, 1000) + mu)              # gramBoundsOk: b + s d <= s, s = sB - mu
    c.params["sB"] = sB
    db = c._gram
    t = time.time()
    Tm = C.torsionModels(B, 2, c.jet, c.emb, c.wit, c.gramInv, db, c.freqBox, s, c.weight, c.cfgLow, c.piEnc, c.DKc)
    log("torsion models (cfgLow compose): %.0fs" % (time.time() - t))
    S, Cm = torsion_witness(B, Tm)
    c.torsInv = S
    tinfo = {}
    C.torsionAvgCheck(B, 2, Tm, S, big, tinfo)
    sT = up3(F(tinfo["b"]) / (1 - F(tinfo["deltaT"])) * F(1001, 1000) + mu)
    c.params["sT"] = sT
    tinfo = {}
    t_ok = C.torsionAvgCheck(B, 2, Tm, S, sT - mu, tinfo)
    checks["checkTorsion"] = dict(ok=t_ok, info=summ(tinfo))
    log("checkTorsion", t_ok, json.dumps(summ(tinfo), default=str)[:300])
    # the refined claim of route A (RefClaim): the disc pass's four sums (hamClaimOk) and the frame majorants
    # (checkFrameMajorants: column / row sums of DK, of N = Omega0 L G^-1 (torsion's [4,0] stage at cfgLow) and of
    # the torsion block), each from the models' strip-weighted sup bounds, which dominate the kernel's corner sums
    # (expUb(sigma.k) <= w^|k|_1); x 1.001, three digits up
    q = [F(x) for x in hb["bounds"]]
    sup = lambda m: F(C.val(B, M.supBound(B, W, m)))
    Lm = C.dkModels(B, 2, c.DKc)
    eps = C.gramInvRadius(B, db)
    Gi = C.buildMat(2, 2, lambda k, j: M.Model(0, C.gramInvPoly(c.gramInv, k, j), eps))
    Nm = C.modelMatOmega(B, 2, 2, C.modelMatMul(B, W, c.cfgLow, pe, (4, 0), 4, 2, 2, Lm, Gi))
    frames = dict(bL=max(sum(sup(Lm[r][j]) for r in range(4)) for j in range(2)),
                  bN=max(sum(sup(Nm[r][j]) for j in range(2)) for r in range(4)),
                  bNt=max(sum(sup(Nm[r][j]) for r in range(4)) for j in range(2)),
                  bT=max(sum(sup(Tm[i][j]) for j in range(2)) for i in range(2)))
    claim = dict(dh=q[0], dx=q[2], d2x=q[3], d2h=q[4], **frames)
    rep["claim_measured"] = {k: float(v) for k, v in claim.items()}
    rep["claim"] = {k: str(up3(v * F(1001, 1000))) for k, v in claim.items()}
    log("refined claim:", {k: "%.4g" % float(v) for k, v in claim.items()})
    c.params["disp"] = up3(SH.min_disp(c.params))
    # final pass of the cheap parameter-dependent checks with the final parameters
    for name, f in (("checkStatic", C.checkStatic), ("checkHamBounds", C.checkHamBounds),
                    ("checkEmbedding", C.checkEmbedding), ("checkGram", C.checkGram)):
        do(name, f)
    ok, si = SH.sharp_test(c.params)
    checks["sharpTest"] = dict(ok=ok, info={k: float(v) for k, v in si.items()})
    log("sharpTest", ok, {k: "%.3e" % float(v) for k, v in si.items()})
    rep["params"] = {k: str(v) for k, v in c.params.items()}
    rep["checks"] = checks
    rep["passes"] = all(v["ok"] for v in checks.values())
    rep["seconds"] = round(time.time() - t0)
    rep["log10_threshold"] = math.log10(float(si["threshold"]))
    rep["log10_err"] = math.log10(float(err))
    LAST.update(c=c, J=J, Tm=Tm, ms=ms, claim=claim, frames=dict(L=Lm, N=Nm, eps=eps), rep=rep, T=T, mask=mask)
    with open(out, "w") as fh:
        json.dump(rep, fh, indent=1, default=str)
    log("PASSES" if rep["passes"] else "FAILS", "report", out)
    return rep


def summ(info):
    o = {}
    for k, v in info.items():
        if k in ("G", "compose"):
            continue
        if isinstance(v, F):
            o[k] = float(v)
        elif isinstance(v, (list, tuple)):
            o[k] = [float(x) if isinstance(x, F) else (summ({"x": x})["x"] if isinstance(x, (list, tuple, dict))
                                                        else x) for x in v]
        elif isinstance(v, dict):
            o[k] = summ(v)
        else:
            o[k] = v
    return o


if __name__ == "__main__":
    pkl, L = sys.argv[1], int(sys.argv[2])
    rho = F(sys.argv[3]) if len(sys.argv) > 3 else F(58, 10000)
    mu = F(sys.argv[4]) if len(sys.argv) > 4 else F(1, 10 ** 5)
    cutFull = int(sys.argv[5]) if len(sys.argv) > 5 else 60
    cutLow = int(sys.argv[6]) if len(sys.argv) > 6 else 30
    kcap = int(sys.argv[7]) if len(sys.argv) > 7 else None
    form = pickle.load(open(pkl, "rb")).get("form", "taylor")
    out = os.environ.get("LG00_OUT") or os.path.join(
        HERE, "results", ("lg00_dryrun_sqrt_L%d.json" if form == "sqrt" else "lg00_dryrun_L%d.json") % L)
    run(pkl, L, rho, mu, cutFull, cutLow, out, kcap)
