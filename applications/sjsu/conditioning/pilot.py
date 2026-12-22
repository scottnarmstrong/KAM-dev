#!/usr/bin/env python3
"""Driver for the floating-point tangent-flow pilot (`sjsu_tangent.cpp`).

Everything here is a binary64 experiment. Nothing is validated arithmetic and nothing is a Lean claim.

The planar centre is the Poincare reading of Sansottera-Locatelli-Giorgilli Table 1 used by
`applications/sjsu/validated/SJSUFull/Analysis/Table.lean`: Kepler elements with
mu_i = kappa (1 + c_i), kappa = 4 pi^2, positions q_i relative to the Sun, Kepler velocity w_i,
barycentric velocity b_i = w_i / (1 + c_i), Sun-relative velocity v_i = b_i + sum_j c_j b_j.

State order everywhere: (q_J, q_S, q_U, v_J, v_S, v_U), each with `dim` Cartesian components.
"""
import os
import subprocess

import mpmath as mp
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, 'sjsu_tangent.cpp')

MASS_RECIPROCALS = ('1047.355', '3498.5', '22902.98')
TABLE1 = {
    'a': ('5.20463727204700266', '9.54108529142232165', '19.2231635458410572'),
    'M': ('3.04525729444853654', '5.32199311882584869', '0.19431922829271914'),
    'e': ('0.04785365972484999', '0.05460848595674678', '0.04858667407651962'),
    'omega': ('0.24927354029554571', '1.61225062288036902', '2.99374344439246487'),
}


def planar_center(dps=50):
    """Return kappa, c (3,), q (3,2), w (3,2) as floats, computed with `dps` digits."""
    mp.mp.dps = dps
    kappa = 4 * mp.pi ** 2
    c = [1 / mp.mpf(s) for s in MASS_RECIPROCALS]
    q, w = [], []
    for i in range(3):
        a, e, M, om = (mp.mpf(TABLE1[k][i]) for k in ('a', 'e', 'M', 'omega'))
        E = mp.findroot(lambda x: x - e * mp.sin(x) - M, M)
        yf = mp.sqrt(1 - e * e)
        rate = mp.sqrt(kappa * (1 + c[i]) / a ** 3) / (1 - e * mp.cos(E))
        x, y = a * (mp.cos(E) - e), a * yf * mp.sin(E)
        vx, vy = -a * mp.sin(E) * rate, a * yf * mp.cos(E) * rate
        co, so = mp.cos(om), mp.sin(om)
        q.append([co * x - so * y, so * x + co * y])
        w.append([co * vx - so * vy, so * vx + co * vy])
    f = lambda m: np.array([[float(t) for t in row] for row in m])
    return float(kappa), np.array([float(t) for t in c]), f(q), f(w)


def mats(c, dim):
    """Lambda (physical = Lambda @ (q, w)), its inverse, and Omega for the weights beta_i / kappa."""
    c = np.asarray(c, dtype=float)
    sigma = c / (1 + c)
    L = np.diag(1 / (1 + c)) + np.outer(np.ones(3), sigma)
    I = np.eye(dim)
    half = 3 * dim
    Lam = np.zeros((2 * half, 2 * half))
    Lam[:half, :half] = np.eye(half)
    Lam[half:, half:] = np.kron(L, I)
    return Lam, L, sigma


def physical_state(c, q, w):
    _, L, _ = mats(c, q.shape[1])
    return q.copy(), L @ w


def kepler_velocity(c, v):
    _, L, _ = mats(c, v.shape[1])
    return np.linalg.solve(L, v)


def initial_columns(kappa, c, dim, F0_phys, dps=60):
    """Tangent block [F_w(0) | W(0)] in (q, w) coordinates, with W(0) = Omega^{-T} F_w(0)^{-T}.

    The inverse is taken in multiprecision because F0 may have condition number 1e10 or more."""
    mp.mp.dps = dps
    half = 3 * dim
    K = 2 * half
    cm = [mp.mpf(float(x)) for x in c]
    sig = [x / (1 + x) for x in cm]
    L = mp.matrix(3, 3)
    for i in range(3):
        for j in range(3):
            L[i, j] = (1 / (1 + cm[i]) if i == j else 0) + sig[j]
    Linv = L ** -1
    Lam_inv = mp.eye(K)
    for i in range(3):
        for j in range(3):
            for d in range(dim):
                Lam_inv[half + i * dim + d, half + j * dim + d] = Linv[i, j]
    F0 = mp.matrix(K, K)
    for r in range(K):
        for col in range(K):
            F0[r, col] = mp.mpf(float(F0_phys[r, col]))
    Fw = Lam_inv * F0
    Om = mp.matrix(K, K)
    kap = mp.mpf(float(kappa))
    for pl in range(3):
        for d in range(dim):
            a = pl * dim + d
            Om[a, half + a] = kap * sig[pl]
            Om[half + a, a] = -kap * sig[pl]
    W0 = ((Fw ** -1) * (Om ** -1)).T
    out = np.zeros((K, 2 * K))
    for r in range(K):
        for col in range(K):
            out[r, col] = float(Fw[r, col])
            out[r, K + col] = float(W0[r, col])
    return out


def build(dim, workdir):
    exe = os.path.join(workdir, 'sjsu_tangent%d' % dim)
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(SRC):
        extra = os.environ.get('SJSU_CXXFLAGS', '').split()       # e.g. -ffp-contract=off for rounding tests
        subprocess.check_call([os.environ.get('CXX', 'clang++'), '-O3', '-mcpu=native', '-std=c++17',
                               '-DDIM=%d' % dim] + extra + ['-o', exe, SRC])
    return exe


def write_input(path, dim, scheme, h, nblocks, spb, sample_every, kappa, c, q, w, cols=None):
    hx = lambda x: float(x).hex()
    with open(path, 'w') as f:
        f.write('dim %d\nscheme %d\nh %s\nkappa %s\n' % (dim, scheme, hx(h), hx(kappa)))
        f.write('nblocks %d\nsteps_per_block %d\nsample_every %d\n' % (nblocks, spb, sample_every))
        f.write('c ' + ' '.join(hx(x) for x in c) + '\n')
        f.write('q ' + ' '.join(hx(x) for x in np.asarray(q).ravel()) + '\n')
        f.write('w ' + ' '.join(hx(x) for x in np.asarray(w).ravel()) + '\n')
        if cols is None:
            f.write('ncol 0\n')
        else:
            f.write('ncol %d\nT ' % cols.shape[1] + ' '.join(hx(x) for x in cols.ravel()) + '\n')


def launch(exe, inp, prefix):
    return subprocess.Popen([exe, inp, prefix])


def read_summary(prefix):
    out = {'planet': [], 'Fmax': [], 'Gmax': [], 'Fend': [], 'Gend': []}
    with open(prefix + '.summary.txt') as f:
        for line in f:
            p = line.split()
            if p[0] in ('Fmax', 'Gmax', 'Fend', 'Gend'):
                out[p[0]].append([float(x) for x in p[1:]])
            elif p[0] == 'planet':
                out['planet'].append([float(x) for x in p[2:]])
            elif p[0] in ('Frowmax', 'Growmax', 'pairs'):
                out[p[0]] = np.array([float(x) for x in p[1:]])
            else:
                out[p[0]] = float(p[1])
    for k in ('planet', 'Fmax', 'Gmax', 'Fend', 'Gend'):
        out[k] = np.array(out[k])
    return out


def read_blocks(prefix):
    """Columns: t, then per planet (amin, amax, emin, emax), rmin x3, dmin x3, B, C, dE, dL, defect."""
    return np.loadtxt(prefix + '.blocks.txt', ndmin=2)


def read_samples(prefix, K):
    a = np.fromfile(prefix + '.samples.bin', dtype=np.float64).reshape(-1, 2, K, K)
    return a[:, 0], a[:, 1]


def read_states(prefix, dim):
    half = 3 * dim
    a = np.fromfile(prefix + '.states.bin', dtype=np.float64).reshape(-1, 1 + 2 * half)
    return a[:, 0], a[:, 1:1 + half].reshape(-1, 3, dim), a[:, 1 + half:].reshape(-1, 3, dim)


def run(workdir, tag, dim, scheme, h, nblocks, spb, kappa, c, q, w, F0_phys=None, sample_every=1,
        wait=True):
    exe = build(dim, workdir)
    inp = os.path.join(workdir, tag + '.in')
    prefix = os.path.join(workdir, tag)
    cols = None if F0_phys is None else initial_columns(kappa, c, dim, F0_phys)
    write_input(inp, dim, scheme, h, nblocks, spb, sample_every, kappa, c, q, w, cols)
    proc = launch(exe, inp, prefix)
    if wait:
        if proc.wait() != 0:
            raise RuntimeError('pilot failed: ' + tag)
        return prefix
    return proc, prefix


# ---------------------------------------------------------------- frame fitting
def rownorm(M):
    return np.abs(M).sum(axis=-1).max(axis=-1)


def rescale(Fmax, Growmax):
    """Optimal column scaling for fixed column directions.

    With F' = F diag(d) and G' = diag(1/d) G, C' = max_i Growmax_i / d_i and B' is increasing in
    every d_i, so d_i = Growmax_i is optimal up to a common factor. Entrywise maxima over all
    steps give an upper bound for B'. Returns d (normalised so the bound on B' is 1), and the
    product bound B' C'."""
    d = np.array(Growmax, dtype=float)
    Bb = (np.asarray(Fmax) * d[None, :]).sum(axis=1).max()
    return d / Bb, Bb


def fit_frame(Fs, Gs, reg=1e-3, rounds=3):
    """The note's recipe, expressed relative to the frame that produced the samples.

    Fs[s] = F(t_s), Gs[s] = F(t_s)^{-1}. Returns M with new frame F0' = F0 M, together with the
    sampled B and C of the new frame (B normalised to 1)."""
    K = Fs.shape[-1]
    M = np.eye(K)
    Minv = np.eye(K)
    for _ in range(rounds):
        Y = (Fs @ M).reshape(-1, K)
        _, sv, Vt = np.linalg.svd(Y, full_matrices=False)
        Wt = Vt.T / (sv + reg * sv.max())
        M = M @ Wt
        Minv = np.linalg.inv(Wt) @ Minv
        G2 = Minv @ Gs
        d = np.abs(G2).sum(axis=2).max(axis=0)          # per-row maximum over the samples
        M = M * d[None, :]
        Minv = Minv / d[:, None]
    F2 = Fs @ M
    B = rownorm(F2).max()
    M = M / B
    Minv = Minv * B
    return M, Minv, rownorm(Fs @ M).max(), rownorm(Minv @ Gs).max()
