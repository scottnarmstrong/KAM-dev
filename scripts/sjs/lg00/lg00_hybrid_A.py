#!/usr/bin/env python3
"""LG00-T2: the hybrid restart's constant A = e1/e^2 on LG00's T' (untrusted design tooling, an estimate).

For each L: truncate the exact-energy torus (lg00_estar output, frequency lam* omega) to the generator's kept set at
L digits (lg00_gen.TorusData.kept, rho = 29/5000), measure the invariance residual e (sup over the N x N grid of the
four components, lg00_hptorus units), take one multiprecision Newton step (lg00_hptorus.step: fixed frequency, the
double-precision frame) and measure the new residual e1.  A_hp = e1/e^2.  The certificate's err is s * e (s from the
L = 20 row and the dry run's err), so A_cert = A_hp / s and the hybrid's admissible error is sqrt(e*/A_cert).
Usage: python3 -I lg00_hybrid_A.py TORUS.pkl L [L ...]
"""
import os, sys, time, copy, pickle
import numpy as np
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lg00_hptorus as HP       # noqa: E402
import lg00_chart as CH         # noqa: E402
import lg00_gen as G            # noqa: E402

RHO = 29 / 5000


def resid(T):
    E, _, _ = T.residual()
    return max(float(np.abs(HP.flt(e)).max()) for e in E)


def main():
    pkl, Ls = sys.argv[1], [int(x) for x in sys.argv[2:]]
    d = np.load(os.path.join(HERE, "results", "lg00_torus_N128.npz"))
    chart = CH.default_chart(d["I0"], form="sqrt")
    npz = os.path.join(HERE, "results", "lg00_torus_N128.npz")
    st = pickle.load(open(pkl, "rb"))
    lam = mp.mpf(st["lam"]) if st.get("lam") else mp.mpf(1)
    TD = G.TorusData(pkl)
    for L in Ls:
        t = time.time()
        T = HP.HPTorus(st["N"], chart, npz, pkl)
        om = [x * lam for x in T.om_mp]
        T.om_mp, T.om_f, T.om_fx = om, np.array([float(x) for x in om]), [HP.fx(x) for x in om]
        mask, _ = TD.kept(RHO, L)
        for j in range(2):
            for X in (T.U[j], T.V[j]):
                for part in (0, 1):
                    X[part] = np.where(mask, X[part], 0).astype(object)
        e = resid(T)
        T.step(log=lambda *a: None)
        e1 = resid(T)
        print("L %d: kept %d, e %.3e, e1 %.3e, A_hp = e1/e^2 = %.3e, e1/e = %.3e (%.0f s)" % (
            L, int(mask.sum()), e, e1, e1 / e ** 2, e1 / e, time.time() - t), flush=True)


if __name__ == "__main__":
    main()
