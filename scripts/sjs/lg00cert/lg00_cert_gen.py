#!/usr/bin/env python3
"""LG00-CERT: the certificate generator (untrusted tooling).

Phase 1 (this file's `generate`): run the LG00 dry run (lg00_gen.run: the SO mirror plus lg00_sqrtmirror) with
recording hooks, and emit the certificate data as Lean modules (lg00_emit_data, lg00_emit_jet):
  * every composition step of the two chains (cfgFull, cfgLow): the slot pair (model, cached norm) of the live slots
    and the metadata (len, nExp, nInv, cache) after each step;
  * every genuine polynomial product: its full key, operands, output and advice;
  * the final mirror objects (lg00_gen.LAST).
The recorded state is pickled for the later phases (ledger, segment plan, theorem modules).
Usage: python3 -I lg00_cert_gen.py PKL L RHO MU CUTFULL CUTLOW KCAP OUTDIR
"""
import os, sys, json, time, pickle
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts", "sjs", "lg00"))
import lg00_gen as G            # noqa: E402  (installs the sqrt mirror; LG00_PB / LG00_WD from the environment)
import sofx_model as M          # noqa: E402
import sofx_check as C          # noqa: E402
import adv_jet                  # noqa: E402
import lg00_lean as LL          # noqa: E402
import lg00_emit_data as ED     # noqa: E402
import lg00_prune as PR         # noqa: E402

REC = {"live": {}, "pairs": {}, "metas": {}, "prods": {}, "calls": {}, "stage": {}}
_orig_step = M.composeStep
_orig_pp = M.polyProduct
CNT = [0]
import sofx_arith as A          # noqa: E402


def _wrap(cls):
    """count every backend call (SO-CSPLIT's work proxy: kernel time and memory grow with it)."""
    for nm in ("ofInt", "ofRatUp", "ofRatDown", "add", "neg", "mul", "abs", "addErr", "mulErr", "upAdd", "upMul",
               "ble", "blt", "beq"):
        f = getattr(cls, nm)

        def g(self, *a, _f=f):
            CNT[0] += 1
            return _f(self, *a)
        setattr(cls, nm, g)


_wrap(A.FixedB)


def _step(B, n, K, wit, W, cfg, pe, st, op):
    name = cfg.root().name
    c0 = CNT[0]
    r = _orig_step(B, n, K, wit, W, cfg, pe, st, op)
    if r is not None and name in REC["live"]:
        i = len(st.slots) - 1
        REC["calls"][name][i] = CNT[0] - c0
        if i in REC["live"][name]:
            REC["pairs"][name][i] = st.slots[i]
        REC["metas"][name].append((len(st.slots), st.nExp, st.nInv, st.cache))
    return r


def _pp(B, W, cfg, key, a, b):
    out = _orig_pp(B, W, cfg, key, a, b)
    if not (M.isConst(a) or M.isConst(b)):
        root = cfg.root()
        fk = tuple(cfg.full_key(key))
        REC["prods"].setdefault(root.name, {})[fk] = (a, b, out)
    return out


_orig_mm = M.model_mul


def _mm(B, W, cfg, key, a, b):
    """record the stage products (Gram [3,..], torsion [4,..]: five-entry keys): operands and result."""
    r = _orig_mm(B, W, cfg, key, a, b)
    fk = cfg.full_key(key)
    if fk is not None and len(fk) == 5 and fk[0] in (3, 4):
        REC["stage"].setdefault(cfg.root().name, {})[tuple(fk)] = (a, b, r)
    return r


M.composeStep = _step
M.polyProduct = _pp
M.model_mul = _mm


def prepare_live(pkl):
    T = G.TorusData(pkl)
    J = adv_jet.jet(2, T.chart.hamexpr())
    prog = [tuple(o) if o[0] != "char" else ("char", tuple(o[1])) for o in J["prog"]]
    for which in ("cfgFull", "cfgLow"):
        REC["live"][which] = PR.live_set(prog, PR.wanted_of(J, which))
        REC["pairs"][which] = {}
        REC["calls"][which] = {}
        REC["metas"][which] = [(0, 0, 0, [])]
    return J, prog


def generate(pkl, L, rho, mu, cutFull, cutLow, kcap, outdir):
    os.makedirs(outdir, exist_ok=True)
    t0 = time.time()
    J, prog = prepare_live(pkl)
    rep = G.run(pkl, L, F(rho), F(mu), cutFull, cutLow, os.path.join(outdir, "dryrun.json"), kcap)
    S = dict(G.LAST)
    S.update(J=J, prog=prog, live=REC["live"], pairs=REC["pairs"], metas=REC["metas"], prods=REC["prods"],
             calls=REC["calls"], stage=REC["stage"],
             advice={nm: list(cfg.generated) for nm, cfg in (("cfgFull", S["c"].cfgFull),
                                                               ("cfgLow", S["c"].cfgLow))},
             args=dict(pkl=pkl, L=L, rho=str(rho), mu=str(mu), cutFull=cutFull, cutLow=cutLow, kcap=kcap,
                       PB=G.PB, WD=G.WIT_DIGITS))
    for k in ("T",):
        S.pop(k, None)
    for nm in ("cfgFull", "cfgLow"):          # the engines hold numpy state; the advice is in S["advice"]
        S["c"].__dict__[nm].engine = None
    with open(os.path.join(outdir, "state.pkl"), "wb") as f:
        pickle.dump(S, f, protocol=4)
    print("generate: %.0fs; passes %s; err %s; claim %s" % (time.time() - t0, rep["passes"], rep["params"]["err"],
                                                             rep.get("claim")))
    return S


if __name__ == "__main__":
    a = sys.argv
    generate(a[1], int(a[2]), a[3], a[4], int(a[5]), int(a[6]), None if a[7] == "none" else int(a[7]), a[8])
