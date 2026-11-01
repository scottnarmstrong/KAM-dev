#!/usr/bin/env python3
"""LG00-CERT: workload census of the LG00 certificate's kernel check (untrusted design tooling).

Runs the LG00 dry run (lg00_gen.run, the SO mirror plus lg00_sqrtmirror) with the counters of SO's census
(scripts/spin_orbit/csplit_census.py): every call of a FixedB method is one backend call (SO-CSPLIT-GATE calibrates
0.13 ms and 15 KB of kernel work per call), and every genuine polynomial product is recorded with its operand sizes,
its output size and its packed shards (per non-empty real part: ceil(|a| / blockLen) + ceil(|b| / blockLen) - 1,
`PackedAdvice.spCount`) and decode target slots (`prodLen`).

Output (JSON): per phase the backend calls (a phase ends at each log line of lg00_gen), per compose slot of the
cfgFull and cfgLow programs the op, the calls outside packed products and the products, and the product list.
Usage: python3 -I lg00_census.py PKL L RHO MU CUTFULL CUTLOW KCAP OUT.json
"""
import os, sys, json, time
from collections import Counter
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "scripts", "sjs", "lg00"))
import lg00_gen as G           # noqa: E402  (installs the sqrt mirror)
import sofx_arith as A         # noqa: E402
import sofx_model as M         # noqa: E402
import sofx_packed as PK       # noqa: E402

CNT = Counter()


def _wrap(cls):
    for name in ("ofInt", "ofRatUp", "ofRatDown", "add", "neg", "mul", "abs", "addErr", "mulErr", "upAdd",
                 "upMul", "ble", "blt", "beq"):
        f = getattr(cls, name)

        def g(self, *a, _f=f, _n=name):
            CNT["ops"] += 1
            return _f(self, *a)
        setattr(cls, name, g)


_wrap(A.FixedB)

PRODS = []
CUR = {"cfg": None, "slot": None}
_orig_pp = M.polyProduct


def _shards(adv, a, b):
    """shards and decode targets of the non-empty real parts (an empty part costs nothing: packedRealProduct
    returns ([], 0) before any check, and its advice is a placeholder)"""
    if adv is None or adv[0] != "packed":
        return 0, 0
    ar, ai = any(c[0] != 0 for _, c in a), any(c[1] != 0 for _, c in a)
    br, bi = any(c[0] != 0 for _, c in b), any(c[1] != 0 for _, c in b)
    live = (ar and br, ai and bi, ar and bi, ai and br)        # rr, ii, ri, ir
    sh = tg = 0
    for part, on in zip(adv[2:6], live):
        if part is None or not on:
            continue
        try:
            L = PK.blockLen(part)
            na, nb = PK.denseLen(part.la), PK.denseLen(part.lb)
            sh += (na + L - 1) // L + (nb + L - 1) // L - 1
            tg += PK.prodLen(part)
        except Exception:
            pass
    return sh, tg


def _pp(B, W, cfg, key, a, b):
    c0 = CNT["ops"]
    out = _orig_pp(B, W, cfg, key, a, b)
    if not (M.isConst(a) or M.isConst(b)):
        root = cfg.root()
        fk = cfg.full_key(key)
        adv = next((v for k, v in reversed(root.generated) if k == fk), None)
        sh, tg = _shards(adv, a, b)
        PRODS.append(dict(cfg=root.name, key=list(fk) if fk else None, slot=CUR["slot"], a=len(a), b=len(b),
                          out=len(out[0]) if out else None, route=adv[0] if adv else "?", shards=sh, targets=tg,
                          calls=CNT["ops"] - c0))
    return out


M.polyProduct = _pp

SLOTS = {}
_orig_step = M.composeStep          # the sqrt-aware step installed by lg00_sqrtmirror


def _step(B, n, K, wit, W, cfg, pe, st, op):
    name = cfg.root().name
    i = len(st.slots)
    CUR["slot"] = (name, i)
    c0, p0 = CNT["ops"], len(PRODS)
    r = _orig_step(B, n, K, wit, W, cfg, pe, st, op)
    SLOTS.setdefault(name, []).append((i, op[0], CNT["ops"] - c0, len(PRODS) - p0,
                                       len(st.slots[-1][0].poly) if r is not None else None))
    CUR["slot"] = None
    return r


M.composeStep = _step

PHASES = []
_orig_log = G.log
_last = [0, time.time()]


def _log(*a):
    PHASES.append(dict(line=" ".join(str(x) for x in a)[:160], calls=CNT["ops"] - _last[0],
                       seconds=round(time.time() - _last[1], 1)))
    _last[0], _last[1] = CNT["ops"], time.time()
    _orig_log(*a)


G.log = _log


def main():
    pkl, L = sys.argv[1], int(sys.argv[2])
    rho, mu = F(sys.argv[3]), F(sys.argv[4])
    cutFull, cutLow = int(sys.argv[5]), int(sys.argv[6])
    kcap = int(sys.argv[7]) if sys.argv[7] != "none" else None
    out = sys.argv[8]
    rep = G.run(pkl, L, rho, mu, cutFull, cutLow, out + ".dryrun.json", kcap)
    json.dump(dict(phases=PHASES, slots=SLOTS, products=PRODS, total_calls=CNT["ops"],
                   err=str(rep["params"]["err"]), passes=rep["passes"]), open(out, "w"))
    tot_sh = sum(p["shards"] for p in PRODS)
    print("census: %d calls, %d products (%d shards, %d targets), phases %d" % (
        CNT["ops"], len(PRODS), tot_sh, sum(p["targets"] for p in PRODS), len(PHASES)))


if __name__ == "__main__":
    main()
