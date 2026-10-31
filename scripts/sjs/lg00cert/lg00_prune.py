#!/usr/bin/env python3
"""LG00-CERT: the live set of a composition chain and the pruned census (untrusted design tooling).

live = the backward closure (opDeps: add/mul read both operands, exp/inv/sqrt one) of the wanted slots and of every
fallible op (char, exp, inv, sqrt: the shadow run always computes them, so their operands must be live), as
`SegSpec.liveEff` / `segPrefixOk` require.  Wanted: cfgFull `v0 :: d1` (energy, invariance), cfgLow `d1 ++ d2`
(`torsionSlots`).
"""
import json, sys


def deps(op):
    return list(op[1:3]) if op[0] in ("add", "mul") else ([op[1]] if op[0] in ("exp", "inv", "sqrt") else [])


def live_set(prog, wanted):
    live = set(wanted) | {i for i, op in enumerate(prog) if op[0] in ("char", "exp", "inv", "sqrt")}
    for i in range(len(prog) - 1, -1, -1):
        if i in live:
            live.update(deps(prog[i]))
    return live


def wanted_of(J, which):
    d1 = [J["d1"][a] for a in range(4)]
    if which == "cfgFull":
        return [J["v0"]] + d1
    return d1 + [J["d2"][q // 4][q % 4] for q in range(16)]


if __name__ == "__main__":
    import os
    HERE = os.path.dirname(os.path.abspath(__file__))
    sys.path.insert(0, os.path.join(HERE, "..", "lg00"))
    import lg00_gen  # noqa: F401  (installs the sqrt mirror)
    import adv_jet, pickle, lg00_chart as CH
    from fractions import Fraction as F
    c = json.load(open(sys.argv[1]))
    d = pickle.load(open(sys.argv[2], "rb"))
    ch = CH.Chart(F(d["kappa"]), F(d["ell"]), [F(x) for x in d["s"]], d["K"], form=d.get("form", "taylor"))
    J = adv_jet.jet(2, ch.hamexpr())
    prog = [tuple(o) for o in J["prog"]]
    prods = c["products"]
    for which in ("cfgFull", "cfgLow"):
        live = live_set(prog, wanted_of(J, which))
        sl = c["slots"][which]
        calls = sum(s[2] for s in sl if s[0] in live)
        allc = sum(s[2] for s in sl)
        pl = [p for p in prods if p["cfg"] == which and p["slot"] and p["slot"][1] in live]
        pa = [p for p in prods if p["cfg"] == which and p["slot"]]
        print("%s: live %d / %d slots; calls %d / %d; slot products %d / %d (shards %d / %d, targets %d / %d)" % (
            which, len(live), len(prog), calls, allc, len(pl), len(pa), sum(p["shards"] for p in pl),
            sum(p["shards"] for p in pa), sum(p["targets"] for p in pl), sum(p["targets"] for p in pa)))
