#!/usr/bin/env python3
"""LG00-CERT: plan and emit both composition chains from a generator state (untrusted tooling).
Usage: python3 -I lg00_emit_chains.py STATE.pkl BUDGET [ROOT]   (prints the plan statistics; writes plans.json)"""
import os, sys, json, pickle

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts", "sjs", "lg00"))
import lg00_gen                  # noqa: E402,F401  (the mirror on the path, for unpickling)
import lg00_chain as CHN         # noqa: E402
import lg00_emit_chain as EC     # noqa: E402
import lg00_lean as LL           # noqa: E402
import lg00_prune as PR          # noqa: E402

if __name__ == "__main__":
    S = pickle.load(open(sys.argv[1], "rb"))
    budget = int(sys.argv[2])
    root = sys.argv[3] if len(sys.argv) > 3 else LL.PKG
    plans = {}
    for name in ("cfgFull", "cfgLow"):
        wanted = PR.wanted_of(S["J"], name)
        P = CHN.plan(S, name, wanted, budget)
        print(name, P["stats"])
        EC.emit(S, P, root)
        plans[name] = dict(stats=P["stats"], segs=P["segs"], ledger=P["ledger"],
                           kind={str(k): v for k, v in P["kind"].items()})
    json.dump(plans, open(os.path.join(os.path.dirname(sys.argv[1]), "plans.json"), "w"))
