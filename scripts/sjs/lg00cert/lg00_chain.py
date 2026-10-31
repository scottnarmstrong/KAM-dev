#!/usr/bin/env python3
"""LG00-CERT: segment plan, ledger and checkpoint (`ComposeCkpt`) of a composition chain (untrusted tooling).

From a generator state (lg00_cert_gen.py): the program, the live set of the chain, the recorded slot pairs and
metadata, and the genuine products.  The plan (SO-CSPLIT M1, M3):
  * one-op segments for the heavy fallible or product operations, proved from memoized parts: a genuine (packed)
    product at a live slot ("P"), a character operation that misses the cache ("X": its witness is certified),
    `sqrt` ("Q") and `inv` ("I");
  * regular segments ("R") of consecutive operations, cut when the estimated work of their live operations
    (terms read and written) exceeds `budget` or at `maxops` operations; dead infallible operations cost nothing
    (shadow placeholders).
Imports are the earlier slots read by live or fallible operations; exports are the slots read by later segments
and the wanted slots; the ledger holds the exported pairs.
"""
FALLIBLE = ("char", "exp", "inv", "sqrt")


def deps(op):
    return list(op[1:3]) if op[0] in ("add", "mul") else ([op[1]] if op[0] in ("exp", "inv", "sqrt") else [])


def nterms(pair):
    return len(pair[0].poly) if pair is not None else 0


def plan(S, name, wanted, budget=30000, maxops=150):
    prog, live, pairs, metas = S["prog"], S["live"][name], S["pairs"][name], S["metas"][name]
    prods = S["prods"].get(name, {})
    n = len(prog)
    kind = {}
    own = {tuple(k) for k, _ in S["c"].wit.charWit}
    for i, op in enumerate(prog):
        if op[0] == "mul" and i in live and (0, i) in prods:
            kind[i] = "P"
        elif op[0] == "char" and any(tuple(e[0]) in own for e in
                                     metas[i + 1][3][:len(metas[i + 1][3]) - len(metas[i][3])]):
            kind[i] = "X"                         # a witness certified here (reflections are cheap shifts)
        elif op[0] == "sqrt":
            kind[i] = "Q"
        elif op[0] == "inv":
            kind[i] = "I"

    calls = S.get("calls", {}).get(name)

    def cost(i):
        """the backend calls of the slot (SO-CSPLIT's work proxy; recorded by the generator), or a terms proxy."""
        if i not in live and prog[i][0] not in FALLIBLE:
            return 0
        if calls is not None:
            return 200 + calls.get(i, 0)
        return 50 + nterms(pairs.get(i)) + sum(nterms(pairs.get(a)) for a in deps(prog[i]))
    segs = []
    start, acc = 0, 0
    for i in range(n):
        if i in kind:
            if start < i:
                segs.append(dict(start=start, stop=i, kind="R"))
            segs.append(dict(start=i, stop=i + 1, kind=kind[i]))
            start, acc = i + 1, 0
            continue
        acc += cost(i)
        # a cut also at `maxops` operations: the segment check reads each operation from the segment's list
        # (Kernel/SegFast.lean), a walk of up to `maxops` steps
        if acc > budget or i + 1 - start >= maxops:
            segs.append(dict(start=start, stop=i + 1, kind="R"))
            start, acc = i + 1, 0
    if start < n:
        segs.append(dict(start=start, stop=n, kind="R"))
    # imports, exports
    needed = {}                                   # slot -> first later segment reading it
    for j, s in enumerate(segs):
        imps = set()
        for i in range(s["start"], s["stop"]):
            if i in live or prog[i][0] in FALLIBLE:
                for a in deps(prog[i]):
                    if a < s["start"]:
                        imps.add(a)
        s["imports"] = sorted(imps)
        s["live"] = [i for i in range(s["start"], s["stop"]) if i in live]
        for a in imps:
            needed.setdefault(a, j)
    want = set(wanted)
    for j, s in enumerate(segs):
        s["exports"] = sorted(e for e in range(s["start"], s["stop"]) if e in needed or e in want)
    ledger = sorted(set(needed) | want)
    for e in ledger:
        assert e in pairs, "ledger slot %d has no recorded pair" % e
    bounds = [s["start"] for s in segs] + [n]
    return dict(name=name, segs=segs, ledger=ledger, metas=[metas[b] for b in bounds], kind=kind,
                stats=dict(segments=len(segs), regular=sum(1 for s in segs if s["kind"] == "R"),
                           products=sum(1 for k in kind.values() if k == "P"),
                           misses=sum(1 for k in kind.values() if k == "X"), ledger=len(ledger),
                           ledger_terms=sum(nterms(pairs[e]) for e in ledger)))
