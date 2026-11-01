#!/usr/bin/env python3
"""LG00-CERT: the generated modules of the run in topological order (untrusted tooling).

Every module under LG00/<TREE>/<dir> of the package (env LG00_TREE) for the given dirs, ordered so that each module follows the generated modules
it imports; one per line, with its estimated kernel seconds when the emitters recorded one (else 0).
Usage: python3 -I list_modules.py ESTIMATE_FILES... -- DIR...   (prints to stdout)
"""
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lg00_lean as LL   # noqa: E402
ROOT = LL.PKG            # the package root (D51)
IMP = re.compile(r"^public import (LG00\.\S+)", re.M)


def main():
    args = sys.argv[1:]
    k = args.index("--")
    est_files, dirs = args[:k], args[k + 1:]
    est = {}
    for f in est_files:
        for l in open(f):
            p = l.split()
            if len(p) >= 3:
                est[p[0]] = float(p[2])
    mods = []
    for d in dirs:
        base = os.path.join(ROOT, *LL.TR.split("."), d)
        for dp, _, fs in os.walk(base):
            for f in fs:
                if f.endswith(".lean"):
                    rel = os.path.relpath(os.path.join(dp, f), ROOT)[:-5]
                    mods.append(rel.replace(os.sep, "."))
    ms = set(mods)
    deps = {m: [d for d in IMP.findall(open(os.path.join(ROOT, *m.split(".")) + ".lean").read()) if d in ms]
            for m in mods}
    order, seen = [], set()

    def visit(m):
        stack = [(m, iter(deps[m]))]
        seen.add(m)
        while stack:
            node, it = stack[-1]
            nxt = next(it, None)
            if nxt is None:
                stack.pop()
                order.append(node)
            elif nxt not in seen:
                seen.add(nxt)
                stack.append((nxt, iter(deps[nxt])))
    for m in sorted(mods):
        if m not in seen:
            visit(m)
    for m in order:
        print("%s %.1f" % (m, est.get(m, 0.0)))


if __name__ == "__main__":
    main()
