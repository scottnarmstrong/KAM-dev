#!/usr/bin/env python3
"""V2-PACKED-GROUP (untrusted tooling): the same-period A/B probes of the grouping, in the scratch package.

Usage: group_ab_gen.py PKGDIR [--remove]

Copies, under new module names (so that no built module is touched):
  - the ungrouped T'' Full block modules `LG00P.TPP.Jet.Full.B<i>` of three groups (blocks 16..23, 80..87 and
    144..151) as `LG00P.FC.T<i>` (library `LG00P`, Lean's default options, as PROD-TPP built them);
  - the grouped modules `LG00PG.TPP.Jet.FullG.G<k>` holding the same blocks (k = 2, 10, 18) as `LG00PG.FC.G<k>`
    (library `LG00PG`, option `Elab.async false`, as the grouped chain was built).
Only the module docstring's first lines change; imports and theorems are copied verbatim. Prints the build list in
an interleaved order (each group, then its eight singles). --remove deletes these files and their build outputs.
"""
import os
import shutil
import sys

GROUPS = {2: range(16, 24), 10: range(80, 88), 18: range(144, 152)}


def main():
    pkg = sys.argv[1]
    if "--remove" in sys.argv:
        for d in ("LG00P/FC", "LG00PG/FC", ".lake/build/lib/lean/LG00P/FC", ".lake/build/lib/lean/LG00PG/FC",
                  ".lake/build/ir/LG00P/FC", ".lake/build/ir/LG00PG/FC"):
            p = os.path.join(pkg, d)
            if os.path.isdir(p):
                shutil.rmtree(p)
        return
    order = []
    for k, ids in GROUPS.items():
        s = open(os.path.join(pkg, "LG00PG/TPP/Jet/FullG/G%d.lean" % k)).read()
        os.makedirs(os.path.join(pkg, "LG00PG/FC"), exist_ok=True)
        open(os.path.join(pkg, "LG00PG/FC/G%d.lean" % k), "w").write(
            s.replace("# Blocks", "# Group-A/B probe (scratch, V2-PACKED-GROUP): a copy of `LG00PG.TPP.Jet.FullG.G%d`, "
                      "blocks" % k, 1))
        order.append("LG00PG.FC.G%d" % k)
        for i in ids:
            s = open(os.path.join(pkg, "LG00P/TPP/Jet/Full/B%d.lean" % i)).read()
            os.makedirs(os.path.join(pkg, "LG00P/FC"), exist_ok=True)
            open(os.path.join(pkg, "LG00P/FC/T%d.lean" % i), "w").write(
                s.replace("# Block", "# Group-A/B probe (scratch, V2-PACKED-GROUP): a copy of "
                          "`LG00P.TPP.Jet.Full.B%d`, block" % i, 1))
            order.append("LG00P.FC.T%d" % i)
    print("\n".join(order))


if __name__ == "__main__":
    main()
