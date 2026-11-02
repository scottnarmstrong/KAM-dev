#!/usr/bin/env python3
"""V2-PACKED-GROUP (untrusted tooling): the same-period A/B probes of the grouping, in the scratch package.

Usage: group_ab_gen.py PKGDIR [--stage=Full|Low] [--remove]

Copies, under new module names (so that no built module is touched):
  - the ungrouped T'' block modules `LG00P.TPP.Jet.<stage>.B<i>` of three groups as `LG00P.FC.T<i>` (Full) or
    `LG00P.FC.TL<i>` (Low) (library `LG00P`, Lean's default options, as PROD-TPP built them);
  - the grouped modules `LG00PG.TPP.Jet.<stage>G.G<k>` holding the same blocks as `LG00PG.FC.G<k>` (Full) or
    `LG00PG.FC.GL<k>` (Low) (library `LG00PG`, option `Elab.async false`, as the grouped chain was built).
  The groups: Full 2 (blocks 16..23), 10 (80..87), 18 (144..151); Low 1 (8..15), 5 (40..47), 9 (65..70).
Only the module docstring's first lines change; imports and theorems are copied verbatim. Prints the build list in
an interleaved order (each group, then its eight singles). --remove deletes these files and their build outputs.
"""
import os
import shutil
import sys

GROUPS = {"Full": {2: range(16, 24), 10: range(80, 88), 18: range(144, 152)},
          "Low": {1: range(8, 16), 5: range(40, 48), 9: range(65, 71)}}
STAGE = next((a.split("=", 1)[1] for a in sys.argv if a.startswith("--stage=")), "Full")
SFX = "" if STAGE == "Full" else "L"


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
    for k, ids in GROUPS[STAGE].items():
        s = open(os.path.join(pkg, "LG00PG/TPP/Jet/%sG/G%d.lean" % (STAGE, k))).read()
        os.makedirs(os.path.join(pkg, "LG00PG/FC"), exist_ok=True)
        open(os.path.join(pkg, "LG00PG/FC/G%s%d.lean" % (SFX, k)), "w").write(
            s.replace("# Blocks", "# Group-A/B probe (scratch, V2-PACKED-GROUP): a copy of "
                      "`LG00PG.TPP.Jet.%sG.G%d`, blocks" % (STAGE, k), 1))
        order.append("LG00PG.FC.G%s%d" % (SFX, k))
        for i in ids:
            s = open(os.path.join(pkg, "LG00P/TPP/Jet/%s/B%d.lean" % (STAGE, i))).read()
            os.makedirs(os.path.join(pkg, "LG00P/FC"), exist_ok=True)
            open(os.path.join(pkg, "LG00P/FC/T%s%d.lean" % (SFX, i)), "w").write(
                s.replace("# Block", "# Group-A/B probe (scratch, V2-PACKED-GROUP): a copy of "
                          "`LG00P.TPP.Jet.%s.B%d`, block" % (STAGE, i), 1))
            order.append("LG00P.FC.T%s%d" % (SFX, i))
    print("\n".join(order))


if __name__ == "__main__":
    main()
