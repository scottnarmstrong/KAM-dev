#!/usr/bin/env python3
"""V2-PACKED-GROUP (untrusted tooling, read-only): compare a chain emission with the built chain of the package.

Usage: group_emit_check.py PKGDIR EMITDIR TREE STAGE [TAG MODROOT]

The built chain is PKGDIR/LG00P/<TREE>/Jet/<STAGE>/ (with PKGDIR/modules_<TREE>_<STAGE>.txt and
PKGDIR/<TREE><STAGE>Plan.json). The emission is EMITDIR/<MODROOT>/<TREE>/Jet/<STAGE><TAG>/; with no TAG it is
the default emission and must be byte-identical file for file. With a TAG, after renaming
`<MODROOT>.<TREE>.Jet.<STAGE><TAG>` → `LG00P.<TREE>.Jet.<STAGE>` and `<STAGE><TAG>` → `<STAGE>`:
  - the book, every ledger part, `Data` and `ChainCert` are byte-identical;
  - every block theorem of the `G<g>` modules is identical to the one of `B<i>`;
  - `Chain` is identical from `@[expose]` on (only its imports differ);
  - the plans' blocks are identical; the groups are printed.
Prints a JSON report; exit 1 on a difference.
"""
import glob
import json
import os
import re
import sys


def main():
    pkg, emit, tree, stage = sys.argv[1:5]
    tag = sys.argv[5] if len(sys.argv) > 5 else ""
    root = sys.argv[6] if len(sys.argv) > 6 else "LG00P"
    a_dir = os.path.join(pkg, "LG00P", tree, "Jet", stage)
    e_dir = os.path.join(emit, root, tree, "Jet", stage + tag)
    rep = {"built": a_dir, "emitted": e_dir}
    ok = True
    pa = json.load(open(os.path.join(pkg, "%s%sPlan.json" % (tree, stage))))
    pe = json.load(open(os.path.join(emit, "%s%s%sPlan.json" % (tree, stage, tag))))
    rep["plan_blocks_identical"] = pa["blocks"] == pe["blocks"]
    ok &= rep["plan_blocks_identical"]
    if not tag:
        names = sorted(os.listdir(a_dir))
        same = [n for n in names if os.path.exists(os.path.join(e_dir, n)) and
                open(os.path.join(a_dir, n)).read() == open(os.path.join(e_dir, n)).read()]
        rep["files"] = len(names)
        rep["identical"] = len(same)
        rep["emitted_files"] = len(os.listdir(e_dir))
        la = open(os.path.join(pkg, "modules_%s_%s.txt" % (tree, stage))).read()
        le = open(os.path.join(emit, "modules_%s_%s.txt" % (tree, stage))).read()
        rep["module_list_identical"] = la == le
        rep["plan_identical"] = pa == pe
        ok &= len(same) == len(names) == rep["emitted_files"] and rep["module_list_identical"] and rep["plan_identical"]
    else:
        def norm(s):
            return s.replace("%s.%s.Jet.%s%s" % (root, tree, stage, tag), "LG00P.%s.Jet.%s" % (tree, stage)) \
                .replace(stage + tag, stage)
        fixed = ["Book", "Data", "ChainCert"] + [os.path.basename(f)[:-5] for f in glob.glob(a_dir + "/Led*.lean")]
        diff = [f for f in fixed if open(os.path.join(a_dir, f + ".lean")).read() !=
                norm(open(os.path.join(e_dir, f + ".lean")).read())]
        rep["fixed_modules"] = len(fixed)
        rep["fixed_differ"] = diff
        pat = r"(theorem blk%s_(\d+) :.*?decide \+kernel\n)" % stage
        ta = {}
        for f in glob.glob(a_dir + "/B[0-9]*.lean"):
            m = re.search(pat, open(f).read(), re.S)
            ta[int(m.group(2))] = m.group(1)
        te = {}
        for f in glob.glob(e_dir + "/G[0-9]*.lean"):
            for m in re.finditer(pat, norm(open(f).read()), re.S):
                te[int(m.group(2))] = m.group(1)
        rep["block_theorems"] = [len(ta), len(te), sum(ta[i] == te.get(i) for i in ta)]
        ca = open(os.path.join(a_dir, "Chain.lean")).read()
        ce = norm(open(os.path.join(e_dir, "Chain.lean")).read())
        rep["chain_body_identical"] = ca[ca.index("@[expose]"):] == ce[ce.index("@[expose]"):]
        rep["groups"] = pe.get("groups")
        rep["group_modules"] = len(pe.get("groups") or [])
        ok &= not diff and len(ta) == len(te) == rep["block_theorems"][2] and rep["chain_body_identical"]
    rep["ok"] = bool(ok)
    print(json.dumps(rep, indent=1))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
