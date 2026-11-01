#!/usr/bin/env python3
"""LG00-CERT: emit the one-op product segments of a chain (untrusted tooling).

For each segment `[.mul a b]` with a genuine (packed) product (plan kind "P"), under KAM/LG00Cert/<Tag>/:
  G<j>_<q>_<g>.lean   one shard group of real part q: groupOk cfg [0, i] A B q [shards] = true (decide +kernel)
  S<j>.lean           the segment: segOk_of_prodSegOk (Kernel/ProductMemo.lean) from the groups, the cover checks
                      and the memoized product check prodSegOk (decide +kernel)
A and B are the operands' ledger models; empty real parts get one group of every shard (trivially true).
"""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, "..", "..", "spin_orbit"))
import lg00_lean as LL          # noqa: E402
import sofx_packed as PK        # noqa: E402

GROUP = 4                       # shards per group theorem (calibrated in the pilot)


def nshards(adv):
    L = PK.blockLen(adv)
    return (PK.denseLen(adv.la) + L - 1) // L + (PK.denseLen(adv.lb) + L - 1) // L - 1


def part_nonempty(A, Bm):
    ar, ai = any(c[0] != 0 for _, c in A.poly), any(c[1] != 0 for _, c in A.poly)
    br, bi = any(c[0] != 0 for _, c in Bm.poly), any(c[1] != 0 for _, c in Bm.poly)
    return [ar and br, ai and bi, ar and bi, ai and br]


def emit(S, P, root, ns, tag, cfgname, group=GROUP):
    name = P["name"]
    adv_of = {tuple(k): a for k, a in S["advice"][name]}
    pairs = S["pairs"][name]
    prog = S["prog"]
    files, nthm = [], 0
    imps = [ns + ".Ckpt", "KAM.LG00Cert.Kernel.ProductMemo"]
    for j, s in enumerate(P["segs"]):
        if s["kind"] != "P":
            continue
        i = s["start"]
        _, a, b = prog[i]
        adv = adv_of[(0, i)]
        assert adv[0] == "packed"
        nonempty = part_nonempty(pairs[a][0], pairs[b][0])
        A = "(lg00Ckpt%s.slotPair lg00Cert.weight %d).1.poly" % (tag, a)
        Bp = "(lg00Ckpt%s.slotPair lg00Cert.weight %d).1.poly" % (tag, b)
        groups, proofs, gmods = [], [], []
        for q in range(4):
            ns_q = nshards(adv[2 + q])
            if not nonempty[q]:
                groups.append([list(range(ns_q))])
                proofs.append("AllP.mem (AllP.cons (by decide +kernel) AllP.nil)")
                continue
            gs = [list(range(x, min(x + group, ns_q))) for x in range(0, ns_q, group)]
            groups.append(gs)
            names = []
            for gi, g in enumerate(gs):
                thm = "lg00G%s_%d_%d_%d" % (tag, j, q, gi)
                body = ["theorem %s :" % thm, "    groupOk lg00Cert.%s [0, %d]" % (cfgname, i), "      " + A,
                        "      " + Bp, "      %d %s = true := by" % (q, LL.key(g)), "  decide +kernel"]
                mod = ns + ".G%d_%d_%d" % (j, q, gi)
                files.append(LL.write(root, mod, LL.module(
                    imps, "# LG00 %s: product at slot %d, part %d, shard group %d (generated)" % (name, i, q, gi),
                    body)))
                gmods.append(mod)
                names.append(thm)
                nthm += 1
            chain = "AllP.nil"
            for nm in reversed(names):
                chain = "(AllP.cons %s %s)" % (nm, chain)
            proofs.append("AllP.mem " + chain)
        gl = "![" + ", ".join("[" + ", ".join(LL.key(g) for g in gs) + "]" for gs in groups) + "]"
        body = ["theorem lg00Seg%s_%d :" % (tag, j),
                "    lg00Ckpt%s.segOk" % tag] + ["      " + l for l in LL.wrap(
                    "2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.%s lg00Cert.piEnc"
                    % cfgname, indent="")] + ["      %d = true :=" % j,
                "  segOk_of_prodSegOk (C := lg00Ckpt%s) (n := 2) (ops := lg00Jet.prog.ops)" % tag,
                "    (K := lg00Cert.emb) (wit := lg00Cert.wit) (W := lg00Cert.weight)",
                "    (cfg := lg00Cert.%s) (pe := lg00Cert.piEnc) (j := %d)" % (cfgname, j),
                "    (a := %d) (b := %d) (len := %d)" % (a, b, i),
                "    (G :="] + LL.wrap(gl + ")", indent="      ") + [
                "    (by decide +kernel)",
                "    (forall_fin4 (by decide +kernel) (by decide +kernel) (by decide +kernel)",
                "      (by decide +kernel))",
                "    (forall_fin4"]
        for q in range(4):
            body += LL.wrap("(" + proofs[q] + ")" + (")" if q == 3 else ""), indent="      ")
        body += ["    (by decide +kernel)"]
        files.append(LL.write(root, ns + ".S%d" % j, LL.module(
            imps + gmods + ["KAM.LG00Cert.Kernel.Ranges", "Mathlib.Data.Fin.VecNotation"],
            "# LG00 %s segment %d: the product at slot %d (generated)" % (name, j, i), body)))
        nthm += 1
    return files, nthm
