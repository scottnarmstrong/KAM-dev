#!/usr/bin/env python3
"""LG00-CERT: emit a composition chain's checkpoint and its theorems (untrusted tooling).

From a generator state (lg00_cert_gen.py) and a plan (lg00_chain.plan): modules under KAM/LG00Cert/<Tag>/
(Tag = Full for cfgFull, Low for cfgLow):
  L<i>.lean     leaf modules: the term chunks of the ledger models
  P<i>.lean     composite modules: the ledger pairs lg00L<Tag>_<slot> : CertModel LGF × LGF
  Ckpt.lean     the segments, the boundary metadata (with the character-witness caches), the ledger and
                lg00Ckpt<Tag> : ComposeCkpt LGF; the plan and wanted checks
  S<j>.lean     one theorem per regular segment: lg00Ckpt<Tag>.segOk ... j = true (decide +kernel)
The one-op segments (products, cache misses, sqrt, inv) are emitted by lg00_emit_oneop.py.
"""
import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lg00_lean as LL          # noqa: E402
import lg00_emit_data as ED     # noqa: E402

DATA = ["KAM.LG00Cert.Data.Cert", "KAM.LG00Cert.Jet", "KAM.CertificateSharp.Kernel.SegDefs"]


def tag_of(name):
    return {"cfgFull": "Full", "cfgLow": "Low"}[name]


def ck_args(name):
    return ("2 lg00Jet.prog.ops lg00Cert.emb lg00Cert.wit lg00Cert.weight lg00Cert.%s lg00Cert.piEnc" % name)


def model_expr(leaf, name, m):
    terms = ED.term_list_defs(leaf, name, m.poly)
    return "⟨%s, ⟨%s⟩, %s⟩" % (ED.z(m.deg), terms, ED.fx(m.rad))


def cache_entries(S, cache):
    """the Lean entries of a cache: own witness polynomials, or their reflections."""
    wit = S["c"].wit.charWit
    out = []
    for kk, (poly, r) in cache:
        kk = tuple(kk)
        idx = next((c for c, (k, E) in enumerate(wit) if E[0] is poly), None)
        if idx is not None:
            p = "lg00CharP%d" % idx
        else:
            neg = tuple(-x for x in kk)
            idx = next(c for c, (k, E) in enumerate(wit) if tuple(k) == neg)
            p = "lg00CharP%d.reflectSorted" % idx
        out.append("(%s, %s, %s)" % (LL.key(kk), p, ED.fx(r)))
    return out


def cache_defs(S, tag, metas):
    """distinct caches as chained definitions (each = its new head entries ++ the longest earlier suffix);
    returns (lines, name of each meta's cache)."""
    ents = [cache_entries(S, m[3]) for m in metas]
    names, defs, lines = [], [], []
    for e in ents:
        found = next((nm for nm, d in defs if d == e), None)
        if found is None:
            best = None
            for nm, d in defs:
                if len(d) <= len(e) and e[len(e) - len(d):] == d and (best is None or len(d) > len(best[1])):
                    best = (nm, d)
            found = "lg00Cache%s_%d" % (tag, len(defs))
            head = e[:len(e) - len(best[1])] if best else e
            rhs = "[" + ", ".join(head) + "]" + (" ++ " + best[0] if best else "")
            lines += ["noncomputable def %s : List (CertKey × CertPoly LGF × LGF) :=" % found] + LL.wrap(rhs, indent="  ")
            lines.append("")
            defs.append((found, e))
        names.append(found)
    return lines, names


def emit(S, P, root, theorems=True):
    """the ledger and checkpoint modules; with `theorems`, also the pilot's plan and segment modules."""
    name = P["name"]
    tag = tag_of(name)
    ns = "KAM.LG00Cert." + tag
    files = []
    leaf = ED.Packer(root, ns + ".L", ["KAM.LG00Cert.Format"], "# LG00 %s ledger (term chunks)" % name)
    comp = ED.Packer(root, ns + ".P", ["KAM.LG00Cert.Format"], "# LG00 %s ledger pairs" % name, chain=True)
    pairs = S["pairs"][name]
    for e in P["ledger"]:
        m, nrm = pairs[e]
        nm = "lg00L%s_%d" % (tag, e)
        expr = model_expr(leaf, nm + "m", m)
        comp.add(nm, ["noncomputable def %s : CertModel LGF × LGF :=" % nm] + LL.wrap("(%s, %s)" % (expr, ED.fx(nrm)),
                                                                       indent="  "))
    files += leaf.write()
    files += comp.write(extra_imports=leaf.names(), agg=ns + ".LAll")
    # the checkpoint: its lists in chained modules K<i> (segments, caches, metas, ledger index), then Ckpt
    kp = ED.Packer(root, ns + ".K", DATA + comp.names(), "# LG00 %s checkpoint lists" % name, chain=True)
    segs = ["⟨%d, %d, %s, %s, %s⟩" % (s["start"], s["stop"], LL.key(s["live"]), LL.key(s["imports"]),
                                      LL.key(s["exports"])) for s in P["segs"]]
    parts = []
    for i in range(0, len(segs), 40):
        nm = "lg00Segs%s_%d" % (tag, i // 40)
        kp.add(nm, ["noncomputable def %s : List SegSpec :=" % nm] +
               LL.wrap("[" + ", ".join(segs[i:i + 40]) + "]", indent="  "))
        parts.append(nm)
    clines, cnames = cache_defs(S, tag, P["metas"])
    blk = []
    for line in clines:                               # one cache definition per packer entry
        if line == "" and blk:
            kp.add(blk[0].split()[2], blk)
            blk = []
        elif line:
            blk.append(line)
    metas = ["⟨%d, %d, %d, %s⟩" % (ln, ne, ni, cn) for (ln, ne, ni, cache), cn in zip(P["metas"], cnames)]
    mparts = []
    for i in range(0, len(metas), 40):
        nm = "lg00Metas%s_%d" % (tag, i // 40)
        kp.add(nm, ["noncomputable def %s : List (ComposeMeta LGF) :=" % nm] +
               LL.wrap("[" + ", ".join(metas[i:i + 40]) + "]", indent="  "))
        mparts.append(nm)
    led = ["(%d, lg00L%s_%d)" % (e, tag, e) for e in P["ledger"]]
    lparts = []
    for i in range(0, len(led), 200):
        nm = "lg00Ledger%s_%d" % (tag, i // 200)
        kp.add(nm, ["noncomputable def %s : List (ℕ × (CertModel LGF × LGF)) :=" % nm] +
               LL.wrap("[" + ", ".join(led[i:i + 200]) + "]", indent="  "))
        lparts.append(nm)
    files += kp.write()
    join = lambda ps: ps[0] if len(ps) == 1 else "(" + " ++ ".join(ps) + ")"
    body = ["/-- The checkpoint of the %s chain (generated). -/" % name,
            "noncomputable def lg00Ckpt%s : ComposeCkpt LGF where" % tag]
    body += ["  segs :="] + LL.wrap(join(parts), indent="    ")
    body += ["  metas :="] + LL.wrap(join(mparts), indent="    ")
    body += ["  ledger :="] + LL.wrap(join(lparts), indent="    ")
    files.append(LL.write(root, ns + ".Ckpt", LL.module(kp.names()[-1:], "# LG00 %s checkpoint (generated)" % name,
                                                        body, cap=1460)))
    if not theorems:
        return files
    wanted = "d1Slots 2 lg00Jet" if name == "cfgFull" else "torsionSlots 2 lg00Jet"
    chk = ["theorem lg00Plan%s : lg00Ckpt%s.planOk lg00Jet.prog.ops.length = true := by" % (tag, tag),
           "  decide +kernel", "",
           "theorem lg00Want%s : lg00Ckpt%s.wantedOk (%s) = true := by" % (tag, tag, wanted), "  decide +kernel"]
    if name == "cfgFull":
        chk += ["", "theorem lg00WantE%s : lg00Ckpt%s.wantedOk [lg00Jet.v0] = true := by" % (tag, tag),
                "  decide +kernel"]
    imps = [ns + ".Ckpt"] + (["KAM.Certificate.Torsion.Models"] if name == "cfgLow" else [])
    files.append(LL.write(root, ns + ".Plan", LL.module(imps, "# LG00 %s: plan and wanted checks (generated)" % name,
                                                        chk)))
    # regular segments
    nreg = 0
    for j, s in enumerate(P["segs"]):
        if s["kind"] not in ("R", "X", "Q", "I"):       # witness one-op segments: plain decides (pilot)
            continue
        nreg += 1
        body = ["theorem lg00Seg%s_%d :" % (tag, j),
                "    lg00Ckpt%s.segOk" % tag] + ["      " + l for l in LL.wrap(ck_args(name), indent="")] + [
                "      %d = true := by" % j, "  decide +kernel"]
        files.append(LL.write(root, ns + ".S%d" % j, LL.module(
            [ns + ".Ckpt"], "# LG00 %s segment %d: ops [%d, %d) (generated)" % (name, j, s["start"], s["stop"]),
            body)))
    import lg00_emit_oneop as EO
    pf, npt = EO.emit(S, P, root, ns, tag, name)
    files += pf
    print("%s: %d segments (%d regular), ledger %d slots, %d leaf / %d pair modules" % (
        name, len(P["segs"]), nreg, len(P["ledger"]), len(leaf.names()), len(comp.names())))
    return files
