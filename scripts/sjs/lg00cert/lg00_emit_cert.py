#!/usr/bin/env python3
"""LG00-CERT: emit `lg00Cert : TorusCertificate 2 LGF` and its data modules from a generator state (untrusted).

Modules (KAM/LG00Cert/Data/, generated, <= 1400 lines each):
  DCoeffs        long rationals of the parameters and the box (named constants)
  W<i>           the character witnesses, the square-root and reciprocal witnesses
  E<i>           the embedding
  A<i>           the advice books of cfgFull / cfgLow (only the keys the landed checks look up: compose products at
                 live slots, witness, Gram and torsion products); one shared placeholder for empty real parts
  Cert           the parameters, the configurations and lg00Cert
Usage: python3 -I lg00_emit_cert.py STATE.pkl [ROOT]
"""
import os, sys, pickle
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts", "sjs", "lg00"))
import lg00_lean as LL          # noqa: E402
import lg00_emit_data as ED     # noqa: E402
import lg00_gen                 # noqa: E402,F401  (the mirror on the path, for unpickling)

NSD = "KAM.LG00Cert.Data"
FMT = "KAM.LG00Cert.Format"


def is_placeholder(a):
    return a is not None and not a.rounded and tuple(a.la.dims) == (1, 1) and tuple(a.lb.dims) == (1, 1)


def used_keys(S, name):
    live = S["live"][name]
    keys = []
    seen = set()
    for fk, adv in S["advice"][name]:
        fk = tuple(fk)
        if fk in seen:
            continue
        if fk[0] == 0 and len(fk) == 2 and fk[1] not in live:
            continue
        seen.add(fk)
        keys.append((fk, adv))
    return keys


def emit(S, root):
    c = S["c"]
    if os.environ.get("LG00_DISP"):
        # the displacement bound of the route actually used (route A refined); the generator's value is the sharp
        # route's minimum (orchestrator item (d), LG00-STATEMENT.md)
        c.params["disp"] = F(os.environ["LG00_DISP"])
    C = LL.Coeffs("lgD")
    files = []
    imp = [FMT]
    # ---- witnesses
    pw = ED.Packer(root, NSD + ".W", imp, "# LG00 witnesses (term chunks)")
    leaves = []
    chars, named = [], []
    for i, (k, (poly, h, o)) in enumerate(c.wit.charWit):
        e = ED.poly_expr(pw, "lg00Char%d" % i, poly)
        named.append(["/-- Character witness %d (key %s). -/" % (i, LL.key(k)),
                      "noncomputable def lg00CharP%d : CertPoly LGF := %s" % (i, e)])
        chars.append("(%s, ⟨lg00CharP%d, %d, %d⟩)" % (LL.key(k), i, h, o))
    invs = [ED.poly_expr(pw, "lg00Inv%d" % i, p) for i, p in enumerate(c.wit.invWit)]
    sqs = []
    for i, (slot, (poly, anchor, margin)) in enumerate(getattr(c.wit, "sqrtWit", [])):
        e = ED.poly_expr(pw, "lg00Sqrt%d" % i, poly)
        sqs.append("(%d, ⟨%s, %s, %s⟩)" % (slot, e, C(anchor), C(margin)))
    gram_polys = [[ED.poly_expr(pw, "lg00Gram%d%d" % (i, j), poly) for j, poly in enumerate(row)]
                  for i, row in enumerate(c.gramInv)]
    files += pw.write()
    leaves += pw.names()
    # ---- embedding
    pe_ = ED.Packer(root, NSD + ".E", imp, "# LG00 embedding")
    rp = []
    for tag, polys in (("Angle", c.emb.angle), ("Action", c.emb.action)):
        for j, p in enumerate(polys):
            e = ED.term_list_defs(pe_, "lg00%s%d" % (tag, j), p.half)
            rp.append("⟨%s, %s⟩" % (ED.fx(p.zero), e))
    files += pe_.write()
    leaves += pe_.names()
    # ---- advice books: windows in leaf modules A<i>, records and books in composite modules B<i>
    pl = ED.Packer(root, NSD + ".A", imp, "# LG00 advice windows")
    pa = ED.Packer(root, NSD + ".B", imp, "# LG00 advice records and books", chain=True)
    for lines in named:
        pa.add(lines[1].split()[1], lines)
    zero = "lg00AdvZero"
    pa.add(zero, ["/-- The advice of an empty real part (never read: `packedRealProduct` returns early). -/",
                  "noncomputable def lg00AdvZero : PackedAdvice :=",
                  "  ⟨⟨[0, 0], [1, 1], [1, 1], 1, 1⟩, ⟨[0, 0], [1, 1], [1, 1], 1, 1⟩,",
                  "    ⟨[0, 0], [1, 1], [1, 1], 1, 1⟩, 1, [], 0⟩"])
    books = {}
    stats = {}
    for name in ("cfgFull", "cfgLow"):
        entries = []
        for fk, adv in used_keys(S, name):
            if adv[0] == "direct":
                entries.append("(%s, .direct)" % LL.key(fk))
                continue
            parts = []
            for tag, a in zip(("rr", "ii", "ri", "ir"), adv[2:6]):
                if is_placeholder(a):
                    parts.append(zero)
                else:
                    parts.append(ED.advice_def(pa, "lg00Adv%s_%s_%s" % (name[3:], "_".join(str(x) for x in fk),
                                                                    tag), a, leaf=pl))
            entries.append("(%s, .packed %d %s)" % (LL.key(fk), int(adv[1]), " ".join(parts)))
        stats[name] = len(entries)
        books[name] = ED_book(pa, "lg00Book%s" % name[3:], entries)
    files += pl.write()
    leaves += pl.names()
    files += pa.write(extra_imports=leaves, agg=NSD + ".Leaves")
    # ---- the certificate
    p = c.params
    body = []
    body += ["/-- The parameters of the LG00 certificate. -/", "def lg00Params : CertParams where"]
    for lean, key in (("tau", "tau"), ("rho", "rho"), ("rhoInf", "rhoInf"), ("M", "M"), ("σK", "sK"), ("σB", "sB"),
                      ("σT", "sT"), ("μ", "mu"), ("γbar", "gbar"), ("σω", "som"), ("nuRay", "nu"), ("γ", "gamma"),
                      ("s", "s"), ("err", "err"), ("E0", "E0"), ("disp", "disp")):
        v = int(p[key]) if lean == "tau" else C(F(p[key]))
        body.append("  %s := %s" % (lean, v))
    body += ["", "/-- The frequency box. -/",
             "def lg00Box : FreqBox := [%s]" % ", ".join("(%s, %s)" % (C(a), C(b)) for a, b in c.freqBox), ""]
    body += ["/-- The embedding. -/", "def lg00Emb : CertEmbedding LGF where",
             "  angleDeg := [%s]" % ", ".join(str(int(x)) for x in c.emb.angleDeg),
             "  angle :="] + LL.wrap("[%s, %s]" % (rp[0], rp[1]), indent="    ") + [
             "  actionDeg := [%s]" % ", ".join(str(int(x)) for x in c.emb.actionDeg),
             "  action :="] + LL.wrap("[%s, %s]" % (rp[2], rp[3]), indent="    ") + [""]
    body += ["/-- The witnesses. -/", "def lg00Wit : Witnesses LGF where", "  expWit := []",
             "  invWit :="] + LL.wrap("[%s]" % ", ".join(invs), indent="    ") + ["  charWit :="] + LL.wrap("[" + ", ".join(chars) + "]",
                                                                          indent="    ")
    body += ["  sqrtWit :="] + LL.wrap("[%s]" % ", ".join(sqs), indent="    ") + [""]
    gi = "[" + ", ".join("[" + ", ".join(gram_polys[i][j] for j in range(len(row))) + "]"
                         for i, row in enumerate(c.gramInv)) + "]"
    body += ["/-- The Gram inverse witness. -/", "def lg00GramInv : List (List (CertPoly LGF)) :="]
    body += LL.wrap(gi)
    ti = "[" + ", ".join("[" + ", ".join("⟨%s, %s⟩" % (ED.fx(a), ED.fx(b)) for a, b in row) + "]"
                         for row in c.torsInv) + "]"
    body += ["", "/-- The torsion inverse witness. -/", "def lg00TorsInv : List (List (CC LGF)) :="]
    body += LL.wrap(ti)
    for nm, cfg in (("Full", c.cfgFull), ("Low", c.cfgLow)):
        body += ["", "/-- The model configuration %s. -/" % nm,
                 "def lg00Cfg%s : ModelConfig LGF where" % nm, "  cutoff := %d" % cfg.cutoff,
                 "  taylorN := %d" % cfg.taylorN, "  halvings := %d" % cfg.halvings,
                 "  toMant := CertFixed.toMant lgP", "  advice :="]
        body += LL.wrap(books["cfg" + nm], indent="    ")
    pe = c.piEnc
    body += ["", "/-- The enclosure of π. -/",
             "def lg00Pi : PiEnclosure LGF := ⟨%s, %s, %d, %d⟩" % (ED.fx(pe.centre), ED.fx(pe.rad), pe.machinK,
                                                                 pe.machinJ)]
    body += ["", "/-- The domain `D` of the Hamiltonian (computable: the disc-pass generator evaluates it). -/",
             "def lg00WH : CertWeight := ⟨%s, %s⟩" % (C(c.weightH.rho), C(c.weightH.w)),
             "def lg00Centre : List ℚ := [%s]" % ", ".join(C(x) for x in c.centre),
             "def lg00Radius : List ℚ := [%s]" % ", ".join(C(x) for x in c.radius)]
    body += ["", "/-- **The LG00 certificate** (generated by `scripts/sjs/lg00cert/lg00_cert_gen.py`). -/",
             "def lg00Cert : TorusCertificate 2 LGF where", "  params := lg00Params", "  ham := lg00Ham",
             "  weightH := lg00WH", "  centre := lg00Centre", "  radius := lg00Radius",
             "  freqBox := lg00Box", "  emb := lg00Emb",
             "  weight := ⟨%s, %s⟩" % (C(c.weight.rho), C(c.weight.w)),
             "  wit := lg00Wit", "  gramInv := lg00GramInv", "  torsInv := lg00TorsInv",
             "  cfgFull := lg00CfgFull", "  cfgLow := lg00CfgLow", "  piEnc := lg00Pi",
             "  expHalvings := %d" % c.expHalvings, "  expOrder := %d" % c.expOrder]
    # the coefficients module (all named rationals registered above)
    files.append(LL.write(root, NSD + ".DCoeffs", LL.module(
        ["Mathlib.Data.Rat.Defs"], "# LG00 data: long rationals (generated)", C.body(), opens=())))
    data_mods = leaves + pa.names()
    files.append(LL.write(root, NSD + ".Cert", LL.module(
        [NSD + ".DCoeffs", "KAM.LG00Cert.Ham"] + data_mods,
        "# The LG00 certificate (generated)\n\n`lg00Cert : TorusCertificate 2 LGF`: LG00's Hamiltonian (11) in\n"
        "the certificate's chart (sqrt form), its torus, witnesses, advice and parameters.", body)))
    print("emitted %d files; advice entries %s; modules W %d, E %d, A %d, B %d" % (
        len(files), stats, len(pw.names()), len(pe_.names()), len(pl.names()), len(pa.names())))
    return files


def ED_book(pk, name, entries):
    """the advice book as chunked list definitions."""
    parts = []
    for i in range(0, len(entries), 120):
        nm = "%s_%d" % (name, i // 120)
        pk.add(nm, ["noncomputable def %s : AdviceBook := [" % nm] + LL.wrap(", ".join(entries[i:i + 120]) + "]"))
        parts.append(nm)
    if not parts:
        return "[]"
    return parts[0] if len(parts) == 1 else "(" + " ++ ".join(parts) + ")"


if __name__ == "__main__":
    S = pickle.load(open(sys.argv[1], "rb"))
    root = sys.argv[2] if len(sys.argv) > 2 else ROOT
    for f in emit(S, root):
        pass
