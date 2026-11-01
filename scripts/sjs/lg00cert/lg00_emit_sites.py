#!/usr/bin/env python3
"""LG00-T2: the certified sharp sites of a torus, as Lean modules of its final stage (untrusted tooling).

From V2-SITES-SIGN's sites JSON (docs/campaign/studies/v2-sites-data/sites_<tp|tpp>.json; bite_sign.py's exact mirror) and
its block bounds (scripts/certifier/lg00_sites_emit.py, imported): under LG00/<TREE>/Final/ (env LG00_TREE),
  SiteWits.lean     the short reflected box `lg00SiteBox`, `lg00SiteKappa`, `lg00SiteGamma`, and the bite witness
                    `lg00Site_<name> : BiteWit := ⟨E1, l, 8, B⟩` of each site d0..d3, b0..b3
  SiteClock.lean    `clockOk` of the box
  SiteS_<name>.lean `biteOk` of a site decided directly (b0, b1, d0, b2), one module each
  SiteD_<name>.lean the data and block bounds `U` of a large site (d1, d2, d3, b3)
  SiteK_<name>_<g>  its blocks of 2^9 fibres, at most 4 per module (d3's blocks 8-15 one per module)
  Site_<name>.lean  its `biteOk` by `biteOk_of_shards` (V2-SITES-SIGN's pattern)
The assembly (`sitesOk` of the witness) is in lg00_emit_final.py.  Usage: imported by lg00_emit_final.py.
"""
import json, os, sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lg00_lean as LL          # noqa: E402
sys.path.insert(0, os.path.join(LL.REPO, "scripts", "certifier"))
sys.path.insert(0, os.path.join(LL.REPO, "scripts", "apost_sharp"))
import lg00_sites_emit as SE    # noqa: E402
import bite_sign as BS          # noqa: E402

KP = 4
SMALL, LARGE = ("b0", "b1", "d0", "b2"), ("d1", "b3", "d2", "d3")
L0 = 9
BLOCKS = 4                       # blocks of 2^L0 fibres per module (V2-SITES audit: memory accumulates)
OPENS = ("KAM", "KAM.Certificate", "KAM.CertificateSharp", "KAM.CertificateSharp.V2")   # not KAM.Sharp2.Examples (another biteData)


def sites_json():
    torus = "tpp" if LL.TREE == "TPP" else "tp"
    path = os.environ.get("LG00_SITES") or os.path.join(LL.REPO, "docs", "campaign", "studies", "v2-sites-data",
                                                         "sites_%s.json" % torus)
    return json.load(open(path))


def lit(q):
    q = F(q)
    return "(%d : ℚ)" % q.numerator if q.denominator == 1 else "(%d / %d : ℚ)" % (q.numerator, q.denominator)


def site_data(s):
    """per site: (b, c, E1, l, B, U or None), B for the large sites recomputed from the block bounds as
    lg00_sites_emit.kernel does (the bite theorem checks that B)."""
    gamma, kap, bw = SE.common(s)
    out = {}
    for name, v in s["sites"].items():
        if int(name[1]) >= KP:
            continue
        b, c, E1, l = F(v["b"]), F(v["c"]), F(v["E1"]), int(v["l"])
        if name in LARGE:
            d = BS.Data(bw[0][0] / kap, bw[0][1] / kap, gamma / kap, 2 * b, l, 8, E1)
            U = [SE.block_up_fast(d, L0, j * 2 ** L0) for j in range(2 ** (l - L0))]
            B = BS.up_digits(d.E1 * F(99225, 30000) + sum(U) + d.tailBound(), 7)
            assert F(B) / kap ** 2 * (gamma * b) ** 2 <= (F(31415, 10000) * c) ** 2, "blocks exceed c at %s" % name
            out[name] = (b, c, E1, l, F(B), U)
        else:
            out[name] = (b, c, E1, l, F(v["B"]), None)
    return gamma, kap, bw, out


def emit(root, write):
    """the site modules; `write(root, mod, imports, doc, body)` is lg00_emit_final.write."""
    s = sites_json()
    gamma, kap, bw, sd = site_data(s)
    files = []
    body = ["/-- The short reflected box of the sites (`neg`: the sites read `-ω*`). -/",
            "def lg00SiteBox : FreqBox := [(%s, %s), (%s, 0)]" % (lit(bw[0][0]), lit(bw[0][1]), lit(bw[1][0])), "",
            "/-- The last coordinate of the box, `|κ|` (positive). -/",
            "def lg00SiteKappa : ℚ := %s" % lit(kap), "",
            "/-- The Diophantine constant of the torus. -/",
            "def lg00SiteGamma : ℚ := %s" % lit(gamma)]
    for name in sorted(sd):
        b, c, E1, l, B, U = sd[name]
        body += ["", "/-- The bite witness at `%s`. -/" % name,
                 "def lg00Site_%s : BiteWit := ⟨%s, %d, 8, %s⟩" % (name, lit(E1), l, lit(B))]
    files.append(write(root, "SiteWits", ["KAM.CertificateSharp.V2.SiteShard"], "the certified sites' witnesses",
                       body))
    # the clock, and each direct site in a module of its own (a whole l = 10 bite reaches ~5 GB)
    files.append(write(root, "SiteClock", [LL.mod("Final.SiteWits")], "the clock of the sites' box",
                       ["theorem lg00_clock : clockOk lg00SiteBox lg00SiteKappa = true := by", "  decide +kernel"]))
    for name in SMALL:
        b, c, E1, l, B, U = sd[name]
        body = ["theorem lg00Bite_%s :" % name,
                "    biteOk lg00SiteBox lg00SiteKappa lg00SiteGamma %s %s lg00Site_%s = true := by" % (
                    lit(b), lit(c), name), "  decide +kernel"]
        files.append(write(root, "SiteS_" + name, [LL.mod("Final.SiteWits")], "the site `%s`, decided directly" % name,
                           body))
    # the large sites: data, blocks in modules of at most BLOCKS (late d3 blocks alone: kernel memory accumulates
    # across blocks in one process, V2-SITES audit), and the bite
    for name in LARGE:
        b, c, E1, l, B, U = sd[name]
        M = l - L0
        body = ["/-- The data of the bite at `%s`. -/" % name,
                "def lg00SiteD_%s : SdsData := biteData lg00SiteBox lg00SiteKappa lg00SiteGamma %s lg00Site_%s" % (
                    name, lit(b), name), "",
                "/-- The bounds of its blocks. -/", "def lg00SiteU_%s : List ℚ := [" % name]
        body += LL.wrap(", ".join(lit(x) for x in U) + "]", indent="  ")
        files.append(write(root, "SiteD_" + name, [LL.mod("Final.SiteWits")], "the data of the site `%s`" % name, body))
        groups, j = [], 0
        while j < 2 ** M:
            k = 1 if (name == "d3" and j >= 8) else BLOCKS
            groups.append(list(range(j, min(j + k, 2 ** M))))
            j += k
        kmods = []
        for g, blocks in enumerate(groups):
            body = []
            for j in blocks:
                body += ["theorem lg00SiteShard_%s_%d :" % (name, j),
                         "    shardOk lg00SiteD_%s %d (%d * 2 ^ %d) (lg00SiteU_%s.getD %d 0) = true := by" % (
                             name, L0, j, L0, name, j), "  decide +kernel", ""]
            kmods.append(LL.mod("Final.SiteK_%s_%d" % (name, g)))
            files.append(write(root, "SiteK_%s_%d" % (name, g), [LL.mod("Final.SiteD_" + name)],
                               "the site `%s`, blocks %d-%d" % (name, blocks[0], blocks[-1]), body[:-1]))
        cases = ["  · exact lg00SiteShard_%s_%d" % (name, j) for j in range(2 ** M)]
        body = ["theorem lg00Bite_%s :" % name,
                "    biteOk lg00SiteBox lg00SiteKappa lg00SiteGamma %s %s lg00Site_%s = true := by" % (
                    lit(b), lit(c), name),
                "  refine biteOk_of_shards (l₀ := %d) (M := %d) rfl lg00SiteU_%s (by decide +kernel)" % (L0, M, name),
                "    (by decide +kernel) (by decide +kernel) (fun j hj => ?_) (by decide +kernel) (by decide +kernel)",
                "  have hj' : j < %d := hj" % 2 ** M, "  interval_cases j"] + cases
        files.append(write(root, "Site_" + name, kmods + ["Mathlib.Tactic.IntervalCases"],
                           "the large site `%s`, by shards" % name, body))
    return files, dict(gamma=gamma, kappa=kap, bw=bw, sites=sd)
