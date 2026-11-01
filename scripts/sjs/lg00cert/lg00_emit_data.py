#!/usr/bin/env python3
"""LG00-CERT: emit the certificate data (`TorusCertificate 2 LGF`) as Lean modules (untrusted tooling).

Input: the final objects of an lg00_gen run (`lg00_gen.LAST`: the mirror certificate `c`, the jet, the advice books
of cfgFull / cfgLow).  Output modules under KAM/LG00Cert/Data/ (generated; each <= DATA_CAP lines of <= 100
characters): the embedding, the witnesses, the Gram and torsion inverses, the advice books, the parameters, and
`Data/Cert.lean` with `lg00Cert : TorusCertificate 2 LGF`.  Terms use KAM/LG00Cert/Format.lean (`tm`, `tr`).
Long lists are split into several definitions (`name_0 ++ name_1 ++ ...`) over several modules.
"""
import os
from fractions import Fraction as F

import lg00_lean as LL

DATA_CAP = 1400
TERMS_PER_DEF = 1200


def z(i):
    """an integer as a fast-elaborating Lean term: a numeral if >= 0, else `Int.negSucc m`."""
    i = int(i)
    return str(i) if i >= 0 else "(Int.negSucc %d)" % (-i - 1)


def zz(i):
    """the zigzag code (Format.lean `dz`): m >= 0 -> 2m, m < 0 -> -2m - 1."""
    i = int(i)
    return 2 * i if i >= 0 else -2 * i - 1


def fx(m):
    return "⟨%s⟩" % z(m)


def term(k, c):
    re, im = int(c[0]), int(c[1])
    k0 = k[0] if len(k) > 0 else 0
    k1 = k[1] if len(k) > 1 else 0
    if im == 0:
        return "tr %d %d %d" % (zz(k0), zz(k1), zz(re))
    return "tm %d %d %d %d" % (zz(k0), zz(k1), zz(re), zz(im))


def q(x, C):
    return C(F(x))


class Packer:
    """Distributes definitions over modules `<prefix><i>` of <= DATA_CAP lines; remembers each def's module."""

    def __init__(self, root, prefix, imports, doc, chain=False):
        self.root, self.prefix, self.imports, self.doc, self.chain = root, prefix, imports, doc, chain
        self.mods, self.cur, self.where = [], [], {}

    def add(self, name, lines):
        room = DATA_CAP - (200 if self.chain else 40)          # composites also import every leaf module
        if self.cur and len(self.cur) + len(lines) > room:
            self.flush()
        self.cur += lines + [""]
        self.where[name] = len(self.mods)

    def flush(self):
        if self.cur:
            self.mods.append(self.cur)
            self.cur = []

    def names(self):
        return ["%s%d" % (self.prefix, i) for i in range(len(self.mods))]

    def write(self, extra_imports=(), agg=None):
        """write the modules; with `agg`, more than 40 extra imports go through one aggregator module `agg`."""
        self.flush()
        out = []
        extra_imports = list(extra_imports)
        if agg is not None and len(extra_imports) > 40:
            out.append(LL.write(self.root, agg, LL.module(extra_imports, "%s: the leaf modules (generated)" % self.doc,
                                                          [], cap=DATA_CAP + 60)))
            extra_imports = [agg]
        for i, body in enumerate(self.mods):
            name = "%s%d" % (self.prefix, i)
            prev = ["%s%d" % (self.prefix, i - 1)] if (self.chain and i > 0) else []   # composites: chained
            out.append(LL.write(self.root, name, LL.module(list(self.imports) + list(extra_imports) + prev,
                                                          "%s, part %d (generated)" % (self.doc, i), body,
                                                          cap=DATA_CAP + 60)))
        return out


def term_list_defs(pk, name, terms, ty="List (CertKey × CC LGF)"):
    """definitions name_0, name_1, ... of the term list; returns the Lean expression of the whole list."""
    terms = list(terms)
    if not terms:
        return "[]"
    parts = []
    for i in range(0, len(terms), TERMS_PER_DEF):
        nm = "%s_%d" % (name, i // TERMS_PER_DEF)
        chunk = terms[i:i + TERMS_PER_DEF]
        lines = ["noncomputable def %s : %s := [" % (nm, ty)] + LL.wrap(", ".join(term(k, c) for k, c in chunk) + "]")
        pk.add(nm, lines)
        parts.append(nm)
    return " ++ ".join(parts) if len(parts) <= 4 else "(" + " ++ ".join(parts) + ")"


def poly_expr(pk, name, poly):
    return "⟨%s⟩" % term_list_defs(pk, name, poly)


def int_list(xs):
    """an integer list as `dzs [zigzag codes]`."""
    return "dzs [%s]" % ", ".join(str(zz(x)) for x in xs)


def layout(L):
    return "⟨%s, %s, %s, %d, %d⟩" % (LL.key(L.lo), "[%s]" % ", ".join(str(int(d)) for d in L.dims),
                                     "[%s]" % ", ".join(str(int(d)) for d in L.stride), int(L.width),
                                     int(L.blockRows))


INTS_PER_DEF = 900


def int_list_defs(pk, name, xs):
    """definitions of a long integer list in chunks; returns the Lean expression of the whole list."""
    xs = list(xs)
    if len(xs) <= 40:
        return int_list(xs)
    parts = []
    for i in range(0, len(xs), INTS_PER_DEF):
        nm = "%s_%d" % (name, i // INTS_PER_DEF)
        pk.add(nm, ["noncomputable def %s : List ℤ :=" % nm] + LL.wrap(int_list(xs[i:i + INTS_PER_DEF]), indent="  "))
        assert max(len(str(zz(x))) for x in xs[i:i + INTS_PER_DEF]) <= 90
        parts.append(nm)
    return parts[0] if len(parts) == 1 else "(" + " ++ ".join(parts) + ")"


def advice_def(pk, name, adv, leaf=None):
    """a PackedAdvice definition (in `pk`); each shard window of `rounded` is its own list, chunked into `leaf`."""
    leaf = leaf or pk
    wins = [int_list_defs(leaf, "%s_w%d" % (name, s), w) for s, w in enumerate(adv.rounded)]
    lines = ["noncomputable def %s : PackedAdvice where" % name, "  la := " + layout(adv.la), "  lb := " + layout(adv.lb),
             "  target := " + layout(adv.target), "  scale := %d" % int(adv.scale),
             "  outLog := %d" % int(adv.outLog), "  rounded :="]
    lines += LL.wrap("[" + ", ".join(wins) + "]", indent="    ")
    pk.add(name, lines)
    return name


def product_advice(pk, name, adv):
    """a ProductAdvice term: `.direct` or `.packed P rr ii ri ir` (four PackedAdvice definitions)."""
    if adv[0] == "direct":
        return ".direct"
    parts = [advice_def(pk, "%s_%s" % (name, tag), a) for tag, a in zip(("rr", "ii", "ri", "ir"), adv[2:6])]
    return ".packed %d %s" % (int(adv[1]), " ".join(parts))
