#!/usr/bin/env python3
"""LG00-CERT: emit the Gram and torsion stages as memoized products (untrusted tooling).

Every stage product `CertModel.mul W cfgLow key A B` (recorded by lg00_cert_gen.py: operands and result) is proved
in pieces (Kernel/PartMemo.lean, Kernel/DecodeChunks.lean):
  group   one shard group of real part q (groupOk)
  chunk   one decode chunk of real part q (chunkOk: target terms, remainder numerator, slot degrees)
  head    the rest of real part q (partHeadOk)
  part    real part q from its head and chunks (realPart_of_chunks; no kernel run)
  product the product from its groups and parts (mul_eq_of_parts: the final build)
The stages assemble the products:
  Gram     (Kernel/GramTwo.lean) the entries G_ab (a <= b), the entries of B G, gramCheck and checkGram
  Torsion  (Kernel/StageTwo.lean) the entries and the matrices of the ten product stages [4,0] .. [4,9]
Pieces are packed in emission (topological) order into modules <Tag>.T<i> of at most BIN estimated kernel seconds
(several kernel runs per module: the peak memory is the largest run's, the import cost is paid once); the literals
(results, chunks, stage matrices) are in data modules <Tag>.D<i>; the theorem modules are <Tag>.T<i>.
Usage: python3 -I lg00_emit_stage.py STATE.pkl gram|torsion [ROOT]
"""
import os, sys, pickle
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "scripts", "sjs", "lg00"))
sys.path.insert(0, os.path.join(ROOT, "scripts", "spin_orbit"))
import lg00_gen                  # noqa: E402,F401  (the mirror on the path, for unpickling)
import lg00_lean as LL           # noqa: E402
import lg00_emit_data as ED      # noqa: E402
import lg00_emit_oneop as EO     # noqa: E402
import sofx_model as M           # noqa: E402
import sofx_check as C           # noqa: E402
import sofx_packed as PK         # noqa: E402

ENV = os.environ.get
GROUP = int(ENV("LG00_GROUP", "1"))                  # shards per group (4 in the products of frozen modules)
CHUNK_SLOTS = int(ENV("LG00_CHUNK", "1500"))         # product slots per decode chunk
BIN = float(ENV("LG00_BIN", "30"))                   # estimated kernel seconds per module
LINES_MAX = 1250                         # body and import lines per packed module (cap 1400 with the header)
BIN_MAX = int(ENV("LG00_BIN_MAX", "16"))             # pieces per module
# cost model (kernel seconds; calibrated on the L = 20 run: product parts ran 2.5-3.1x the L = 8 values, residual and
# radius checks 5-9x, a product segment's final check 25 s; kernel memory accumulates over the declarations of a
# module, about 80 MB per kernel second, so BIN = 30 keeps a module near 4 GB charged)
C_SHARD = float(ENV("LG00_C_SHARD", "7.5"))
C_SLOT = float(ENV("LG00_C_SLOT", "0.0045"))
C_HEAD = float(ENV("LG00_C_HEAD", "4.5"))
C_PROD = float(ENV("LG00_C_PROD", "12"))
C_ENTRY = float(ENV("LG00_C_ENTRY", "3"))
FROZEN = ENV("LG00_FROZEN")                          # JSON {tag: {module index: [piece keys]}}: passed modules kept
MEMB = float(ENV("LG00_MEMB", "3.5"))                # memory weight (GB, above the import base) per module
GROUP_FROZEN = 4                                     # the group size of the products in frozen modules
# memory weights (GB of charged kernel memory, accumulated over the declarations of a module; L = 20 run)
M_SHARD, M_CHUNK, M_FINAL, M_SMALL, M_SEG = 1.2, 0.3, 2.0, 0.3, 1.2


def frozen_keys(tag):
    if not FROZEN:
        return set()
    import json
    return {k for ks in json.load(open(FROZEN)).get(tag, {}).values() for k in ks}


def frozen_gsize(tag):
    """the group size of each product with frozen group theorems (`_gsize` of LG00_FROZEN)."""
    if not FROZEN:
        return {}
    import json
    return json.load(open(FROZEN)).get("_gsize", {}).get(tag, {})

W_ = "lg00Cert.weight"
CFG = "lg00Cert.cfgLow"
PE = "lg00Cert.piEnc"
EMB = "lg00Cert.emb"
BASE = [LL.mod("Data.Cert"), LL.mod("FormatK"), LL.mod("FormatQ"),
        LL.mod("Kernel.DecodeChunks"), LL.mod("Kernel.Ranges")]


def kterm(k, v):
    assert len(k) == 2
    return "tk %d %d %d" % (ED.zz(k[0]), ED.zz(k[1]), ED.zz(v))


def by_decide(lines):
    """statement lines followed by `:= by decide +kernel` (on the last line if it fits)."""
    lines = list(lines)
    if len(lines[-1]) + len(" := by") <= LL.WIDTH:
        lines[-1] += " := by"
    else:
        lines.append("    := by")
    return lines + ["  decide +kernel"]


def nat_expr(n):
    """a natural number as a literal, or `nb [base-10^90 digits]` (FormatQ.lean) if long."""
    n = int(n)
    if len(str(n)) <= 90:
        return str(n)
    ds = []
    while n:
        ds.append(n % 10 ** 90)
        n //= 10 ** 90
    return "nb [%s]" % ", ".join(map(str, ds))


def rat_expr(q):
    """a rational as a short literal or `qb [digits] [digits]` (base 10^90, zigzag numerator; FormatQ.lean)."""
    q = F(q)
    s = LL.rat_short(q)
    if s is not None:
        return s

    def digits(n):
        ds = []
        while n:
            ds.append(n % 10 ** 90)
            n //= 10 ** 90
        return ds or [0]
    return "qb %s %s" % ("[" + ", ".join(map(str, digits(ED.zz(q.numerator)))) + "]",
                         "[" + ", ".join(map(str, digits(q.denominator))) + "]")


def forall_lt(n, proofs):
    assert len(proofs) == n and n in (1, 2, 4)
    return "(forall_lt_%s %s)" % ({1: "one", 2: "two", 4: "four"}[n], " ".join(proofs))


class Stage:
    def __init__(self, S, root, tag):
        self.S, self.root, self.tag = S, root, tag
        self.ns = LL.mod(tag)
        c = S["c"]
        self.c = c
        self.B = c.B
        self.W = c.weight
        self.pe = c.piEnc
        self.adv = {tuple(k): a for k, a in S["advice"]["cfgLow"]}
        self.rec = S["stage"]["cfgLow"]
        imps = [LL.mod("FormatK"), LL.mod("FormatQ"), LL.mod("Data.Cert"),
                LL.mod("Kernel.DecodeChunks")]
        # leaves (term lists, independent) in V<i>; composites (models, chunks, matrices) in chained D<i>
        self.leaf = ED.Packer(root, self.ns + ".V", imps, "# LG00 %s stage literals: term lists" % tag)
        self.data = ED.Packer(root, self.ns + ".D", imps, "# LG00 %s stage literals (products, chunks, matrices)"
                              % tag, chain=True)
        self.pieces = []          # (key, kind, cost, data names, piece deps, extra imports, body)
        self.mem = {}             # piece key -> memory weight (GB)
        self.frozen = frozen_keys(tag)
        self.gsize = frozen_gsize(tag)
        self.files, self.mods = [], []

    # ---- literals
    def model_def(self, name, m):
        expr = "⟨%s, ⟨%s⟩, %s⟩" % (ED.z(m.deg), ED.term_list_defs(self.leaf, name + "t", m.poly), ED.fx(m.rad))
        self.data.add(name, ["noncomputable def %s : CertModel LGF :=" % name] + LL.wrap(expr, indent="  "))
        return name

    def matrix_def(self, name, mat):
        """a model matrix literal from entry definitions; returns (name, entry data names)."""
        names = [[self.model_def("%s_%d_%d" % (name, i, j), m) for j, m in enumerate(row)] for i, row in enumerate(mat)]
        self.data.add(name, ["noncomputable def %s : ModelMatrix LGF :=" % name] +
                      LL.wrap("[" + ", ".join("[" + ", ".join(r) + "]" for r in names) + "]", indent="  "))
        return name, [x for r in names for x in r]

    def part_terms(self, name, terms):
        terms = list(terms)
        parts = []
        for i in range(0, len(terms), ED.TERMS_PER_DEF):
            nm = "%s_%d" % (name, i // ED.TERMS_PER_DEF)
            self.leaf.add(nm, ["noncomputable def %s : List (CertKey × ℤ) := [" % nm] +
                          LL.wrap(", ".join(kterm(k, v) for k, v in terms[i:i + ED.TERMS_PER_DEF]) + "]"))
            parts.append(nm)
        return "[]" if not parts else (parts[0] if len(parts) == 1 else "(" + " ++ ".join(parts) + ")")

    # ---- pieces
    def piece(self, key, kind, cost, data, deps, body, extra=(), mem=None):
        self.pieces.append((key, kind, cost, list(data), list(deps), list(extra), body))
        self.mem[key] = mem if mem is not None else (M_FINAL if kind == "decide" and cost >= C_PROD else M_SMALL)
        return key

    def chunked_part(self, pid, cfg, key, q, P, adv, Apoly, Bpoly, ctx, extra=()):
        """real part q in chunks; returns (Lean term of the part, theorem, data names, piece)."""
        comb = PK.combined(adv)
        degs = PK.slotDegs(adv)
        box = PK.InBox(adv)
        D = max(degs)
        num, den = self.W.w.numerator, self.W.w.denominator
        hi_in, hi_out = 1 << adv.scale, 1 << (adv.outLog + 1)
        n = len(comb)
        assert n == PK.prodLen(adv)
        cnames, cthms, pcs, lo = [], [], [], 0
        while lo < n:
            ln = min(CHUNK_SLOTS, n - lo)
            T = [(PK.prodKey(adv.la, adv.lb, i), comb[i]) for i in range(lo, lo + ln) if comb[i] != 0]
            r = sum((hi_in if box(i) else hi_out) * num ** degs[i] * den ** (D - degs[i]) for i in range(lo, lo + ln))
            ci = len(cnames)
            cn = "lg00%sCh_%s_%d_%d" % (self.tag, pid, q, ci)
            tl = self.part_terms(cn + "t", T)
            self.data.add(cn, ["noncomputable def %s : Chunk :=" % cn] +
                          LL.wrap("(%d, %s, %s)" % (ln, tl, nat_expr(r)), indent="  "))
            cthm = "lg00%sCk_%s_%d_%d" % (self.tag, pid, q, ci)
            body = ["theorem %s :" % cthm] + by_decide(LL.wrap("chunkOk %s %s %s %d %d %d %s = true" % (
                cfg, W_, LL.key(key), q, D, lo, cn), indent="    "))
            pcs.append(self.piece("C%s_%d_%d" % (pid, q, ci), "chunk", C_SLOT * ln, [cn], [], body, list(extra),
                                  mem=M_CHUNK * ln / 1500))
            cnames.append(cn)
            cthms.append(cthm)
            lo += ln
        cs = "[" + ", ".join(cnames) + "]"
        hthm = "lg00%sHd_%s_%d" % (self.tag, pid, q)
        body = ["theorem %s :" % hthm] + LL.wrap("partHeadOk %s %s" % (cfg, LL.key(key)), indent="    ") + \
            LL.wrap(Apoly, indent="      ") + LL.wrap(Bpoly, indent="      ") + \
            by_decide(LL.wrap("%d %d %d %d (chunksLen %s) = true" % (q, P, D, degs.index(D), cs),
                              indent="      "))
        pcs.append(self.piece("H%s_%d" % (pid, q), "head", C_HEAD, list(ctx) + cnames, [], body, list(extra)))
        part = "chunksPart %s %d %d %s" % (W_, P, D, cs)
        rthm = "lg00%sPrt_%s_%d" % (self.tag, pid, q)
        chain = "ChunksOk.nil"
        for t in reversed(cthms):
            chain = "(ChunksOk.cons %s %s)" % (t, chain)
        body = ["theorem %s :" % rthm] + LL.wrap("realPart %s %s %s" % (W_, cfg, LL.key(key)), indent="    ") + \
            LL.wrap(Apoly, indent="      ") + LL.wrap(Bpoly, indent="      ") + \
            LL.wrap("%d = some (%s) :=" % (q, part), indent="      ") + \
            LL.wrap("realPart_of_chunks %s %s" % (hthm, chain), indent="  ")
        pk = self.piece("R%s_%d" % (pid, q), "part", 0.2, list(ctx) + cnames, list(pcs), body, list(extra))
        return "(%s)" % part, rthm, cnames, pk

    def dec(self, key, thm, stmt, cost, data=(), deps=(), extra=()):
        """a standalone `decide +kernel` theorem as its own piece (one heavy kernel run per declaration: the
        kernel's allocations count towards the declaration's heartbeats)."""
        body = ["theorem %s :" % thm] + by_decide(LL.wrap(stmt, indent="    "))
        return self.piece(key, "decide", cost, list(data), list(deps), body, list(extra))

    def parts(self, pid, cfg, key, adv, Apoly, Bpoly, apoly, bpoly, ctx=(), extra=()):
        """the shard groups and chunked real parts of a packed product (`cfg`, `key`: the Lean config and key;
        `adv`: its advice; `Apoly`, `Bpoly`: the Lean operand polynomials, `apoly`, `bpoly` their values).
        Returns None unless packed with nonconstant factors, else a dict: the Lean arguments `G`, `R`, `hcov`,
        `hg`, `hR` (theorem names only: every decide is a theorem of its own), the piece keys `deps` and the data
        names `data`."""
        if adv is None or adv[0] != "packed" or M.isConst(apoly) or M.isConst(bpoly):
            return None
        _, P, rr, ii, ri, ir = adv
        ma, mb = PK.toMants(self.B, P, apoly), PK.toMants(self.B, P, bpoly)
        xs = [ma[0], ma[1], ma[0], ma[1]]
        ys = [mb[0], mb[1], mb[1], mb[0]]
        advs = [rr, ii, ri, ir]
        groups, gproofs, rnames, rproofs, deps, rdata, covs = [], [], [], [], [], [], []
        Apoly, Bpoly = "(%s)" % Apoly, "(%s)" % Bpoly
        ops = "%s\n%s" % (Apoly, Bpoly)
        for q in range(4):
            ns_q = EO.nshards(advs[q])
            empty = not xs[q] or not ys[q]
            gsz = self.gsize.get(pid, GROUP)
            gs = [list(range(ns_q))] if empty else [list(range(x, min(x + gsz, ns_q))) for x in range(0, ns_q, gsz)]
            groups.append(gs)
            gl_q = "[" + ", ".join(LL.key(g) for g in gs) + "]"
            cv = "lg00%sCv_%s_%d" % (self.tag, pid, q)
            deps.append(self.dec("Cv%s_%d" % (pid, q), cv, "coverOk %s %s %d %s = true" % (cfg, LL.key(key), q, gl_q),
                                 0.3, ctx, (), extra))
            covs.append(cv)
            names = []
            for gi, g in enumerate(gs):
                gthm = "lg00%sPg_%s_%d_%d" % (self.tag, pid, q, gi)
                body = ["theorem %s :" % gthm] + LL.wrap("groupOk %s %s" % (cfg, LL.key(key)), indent="    ") + \
                    LL.wrap(Apoly, indent="      ") + LL.wrap(Bpoly, indent="      ") + \
                    ["      %d %s = true := by" % (q, LL.key(g)), "  decide +kernel"]
                deps.append(self.piece("G%s_%d_%d" % (pid, q, gi), "group", C_HEAD if empty else C_SHARD * len(g),
                                       list(ctx), [], body, list(extra), mem=M_SMALL if empty else M_SHARD * len(g)))
                names.append(gthm)
            chain = "AllP.nil"
            for nm in reversed(names):
                chain = "(AllP.cons %s %s)" % (nm, chain)
            gproofs.append("AllP.mem " + chain)
            if empty:
                rthm = "lg00%sPrt_%s_%d" % (self.tag, pid, q)
                body = ["theorem %s :" % rthm] + LL.wrap("realPart lg00Cert.weight %s %s" % (cfg, LL.key(key)),
                                                         indent="    ") + \
                    LL.wrap(Apoly, indent="      ") + LL.wrap(Bpoly, indent="      ") + \
                    ["      %d = some ([], 0) := by" % q, "  decide +kernel"]
                deps.append(self.piece("R%s_%d" % (pid, q), "part", C_HEAD, list(ctx), [], body, list(extra)))
                rnames.append("([], 0)")
                rproofs.append(rthm)
                continue
            rn, rthm, cn, pk = self.chunked_part(pid, cfg, key, q, P, advs[q], Apoly, Bpoly, ctx, extra)
            deps.append(pk)
            rnames.append(rn)
            rdata += cn
            rproofs.append(rthm)
        gl = "![" + ", ".join("[" + ", ".join(LL.key(g) for g in gs) + "]" for gs in groups) + "]"
        return dict(G=gl, R="![%s]" % ", ".join(rnames), hcov="(forall_fin4 %s)" % " ".join(covs),
                    hg="(forall_fin4 %s)" % " ".join("(%s)" % g for g in gproofs),
                    hR="(forall_fin4 %s)" % " ".join(rproofs), deps=deps, data=rdata)

    def parts_args(self, d):
        """the Lean arguments (G := ..) (R := ..) hcov hg hR as lines."""
        return (LL.wrap("(G := %s)" % d["G"], indent="    ") + LL.wrap("(R := %s)" % d["R"], indent="    ") +
                LL.wrap(d["hcov"], indent="    ") + LL.wrap(d["hg"], indent="    ") + LL.wrap(d["hR"], indent="    "))

    def product(self, pid, key, Aexpr, Bexpr, ctx=()):
        """the pieces of one stage product (`ctx`: data definitions the operands read); returns (theorem, result
        def, piece key)."""
        a, b, r = self.rec[tuple(key)]
        Aexpr, Bexpr = "(%s)" % Aexpr, "(%s)" % Bexpr
        mname = self.model_def("lg00%sPm_%s" % (self.tag, pid), r)
        thm = "lg00%sP_%s" % (self.tag, pid)
        stmt = ["    CertModel.mul %s %s %s" % (W_, CFG, LL.key(key))] + LL.wrap(Aexpr, indent="      ") + \
            LL.wrap(Bexpr, indent="      ")
        head = ["theorem %s :" % thm] + stmt + ["      = %s :=" % mname]
        d = self.parts(pid, CFG, key, self.adv.get(tuple(key)), "%s.poly" % Aexpr, "%s.poly" % Bexpr, a.poly,
                       b.poly, ctx)
        if d is None:
            body = head + ["  CertModel.eq_of_segBeq (by decide +kernel)"]
            pk = self.piece("M%s" % pid, "product", C_PROD, [mname] + list(ctx), [], body)
            return thm, mname, pk
        vthm = "lg00%sPv_%s" % (self.tag, pid)
        vk = self.dec("V%s" % pid, vthm, "((mulParts %s %s %s %s %s %s).map fun x => x.segBeq %s) = some true" % (
            W_, CFG, LL.key(key), Aexpr, Bexpr, d["R"], mname), C_PROD, [mname] + d["data"] + list(ctx))
        body = head + ["  mul_eq_of_parts"] + self.parts_args(d) + ["    " + vthm]
        pk = self.piece("M%s" % pid, "product", 0.3, [mname] + d["data"] + list(ctx), d["deps"] + [vk], body)
        return thm, mname, pk

    # ---- modules
    def flush(self):
        """pack the pieces into modules T<i> and write them with the data modules. Modules listed in LG00_FROZEN
        (already passed) keep their number and pieces; the other pieces are packed, in order, into the free numbers."""
        self.files += self.leaf.write()
        self.files += self.data.write(extra_imports=self.leaf.names(), agg=self.ns + ".VAll")
        where = self.data.where
        dmod = lambda n: "%s%d" % (self.data.prefix, where[n])
        frozen = {}
        if FROZEN:
            import json
            frozen = {int(k): v for k, v in json.load(open(FROZEN)).get(self.tag, {}).items()}
        bykey = {p[0]: p for p in self.pieces}
        taken = {k for ks in frozen.values() for k in ks}
        assert taken <= set(bykey), "frozen pieces missing: %s" % sorted(taken - set(bykey))[:5]
        bins = {i: [bykey[k] for k in ks] for i, ks in frozen.items()}
        free = (i for i in range(10 ** 6) if i not in bins)
        cur, cost, mem, nl = [], 0.0, 0.0, 0
        for p in self.pieces:
            if p[0] in taken:
                continue
            m = self.mem.get(p[0], M_SMALL)
            pl = len(p[6]) + 1 + len({dmod(n) for n in p[3]}) + len(p[4]) + len(p[5])   # body and imports
            if cur and (cost + p[2] > BIN or mem + m > MEMB or len(cur) >= BIN_MAX or nl + pl > LINES_MAX):
                bins[next(free)] = cur
                cur, cost, mem, nl = [], 0.0, 0.0, 0
            cur.append(p)
            cost += p[2]
            mem += m
            nl += pl
        if cur:
            bins[next(free)] = cur
        home = {}
        for bi in bins:
            for p in bins[bi]:
                home[p[0]] = "%s.T%d" % (self.ns, bi)
        for bi in sorted(bins):
            bn = bins[bi]
            mod = "%s.T%d" % (self.ns, bi)
            imps = set()
            for p in bn:
                imps |= {dmod(n) for n in p[3]}
                imps |= {home[d] for d in p[4] if home[d] != mod}
                imps |= set(p[5])
            body = []
            for p in bn:
                body += p[6] + [""]
            if len(body) > LINES_MAX + 100:
                raise SystemExit("module %s too long: pieces %s" % (mod, [(p[0], p[1], len(p[6])) for p in bn]))
            kinds = sorted(set(p[1] for p in bn))
            doc = "# LG00 %s stage, module %d (generated)\n\n" % (self.tag, bi) + "\n".join(LL.wrap(
                "Pieces: " + ", ".join("%s (%s)" % (p[0], p[1]) for p in bn) + ".", indent=""))
            self.files.append(LL.write(self.root, mod, LL.module(
                BASE + sorted(imps), doc, body[:-1], opens=("KAM", "KAM.Certificate"), cap=1400)))
            self.mods.append((mod, ",".join(kinds), sum(p[2] for p in bn)))
        return home


def emit_gram(S, root):
    st = Stage(S, root, "Gram")
    c = st.c
    two = [LL.mod("Kernel.GramTwo")]

    def dka(i, j):
        return "dkAngleModel 2 %s %s %s %d %d" % (EMB, W_, PE, i, j)

    def dkp(i, j):
        return "dkActionModel 2 %s %s %s %d %d" % (EMB, W_, PE, i, j)
    E = {}
    for (a, b) in ((0, 0), (0, 1), (1, 1)):
        ths, ms, models, pks = [], [], [], []
        for r in range(4):
            key = (3, 0, a, b, r)
            A = dka(r, a) if r < 2 else dkp(r - 2, a)
            Bx = dka(r, b) if r < 2 else dkp(r - 2, b)
            th, mn, pk = st.product("e%d%d_%d" % (a, b, r), key, A, Bx)
            ths.append(th)
            ms.append(mn)
            pks.append(pk)
            models.append(st.rec[key][2])
        Em = M.modelSum(st.B, st.W, st.pe, models)
        en = st.model_def("lg00GramE_%d_%d" % (a, b), Em)
        E[(a, b)] = en
        body = ["theorem lg00GramEq_%d_%d :" % (a, b)] + LL.wrap(
            "gramEntryModel 2 %s %s %s %s %d %d = %s :=" % (EMB, W_, CFG, PE, a, b, en), indent="    ") + \
            LL.wrap("gramEntryModel_two_eq %s" % " ".join(ths), indent="  ") + ["    (by decide +kernel)"]
        st.piece("GE%d_%d" % (a, b), "entry", C_ENTRY, ms + [en], pks, body, two)
    Ens = [E[(0, 0)], E[(0, 1)], E[(1, 1)]]
    Gm = "[[%s, %s], [%s, %s]]" % (E[(0, 0)], E[(0, 1)], E[(0, 1)], E[(1, 1)])
    T = {}
    for i in range(2):
        for j in range(2):
            ths, ms, models, pks = [], [], [], []
            for k in range(2):
                key = (3, 1, i, j, k)
                A = "CertModel.mk 0 (gramInvPoly lg00Cert.gramInv %d %d) (CertArith.ofInt 0)" % (i, k)
                Bx = "modelMatrixEntry %s %d %d" % (Gm, k, j)
                th, mn, pk = st.product("t%d%d_%d" % (i, j, k), key, A, Bx, ctx=Ens)
                ths.append(th)
                ms.append(mn)
                pks.append(pk)
                models.append(st.rec[key][2])
            Tm = M.toDeg(st.B, st.W, st.pe, 0, M.modelSum(st.B, st.W, st.pe, models))
            tn = st.model_def("lg00GramT_%d_%d" % (i, j), Tm)
            T[(i, j)] = tn
            body = ["theorem lg00GramTq_%d_%d :" % (i, j),
                    "    gramBGModel 2 lg00Cert.gramInv"] + LL.wrap(Gm, indent="      ") + [
                    "      %s %s %s %d %d = %s :=" % (W_, CFG, PE, i, j, tn)] + \
                LL.wrap("gramBGModel_two_eq %s" % " ".join(ths), indent="  ") + ["    (by decide +kernel)"]
            st.piece("GT%d_%d" % (i, j), "entry", C_ENTRY, ms + [tn] + Ens, pks, body, two)
    d, bb = c._gram
    body = ["/-- The certified `(δ, β)` of the Gram check (generated). -/",
            "noncomputable def lg00GramDB : LGF × LGF :=",
            "  (%s, %s)" % (ED.fx(d), ED.fx(bb)),
            "",
            "theorem lg00GramCheck :",
            "    gramCheck 2 %s lg00Cert.gramInv %s %s %s" % (EMB, W_, CFG, PE),
            "      (lg00Cert.params.σB - lg00Cert.params.μ) = some lg00GramDB :=",
            "  gramCheck_two_of lg00GramEq_0_0 lg00GramEq_0_1 lg00GramEq_1_1",
            "    lg00GramTq_0_0 lg00GramTq_0_1 lg00GramTq_1_0 lg00GramTq_1_1",
            "    (by decide +kernel) (by decide +kernel)",
            "",
            "theorem lg00_checkGram : checkGram lg00Cert = true :=",
            "  checkGram_of_gramCheck lg00GramCheck"]
    st.piece("GramCheck", "final", C_ENTRY, [T[k] for k in T],
             ["GE%d_%d" % k for k in ((0, 0), (0, 1), (1, 1))] + ["GT%d_%d" % k for k in T], body, two)
    st.flush()
    return st


# the ten torsion stages (KAM/CertificateSharp/Kernel/Stage.lean, torsionModels_eq_of_stages) at n = 2
L_ = "dkModels 2 %s %s %s" % (EMB, W_, PE)
GI = "gramInvModels 2 lg00Cert.gramInv lg00TEps"
DL = "dkwModels 2 %s lg00Cert.freqBox lg00Cert.params.s %s %s %s" % (EMB, W_, CFG, PE)
STAGES = [
    (0, 4, 2, 2, L_, GI),
    (1, 2, 4, 2, "modelMatTranspose (2 + 2) 2 (%s)" % DL, L_),
    (2, 2, 4, 2, "modelMatTranspose (2 + 2) 2 (%s)" % L_, DL),
    (3, 2, 2, 2, GI, "modelMatAdd %s %s 2 2 lg00TS1 lg00TS2" % (W_, PE)),
    (4, 2, 2, 2, "lg00TS3", GI),
    (5, 4, 2, 2, DL, GI),
    (6, 4, 2, 2, L_, "modelMatNeg 2 2 lg00TS4"),
    (7, 4, 4, 2, "dxhModels 2 lg00TMs", "modelMatOmega 2 2 lg00TS0"),
    (8, 2, 4, 2, "modelMatTranspose (2 + 2) 2 (modelMatOmega 2 2 lg00TS0)",
     "modelMatOmega 2 2 (modelMatAdd %s %s (2 + 2) 2 lg00TS7 (modelMatNeg (2 + 2) 2 (modelMatOmega 2 2 "
     "(modelMatAdd %s %s (2 + 2) 2 lg00TS5 lg00TS6))))" % (W_, PE, W_, PE)),
    (9, 1, 4, 2, "d1Models 2 lg00TMs", "modelMatOmega 2 2 lg00TS0"),
]


def emit_torsion(S, root):
    st = Stage(S, root, "Torsion")
    c = st.c
    two = [LL.mod("Kernel.StageTwo")]
    eps = C.gramInvRadius(st.B, c._gram)
    st.data.add("lg00TEps", ["/-- The radius of the Gram inverse models (`gramInvRadius` of the Gram check). -/",
                             "noncomputable def lg00TEps : LGF := %s" % ED.fx(eps)])
    # the jet slots read by the torsion, from the cfgLow ledger (equal to the chain's: Torsion/Inputs)
    slots = C.torsionSlots(2, c.jet)
    ms = [S["pairs"]["cfgLow"][i][0] for i in slots]
    mnames = [st.model_def("lg00TMs_%d" % i, m) for i, m in enumerate(ms)]
    st.data.add("lg00TMs", ["/-- The jet models read by the torsion (`torsionSlots`; from the cfgLow ledger). -/",
                            "noncomputable def lg00TMs : List (CertModel LGF) :="] +
                LL.wrap("[" + ", ".join(mnames) + "]", indent="  "))
    base = ["lg00TEps", "lg00TMs"] + mnames
    done = []                     # stage literal names available to later stages
    for (s, r, m, cc, A, Bx) in STAGES:
        mat, epk, ent_data = [], [], []
        for i in range(r):
            row = []
            for j in range(cc):
                ths, pms, models, pks = [], [], [], []
                for k in range(m):
                    key = (4, s, i, j, k)
                    th, mn, pk = st.product("s%d_%d%d_%d" % (s, i, j, k), key, "modelMatrixEntry (%s) %d %d" % (A, i, k),
                                            "modelMatrixEntry (%s) %d %d" % (Bx, k, j), ctx=base + done)
                    ths.append(th)
                    pms.append(mn)
                    pks.append(pk)
                    models.append(st.rec[key][2])
                row.append((M.toDeg(st.B, st.W, st.pe, 0, M.modelSum(st.B, st.W, st.pe, models)), ths, pms, pks))
            mat.append(row)
        name, entries = st.matrix_def("lg00TS%d" % s, [[e[0] for e in row] for row in mat])
        for i in range(r):
            for j in range(cc):
                _, ths, pms, pks = mat[i][j]
                body = ["theorem lg00TE_%d_%d_%d :" % (s, i, j)] + LL.wrap(
                    "matMulEntry %s %s %s [4, %d] %s (%s) (%s) %d %d = modelMatrixEntry %s %d %d :=" % (
                        W_, CFG, PE, s, "(2 + 2)" if m == 4 else str(m), A, Bx, i, j, name, i, j), indent="    ") + \
                    LL.wrap("matMulEntry_eq_of_list (ps := [%s]) (by decide +kernel)" % ", ".join(pms), indent="  ") + \
                    LL.wrap(forall_lt(m, ths), indent="    ") + ["    (by decide +kernel)"]
                epk.append(st.piece("E%d_%d_%d" % (s, i, j), "entry", C_ENTRY, pms + [name] + entries + base + done,
                                    pks, body, two))
        rows = [forall_lt(cc, ["lg00TE_%d_%d_%d" % (s, i, j) for j in range(cc)]) for i in range(r)]
        body = ["theorem lg00TStage_%d :" % s] + LL.wrap(
            "modelMatMul %s %s %s [4, %d] %s %s %s (%s) (%s) = %s :=" % (
                W_, CFG, PE, s, "(2 + 2)" if r == 4 else str(r), "(2 + 2)" if m == 4 else str(m), str(cc), A, Bx,
                name), indent="    ") + [
            "  modelMatMul_eq_of_entries _ _ _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)"] + \
            LL.wrap(forall_lt(r, rows), indent="    ")
        st.piece("S%d" % s, "stage", C_ENTRY, [name] + entries + base + done, epk, body, two)
        done += [name] + entries
    st.flush()
    # check the recomputed stages against the mirror's torsion matrix
    return st


if __name__ == "__main__":
    S = pickle.load(open(sys.argv[1], "rb"))
    root = sys.argv[3] if len(sys.argv) > 3 else LL.PKG
    st = {"gram": emit_gram, "torsion": emit_torsion}[sys.argv[2]](S, root)
    kinds = {}
    for _, k, _ in st.mods:
        kinds[k] = kinds.get(k, 0) + 1
    print("%d files, %d theorem modules, est. %.0f kernel s; %s" % (len(st.files), len(st.mods),
                                                                     sum(x[2] for x in st.mods), kinds))
    with open(os.path.join(os.path.dirname(sys.argv[1]), "stage_%s.txt" % sys.argv[2]), "w") as f:
        for m, k, cst in st.mods:
            f.write("%s %s %.1f\n" % (m, k, cst))
