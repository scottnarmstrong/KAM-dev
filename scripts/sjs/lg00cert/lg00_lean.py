#!/usr/bin/env python3
"""LG00-CERT: Lean source emitters for the LG00 certificate (untrusted tooling).

Every generated module follows AGENTS.md: copyright, `module`, `public import`s, docstring, `@[expose] public
section`, lines <= 100 characters, <= LINE_CAP lines.  Long rationals are named constants (`Coeffs`), written over
several lines as `(a + 10 ^ 60 * (b + ...)) / (...)`, and referenced by name in the `HamExpr` and in the jet literal,
so the jet bridge compares the same constants.
"""
import os, re
from fractions import Fraction as F

HEADER = """/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

"""
REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", ".."))
PKG = os.path.join(REPO, "applications", "lg00")    # the application package (D51): emitted modules go here
SH = "LG00"                                         # shared: chart, Hamiltonian, jet, kernel lemmas, model, formats
TREE = os.environ.get("LG00_TREE", "TP")            # the torus: TP = T' (Gamma'), TPP = T'' (Gamma'')
TR = SH + "." + TREE                                # the torus's module tree and namespace
NS = TR
SHARED = ("Format", "FormatK", "FormatQ", "Kernel", "Model", "Physical", "Ham", "Jet", "JetBridge", "Confinement",
          "ContFrac", "CFCertificate", "Frequency")


def mod(name):
    """the module of the former `KAM.LG00Cert.<name>`: shared under `LG00`, per torus under `LG00.<TREE>`."""
    if name == "Pilot.JetBridge":
        return SH + ".JetBridge"
    head = name.split(".")[0]
    if head in SHARED or re.fullmatch(r"(Coeffs|JetOps)\d+", head):
        return SH + "." + name
    return TR + "." + name
WIDTH = 100
LINE_CAP = 800
CHUNK = 90          # digits per line piece of a long integer (one literal up to 90 digits)


def module(imports, doc, body, ns=NS, opens=("KAM", "KAM.Certificate"), cap=LINE_CAP):
    """the text of a module; `body` is a list of lines (already <= WIDTH)."""
    out = HEADER + "".join("public import %s\n" % m for m in imports) + "\n/-!\n" + doc.strip() + "\n-/\n\n"
    out += "@[expose] public noncomputable section\n\nnamespace %s\n\n" % ns
    if opens:
        out += "open %s\n\n" % " ".join(opens)
    out += "\n".join(body) + "\n\nend %s\n" % ns
    for i, line in enumerate(out.split("\n")):
        assert len(line) <= WIDTH, "line %d too long (%d): %s" % (i + 1, len(line), line[:80])
    assert out.count("\n") <= cap, "module too long: %d lines" % out.count("\n")
    return out


def write(root, modname, text):
    path = os.path.join(root, *modname.split(".")) + ".lean"
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        f.write(text)
    return path


# ------------------------------------------------------------------------------------------------ numbers
def int_expr(z):
    """an integer as Lean source; long ones as nested `a + 10 ^ CHUNK * (...)` (each piece <= CHUNK digits)."""
    z = int(z)
    if len(str(abs(z))) <= CHUNK:
        return str(z) if z >= 0 else "(%d)" % z
    sgn = "-" if z < 0 else ""
    z = abs(z)
    parts = []
    while z:
        parts.append(z % 10 ** CHUNK)
        z //= 10 ** CHUNK
    e = str(parts[-1])
    for p in reversed(parts[:-1]):
        e = "(%d + 10 ^ %d * %s)" % (p, CHUNK, e) if e[0] != "(" else "(%d + 10 ^ %d * %s)" % (p, CHUNK, e)
    return "(%s%s)" % (sgn, e) if sgn else e


def rat_short(q):
    """a short rational literal, or None if too long for an inline literal."""
    q = F(q)
    s = str(q.numerator) if q.denominator == 1 else "%d / %d" % (q.numerator, q.denominator)
    if len(s) > 40:
        return None
    return "(%s : ℚ)" % s if (q < 0 or q.denominator != 1) else s


def rat_lines(q, indent="  "):
    """lines of a long rational: `((N : ℤ) : ℚ) / ((D : ℕ) : ℚ)`, N and D as nested `p0 + 10 ^ C * (p1 + ...)`
    (one piece per line), so the big arithmetic is on ℕ/ℤ (GMP in the kernel) and one ℚ division remains."""
    q = F(q)

    RC = 70

    def pieces(z):
        ps = []
        while z:
            ps.append(z % 10 ** RC)
            z //= 10 ** RC
        return ps or [0]

    def emit(z, ty):
        ps = pieces(abs(z))
        lines = [indent + "((%s(%d" % ("-" if z < 0 else "", ps[0])]
        for pc in ps[1:]:
            lines.append(indent + "  + 10 ^ %d * (%d" % (RC, pc))
        lines[-1] += ")" * len(ps) + " : %s) : ℚ)" % ty
        return lines
    return emit(q.numerator, "ℤ") + [indent + "/"] + emit(q.denominator, "ℕ")


class Coeffs:
    """the named long rationals: `name(q)` returns the Lean name (registering it) or an inline literal."""

    def __init__(self, prefix="lgC"):
        self.prefix, self.names, self.order = prefix, {}, []

    def __call__(self, q):
        q = F(q)
        s = rat_short(q)
        if s is not None:
            return s
        if q not in self.names:
            self.names[q] = "%s%d" % (self.prefix, len(self.order))
            self.order.append(q)
        return self.names[q]

    def body(self):
        out = []
        for q in self.order:
            out.append("def %s : ℚ :=" % self.names[q])
            out += rat_lines(q)
            out.append("")
        return out


# ------------------------------------------------------------------------------------------------ expressions
def key(k):
    return "[%s]" % ", ".join(str(int(x)) for x in k)


def hamexpr(e, C, depth=0):
    """a HamExpr 2 term from the adv_jet tuple format (const, action, cosMode, sinMode, add, mul, pow, sqrt)."""
    t = e[0]
    if t == "const":
        return "(.const %s)" % C(e[1])
    if t == "action":
        return "(.action %d)" % e[1]
    if t in ("cosMode", "sinMode"):
        return "(.%s %s)" % (t, key(e[1]))
    if t in ("add", "mul"):
        return "(.%s %s %s)" % (t, hamexpr(e[1], C, depth + 1), hamexpr(e[2], C, depth + 1))
    if t == "pow":
        return "(.pow %s %d)" % (hamexpr(e[1], C, depth + 1), e[2])
    if t == "sqrt":
        return "(.sqrt %s)" % hamexpr(e[1], C, depth + 1)
    raise ValueError(t)


def wrap(text, indent="  ", width=WIDTH):
    """break a long one-line term at spaces into lines of <= width (no token is split; `by decide +kernel` is kept
    on one line: a tactic continued on a less indented line ends the tactic block)."""
    out, line = [], indent
    text = text.replace("by decide +kernel", "by\x00decide\x00+kernel")
    for tok in text.split(" "):
        if len(line) + len(tok) + 1 > width and line.strip():
            out.append(line.rstrip())
            line = indent + "  "
        line += tok + " "
    if line.strip():
        out.append(line.rstrip())
    return [l.replace("\x00", " ") for l in out]


def slpop(o, C):
    t = o[0]
    if t == "const":
        im = C(o[2])
        return ".const %s %s %d" % (C(o[1]), im, int(o[3])) if int(o[3]) >= 0 else \
            ".const %s %s (%d)" % (C(o[1]), im, int(o[3]))
    if t == "action":
        return ".action %d" % o[1]
    if t == "char":
        return ".char %s" % key(o[1])
    if t in ("add", "mul"):
        return ".%s %d %d" % (t, o[1], o[2])
    if t in ("exp", "inv", "sqrt"):
        return ".%s %d" % (t, o[1])
    raise ValueError(t)
