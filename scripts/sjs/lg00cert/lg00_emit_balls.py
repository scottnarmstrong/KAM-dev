#!/usr/bin/env python3
"""LG00-CERT: emit the disc-pass checkpoints and their chunk theorems (untrusted tooling).

Input: the exact balls of every slot (scripts/sjs/lg00cert/BallsDump.lean, Lean's compiled evaluation of the landed
pass on the literal jet), and the jet's op-chunk size (lg00_emit_jet.OPS_PER_DEF; ball chunk i = lg00Ops<i>).
Output (KAM/LG00Cert/Balls/):
  N<i>.lean   leaf modules: the new balls of chunk i (newest first), in parts lg00BN<i>_<p>
  Acc.lean    lg00BallNew<i> and the accumulators lg00BallAcc<i+1> := lg00BallNew<i> ++ lg00BallAcc<i>
  T<i>.lean   theorem lg00Balls<i>: ballsRev ... (200 i) lg00BallAcc<i> lg00Ops<i> = some lg00BallAcc<i+1>
  All.lean    the chained pass, `lg00Jet.prog.balls ... = some lg00BallAcc<N>.reverse`, and checkHamBounds
Usage: python3 -I lg00_emit_balls.py BALLS.txt OPS_PER_DEF [ROOT]
"""
import os, sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, HERE)
import lg00_lean as LL          # noqa: E402
import lg00_emit_data as ED     # noqa: E402

NSB = LL.mod("Balls")
ARGS = "slpBallPrec 2 lg00Cert.weightH lg00Cert.centre lg00Cert.radius lg00Cert.expOrder"
DOM = LL.mod("Data.Cert")               # the module of the domain
SLP = ("lg00SlpBalls", "lg00Jet.prog.balls 2 lg00Cert.weightH lg00Cert.centre lg00Cert.radius lg00Cert.expOrder")
BOX = "--box" in sys.argv               # LG00-T2: the box polydisc of checkBoxDeriv (run with LG00_TREE=Box)
if BOX:
    ARGS = "slpBallPrec 2 lg00ConfBox.weight lg00ConfBox.centre lg00ConfBox.radius 30"
    DOM = "LG00.Box.Data"
    SLP = ("lg00BoxSlpBalls", "lg00Jet.prog.balls 2 lg00ConfBox.weight lg00ConfBox.centre lg00ConfBox.radius 30")
BALLS_PER_DEF = 120


def read_balls(path):
    out = []
    for line in open(path):
        if line.startswith("B "):
            v = [int(x) for x in line.split()[1:]]
            out.append(tuple(F(v[2 * i], v[2 * i + 1]) for i in range(3)))
        elif line.startswith("NONE"):
            raise SystemExit("the disc pass failed")
    return out


def qlit(q, C):
    q = F(q)
    d = q.denominator
    if d & (d - 1) == 0:
        e = d.bit_length() - 1
        s = "qe %d %d" % (ED.zz(q.numerator), e)
    else:
        s = "qz %d %d" % (ED.zz(q.numerator), d)
    if max(len(t) for t in s.split()) <= 96:
        return s
    return "qb %s %s" % (digits90(ED.zz(q.numerator)), digits90(d))


def digits90(z):
    ds = []
    while True:
        ds.append(z % 10 ** 90)
        z //= 10 ** 90
        if not z:
            break
    return "[%s]" % ", ".join(str(x) for x in ds)


def ball(b, C):
    return "(⟨%s, %s⟩, %s)" % (qlit(b[0], C), qlit(b[1], C), qlit(b[2], C))


def wrap2(text):
    return LL.wrap(text, indent="  ")


def emit(balls_path, per, root):
    balls = read_balls(balls_path)
    n = len(balls)
    nch = (n + per - 1) // per
    N_CHUNKS[0] = nch
    C = LL.Coeffs("lgB")
    leaf = ED.Packer(root, NSB + ".N", [LL.mod("FormatQ"), NSB + ".BCoeffs"],
                     "# LG00 disc-pass checkpoints (new balls)")
    news = []
    for i in range(nch):
        chunk = balls[i * per:(i + 1) * per][::-1]                  # newest first
        parts = []
        for p in range(0, len(chunk), BALLS_PER_DEF):
            nm = "lg00BN%d_%d" % (i, p // BALLS_PER_DEF)
            leaf.add(nm, ["noncomputable def %s : List (CC ℚ × ℚ) := [" % nm] +
                     wrap2(", ".join(ball(b, C) for b in chunk[p:p + BALLS_PER_DEF]) + "]"))
            parts.append(nm)
        news.append(" ++ ".join(parts))
    files = [LL.write(root, NSB + ".BCoeffs", LL.module(["Mathlib.Data.Rat.Defs"],
                                                       "# LG00 disc pass: long rationals (generated)", C.body(),
                                                       opens=(), cap=1460))]
    files += leaf.write()
    acc = ["/-- The landed disc pass on the certificate's domain (the chunk theorems' function). -/",
           "abbrev lg00BR : ℕ → List (CC ℚ × ℚ) → List SlpOp → Option (List (CC ℚ × ℚ)) :=",
           "  ballsRev %s" % ARGS, "",
           "/-- The empty accumulator; `lg00BallAcc<i+1>` adds the new balls of chunk `i`. -/",
           "noncomputable def lg00BallAcc0 : List (CC ℚ × ℚ) := []"]
    for i in range(nch):
        acc += ["", "noncomputable def lg00BallNew%d : List (CC ℚ × ℚ) :=" % i] + LL.wrap(news[i], indent="  ")
        acc += ["noncomputable def lg00BallAcc%d : List (CC ℚ × ℚ) :=" % (i + 1), "  lg00BallNew%d ++ lg00BallAcc%d" % (i, i)]
    files.append(LL.write(root, NSB + ".Acc", LL.module(leaf.names() + [DOM],
                                                         "# LG00 disc-pass accumulators (generated)",
                                                         acc, cap=1460)))
    imps = [NSB + ".Acc", DOM, LL.mod("Jet"), LL.mod("Kernel.BallSplit")]
    for i in range(nch):
        body = ["theorem lg00Balls%d :" % i,
                "    lg00BR %d lg00BallAcc%d lg00Ops%d = some lg00BallAcc%d :=" % (i * per, i, i, i + 1),
                "  ballsRev_of_chunkOk (by decide +kernel)"]
        files.append(LL.write(root, NSB + ".T%d" % i, LL.module(
            imps, "# LG00 disc pass, chunk %d (generated)\n\nOps `[%d, %d)` from the checkpoint." % (
                i, i * per, min((i + 1) * per, n)), body)))
    # assembly
    chain = "lg00Ops%d" % (nch - 1)
    for i in range(nch - 2, -1, -1):
        chain = "lg00Ops%d ++ (%s)" % (i, chain)
    body = ["/-- The landed disc pass of the literal jet on the domain, chunk by chunk. -/",
            "theorem lg00BallsAll : lg00BR 0 lg00BallAcc0 lg00Jet.prog.ops = some lg00BallAcc%d := by" % nch,
            "  show lg00BR 0 lg00BallAcc0"]
    body += LL.wrap("(" + chain + ") = _", indent="      ")
    body.append("  unfold lg00BR")
    for i in range(nch - 1):
        body.append("  rw [ballsRev_step (k' := %d) lg00Balls%d (by decide +kernel)]" % ((i + 1) * per, i))
    body += ["  exact lg00Balls%d" % (nch - 1), "",
             "theorem %s :" % SLP[0], "    %s =" % SLP[1],
             "      some lg00BallAcc%d.reverse :=" % nch, "  slpBalls_eq_of_rev lg00BallsAll"]
    files.append(LL.write(root, NSB + ".All", LL.module(
        [NSB + ".T%d" % i for i in range(nch)] + [LL.mod("Pilot.JetBridge"), LL.mod("Kernel.Bridges")],
        "# The LG00 disc pass (generated)\n\nThe chained chunk theorems and the landed pass of the literal jet.",
        body)))
    if not BOX:
        files += emit_bound_parts(root)
    print("balls: %d slots, %d chunks, %d leaf modules, %d named rationals" % (n, nch, len(leaf.names()),
                                                                            len(C.order)))
    return files


BS = "lg00BallAcc%d.reverse"
SM = "slotMagQ bs"
PARTS = {
    "d1sum": "decide (sumRangeQ 4 (fun a => %s (lg00Jet.d1.getD a 0))\n      ≤ {M}) = true",
    "d1each": "(List.range 4).all (fun a => decide (%s (lg00Jet.d1.getD a 0)\n      ≤ {M})) = true",
    "d2rows": "(List.range 4).all (fun a => decide (sumRangeQ 4 (fun b =>\n      %s ((lg00Jet.d2.getD a []).getD b 0))\n      ≤ {M})) = true",
    "d3row": "decide (sumRangeQ 4 (fun b => sumRangeQ 4 (fun e =>\n      %s (((lg00Jet.d3.getD {a} []).getD b []).getD e 0)))\n      ≤ {M}) = true",
    "d2sum": "decide (sumRangeQ 4 (fun a => sumRangeQ 4 (fun b =>\n      %s ((lg00Jet.d2.getD a []).getD b 0)))\n      ≤ {M}) = true",
}


def emit_bound_parts(root, nacc=None):
    """the conjuncts of hamBoundsOk (bound M) and hamClaimOk (claim R), one theorem per module, and the two
    assemblies (checkHamBounds; the claim's part theorems for the route test)."""
    files = []
    nacc = nacc or N_CHUNKS[0]
    bs = BS % nacc
    imps = [NSB + ".All", LL.mod("Data.Cert")]
    jobs = []
    for nm in ("d1sum", "d1each", "d2rows", "d3row0", "d3row1", "d3row2", "d3row3", "d2sum"):
        base = "d3row" if nm.startswith("d3row") else nm
        a = nm[-1] if base == "d3row" else ""
        jobs.append(("HB_" + nm, PARTS[base].format(M="lg00Cert.params.M", a=a) % SM))
    out = []
    for mod, stmt in jobs:
        thm = "lg00" + mod
        body = ["theorem %s :" % thm]
        body += ["    " + l for l in stmt.replace("slotMagQ bs", "slotMagQ " + bs).split("\n")]
        body[-1] += " := by"
        body += ["  decide +kernel"]
        files.append(LL.write(root, NSB + "." + mod, LL.module(imps, "# LG00: a part of the disc-pass bounds (generated)",
                                                              body)))
        out.append(thm)
    asm = ["/-- **`checkHamBounds`** of the certificate, through the jet bridge, the chunked pass and the",
           "bound sums in parts. -/",
           "theorem lg00_hamBounds : checkHamBounds lg00Cert = true :=",
           "  checkHamBounds_of_jet lg00Ham_jet (by",
           "    rw [lg00SlpBalls]",
           "    exact hamBoundsOk_of_parts lg00HB_d1sum lg00HB_d1each lg00HB_d2rows (fun a ha => by",
           "      rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 by omega) with rfl | rfl | rfl | rfl",
           "      exacts [lg00HB_d3row0, lg00HB_d3row1, lg00HB_d3row2, lg00HB_d3row3]) lg00HB_d2sum)"]
    files.append(LL.write(root, NSB + ".HamBounds", LL.module(
        [NSB + "." + m for m, _ in jobs] + [LL.mod("Pilot.JetBridge"), LL.mod("Kernel.Bridges")],
        "# LG00: `checkHamBounds` (generated)", asm)))
    return files


N_CHUNKS = [40]

if __name__ == "__main__":
    a = [x for x in sys.argv[1:] if x != "--box"]
    emit(a[0], int(a[1]), a[2] if len(a) > 2 else LL.PKG)
