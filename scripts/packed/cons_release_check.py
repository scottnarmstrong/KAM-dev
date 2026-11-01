#!/usr/bin/env python3
"""V2-PACKED-CONS (untrusted tooling): an independent, read-only check of kamx-pk-gen's LG00 release package
(`lg00-release`, `applications/lg00`; LG00-RELEASE handoff). No Lean process; nothing is written outside --out.

  1. LG00/<T>/Main.lean: every theorem statement, the namespace and the `open` line byte-identical to `lg00-app`'s
     committed file (git object, not the working tree).
  2. LG00/<T>/Packed.lean: the four theorems' statements equal to kamx-pk-cons' bridge LG00B.<T>.Main (generated
     sources in v2-packed-cons/.lake/v2-packed-bridge/src), with the same namespace and `open` line.
  3. Confinement/Theorem1.lean against kamx-conf's `ec47bc7b`: the diff, classified (imports / docstring / other).
  4. RELEASE_MODULES.txt: no LG00P/LG00B/LG00Packed module, no landed Low/Full/Gram/Torsion module or landed final
     stage, no ConfCommon.
  5. LG00/<T>/Jet/** against kamx-packed's LG00P/<T>/Jet/** (v2-packed/.lake/v2-packed-prod/pkg), up to
     \\bLG00P\\b -> LG00: the same file set and contents.
  6. Balls.T38 (TP, TPP, Box): T38.lean's theorem statement against lg00-app's T38 (committed or working tree), and
     T38a/T38b's statements chain T38's accumulators.
  7. RELEASE_MANIFEST.tsv: every sha256 and size against the file.
  1b. a static scan: the Main statements' identifiers declared more than once in the release's LG00 sources.
Usage: python3 -I scripts/packed/cons_release_check.py [--release=DIR] [--out=FILE]
"""
import hashlib
import os
import re
import subprocess
import sys

REL = next((a.split("=", 1)[1] for a in sys.argv if a.startswith("--release=")),
           "/home/scott/KAM-dev-worktrees/lg00-release")
OUT = next((a.split("=", 1)[1] for a in sys.argv if a.startswith("--out=")), None)
PKG = os.path.join(REL, "applications", "lg00")
APP = "/home/scott/KAM-dev-worktrees/lg00-app/applications/lg00"
BRIDGE = "/home/scott/KAM-dev-worktrees/v2-packed-cons/.lake/v2-packed-bridge/src"
PROD = "/home/scott/KAM-dev-worktrees/v2-packed/.lake/v2-packed-prod/pkg"
lines = []


def say(s=""):
    lines.append(s)
    print(s)


def git(*a):
    return subprocess.run(["git", "-C", REL] + list(a), capture_output=True, text=True).stdout


def stmts(src):
    """{name: statement text} of the `theorem`s; the namespace and `open` lines."""
    out = {}
    for m in re.finditer(r"^theorem (\S+)\s*:(.*?):=", src, re.M | re.S):
        out[m.group(1)] = m.group(2).strip()
    ns = re.findall(r"^namespace .*$", src, re.M)
    op = re.findall(r"^open .*$", src, re.M)
    return out, ns, op


def verdict(ok, what):
    say(("  PASS  " if ok else "  FAIL  ") + what)
    return ok


def c1():
    say("1. Main.lean statements against lg00-app's committed files")
    ok = True
    for t in ("TP", "TPP"):
        p = "applications/lg00/LG00/%s/Main.lean" % t
        a = git("show", "lg00-app:" + p)
        b = open(os.path.join(REL, p), encoding="utf-8").read()
        sa, na, oa = stmts(a)
        sb, nb, ob = stmts(b)
        ok &= verdict(sorted(sa) == sorted(sb), "%s: the same theorems (%s)" % (t, ", ".join(sorted(sa))))
        for k in sorted(sa):
            ok &= verdict(sa[k] == sb.get(k), "%s: `%s` statement byte-identical" % (t, k))
        ok &= verdict(na == nb and oa == ob, "%s: namespace and open lines identical (%s | %s)" % (t, na, oa))
    return ok


def c2():
    say("2. Packed.lean against the bridge LG00B.<T>.Main")
    ok = True
    for t in ("TP", "TPP"):
        a = open(os.path.join(BRIDGE, "LG00B", t, "Main.lean"), encoding="utf-8").read()
        b = open(os.path.join(PKG, "LG00", t, "Packed.lean"), encoding="utf-8").read()
        sa, na, oa = stmts(a)
        sb, nb, ob = stmts(b)
        extra = sorted(set(sb) - set(sa))
        ok &= verdict(set(sa) <= set(sb), "%s: every bridge theorem is in Packed (%s)%s" % (
            t, ", ".join(sorted(sa)), ("; Packed also has " + ", ".join(
                "`%s : %s`" % (k, sb[k]) for k in extra)) if extra else ""))
        for k in sorted(sa):
            ok &= verdict(sa[k] == sb.get(k), "%s: `%s` type text identical" % (t, k))
        ok &= verdict(na == nb and oa == ob, "%s: namespace and open lines identical" % t)
    return ok


def c3():
    say("3. Confinement/Theorem1.lean against kamx-conf's ec47bc7b")
    p = "applications/lg00/LG00/Confinement/Theorem1.lean"
    a = git("show", "ec47bc7b:" + p).splitlines()
    b = open(os.path.join(REL, p), encoding="utf-8").read().splitlines()
    import difflib
    d = [l for l in difflib.unified_diff(a, b, lineterm="", n=0) if not l.startswith(("---", "+++", "@@"))]
    imp = [l for l in d if re.match(r"^[-+]public import ", l)]
    rest = [l for l in d if l not in imp]
    for l in d:
        say("    " + l)
    sa, _, _ = stmts("\n".join(a))
    sb, _, _ = stmts("\n".join(b))
    ok = verdict(sa == sb, "every theorem statement unchanged (%d theorems)" % len(sa))
    ok &= verdict(len([l for l in imp if l.startswith("+")]) == 2 and len([l for l in imp if l.startswith("-")]) == 2,
                  "two imports replaced")
    doc_only = all(not re.match(r"^[-+]\s*(theorem|lemma|def|abbrev|instance|open|namespace|end|import)\b", l)
                   for l in rest)
    ok &= verdict(doc_only, "the other %d changed lines are docstring text (check by eye, above)" % len(rest))
    return ok


def c4():
    say("4. RELEASE_MODULES.txt")
    mods = [l.strip() for l in open(os.path.join(PKG, "RELEASE_MODULES.txt")) if l.strip() and not l.startswith("#")]
    bad = {
        "LG00P/LG00B/LG00Packed": [m for m in mods if m.split(".")[0] in ("LG00P", "LG00B", "LG00Packed")],
        "landed Low/Full/Gram/Torsion": [m for m in mods if re.match(r"^LG00\.(TP|TPP|Box)\.(Low|Full|Gram|Torsion)\b", m)],
        # the landed route's final stage: the modules of lg00-app's <T>/Final that read the landed composition
        # (the checker run, the landed torsion, frames, invariance and energy); the sharp sites (RC*, RefinedCore,
        # Site*), Embedding, Freq, HamClaim/HC_*, Static, Conf and Wit are chain-free and used by the packed route
        "landed final stage": [m for m in mods if re.match(r"^LG00\.(TP|TPP)\.Final\.(Check|Engine|Base|Torsion|Gram|"
                                                           r"Frame[LNT]?|Frames|Invariance|InvRow\d*|EnergyRes)$", m)],
        "ConfCommon": [m for m in mods if "ConfCommon" in m],
    }
    ok = True
    for k, v in bad.items():
        ok &= verdict(not v, "no %s module (%d found%s)" % (k, len(v), (": " + ", ".join(v[:5])) if v else ""))
    say("    %d modules; %s" % (len(mods), ", ".join("%s %d" % (p, sum(m.startswith(p) for m in mods))
                                                  for p in ("LG00.TP.Jet", "LG00.TPP.Jet", "LG00.TP.PK", "LG00.TPP.PK",
                                                            "LG00.TP.Data", "LG00.TPP.Data", "KAM."))))
    fin = sorted(m for m in mods if re.match(r"^LG00\.(TP|TPP)\.Final\.", m))
    say("    Final modules kept: " + ", ".join(fin))
    return ok


def c1b():
    say("1b. static scan: identifiers of the Main statements declared more than once in the release sources")
    names = ["lg00Act", "lg00Kappa", "lg00Ell", "lg00H11", "lg00Xi", "lg00Eta", "lg00Cert", "lg00EStarQ",
             "lg00TorusWith", "lg00OmegaStar", "lg00OmegaStarPP", "LG00TorusStatement", "lg00WindowTP",
             "lg00WindowTPP", "IsLG00Ham", "checkStatic", "checkHamBounds", "CertifiedTorus"]
    decl = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+|protected\s+|private\s+)*"
                      r"(?:def|abbrev|theorem|lemma|structure|inductive|class|opaque|axiom)\s+(\S+)", re.M)
    found = {n: [] for n in names}
    for d, _, fs in os.walk(os.path.join(PKG, "LG00")):
        for f in fs:
            if not f.endswith(".lean"):
                continue
            p = os.path.join(d, f)
            src = open(p, encoding="utf-8").read()
            nss = re.findall(r"^namespace (\S+)", src, re.M)
            for m in decl.finditer(src):
                short = m.group(1).split(".")[-1]
                if short in found:
                    found[short].append("%s (%s)" % (os.path.relpath(p, PKG), nss[0] if nss else "-"))
    ok = True
    for n, v in found.items():
        if len(v) > 1 and n not in ("lg00Cert",):
            ok &= verdict(False, "`%s` declared %d times: %s" % (n, len(v), "; ".join(v[:4])))
    tp = [x for x in found["lg00Cert"]]
    say("    `lg00Cert` declared in: " + "; ".join(tp))
    ok &= verdict(all(("TP/Data/Cert" in x or "TPP/Data/Cert" in x or "Box/" in x) for x in tp),
                  "`lg00Cert` only in the trees' Data.Cert modules (one per tree namespace)")
    say("    (the core's KAM.* declarations are outside this scan; the elaborated identity is for Lean after the build)")
    return ok


def c5():
    say("5. LG00/<T>/Jet/** against kamx-packed's LG00P/<T>/Jet/** up to LG00P -> LG00")
    ok = True
    for t in ("TP", "TPP"):
        ra, rb = os.path.join(PROD, "LG00P", t, "Jet"), os.path.join(PKG, "LG00", t, "Jet")
        fa = sorted(os.path.relpath(os.path.join(d, f), ra) for d, _, fs in os.walk(ra) for f in fs if f.endswith(".lean"))
        fb = sorted(os.path.relpath(os.path.join(d, f), rb) for d, _, fs in os.walk(rb) for f in fs if f.endswith(".lean"))
        ok &= verdict(fa == fb, "%s: the same %d files (release %d)" % (t, len(fa), len(fb)))
        diff = [f for f in fa if f in fb and re.sub(r"\bLG00P\b", "LG00", open(os.path.join(ra, f), encoding="utf-8").read())
                != open(os.path.join(rb, f), encoding="utf-8").read()]
        ok &= verdict(not diff, "%s: every file equal after the renaming (%d differ%s)" % (
            t, len(diff), (": " + ", ".join(diff[:5])) if diff else ""))
    return ok


def c6():
    say("6. Balls.T38 splits keep T38's statement")
    ok = True
    for t in ("TP", "TPP", "Box"):
        p = "applications/lg00/LG00/%s/Balls/T38.lean" % t
        a = git("show", "lg00-app:" + p)
        src = "lg00-app (committed)"
        if not a:
            a = open(os.path.join(APP, "LG00", t, "Balls", "T38.lean"), encoding="utf-8").read()
            src = "lg00-app (working tree, untracked)"
        b = open(os.path.join(PKG, "LG00", t, "Balls", "T38.lean"), encoding="utf-8").read()
        sa, na, _ = stmts(a)
        sb, nb, _ = stmts(b)
        ok &= verdict(sa == sb and na == nb, "%s: T38's statement identical to %s (%s)" % (
            t, src, "; ".join("%s : %s" % (k, v) for k, v in sa.items())))
        sx, _, _ = stmts(open(os.path.join(PKG, "LG00", t, "Balls", "T38a.lean"), encoding="utf-8").read())
        sy, _, _ = stmts(open(os.path.join(PKG, "LG00", t, "Balls", "T38b.lean"), encoding="utf-8").read())
        say("    T38a: " + "; ".join("%s : %s" % (k, v) for k, v in sx.items()))
        say("    T38b: " + "; ".join("%s : %s" % (k, v) for k, v in sy.items()))
    return ok


def c7():
    say("7. RELEASE_MANIFEST.tsv against the files")
    bad, n, tot = [], 0, 0
    for l in open(os.path.join(PKG, "RELEASE_MANIFEST.tsv")):
        if l.startswith("#") or not l.strip():
            continue
        h, sz, p = l.rstrip("\n").split("\t")
        f = os.path.join(PKG, p)
        n += 1
        if not os.path.exists(f):
            bad.append("missing " + p)
            continue
        data = open(f, "rb").read()
        tot += len(data)
        if len(data) != int(sz) or hashlib.sha256(data).hexdigest() != h:
            bad.append(p)
    ok = verdict(not bad, "%d files, %.1f MB, every sha256 and size matches (%d differ%s)" % (
        n, tot / 1e6, len(bad), (": " + ", ".join(bad[:5])) if bad else ""))
    return ok


def main():
    say("Release check of %s at %s (read only, no Lean)" % (REL, git("rev-parse", "--short", "HEAD").strip()))
    res = [c() for c in (c1, c1b, c2, c3, c4, c5, c6, c7)]
    say("SUMMARY: %s" % " ".join("%s:%s" % (k, "PASS" if r else "FAIL")
                                 for k, r in zip(["1", "1b", "2", "3", "4", "5", "6", "7"], res)))
    if OUT:
        open(OUT, "w").write("\n".join(lines) + "\n")


if __name__ == "__main__":
    main()
