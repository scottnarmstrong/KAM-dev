#!/usr/bin/env python3
"""LG00-RELEASE: assemble the self-contained LG00 package (applications/lg00) on the packed route (untrusted tooling;
every module it writes is checked by the kernel when the package is built).

The release proves LG00's two torus theorems (`LG00.TP.lg00_kamTorus`, `LG00.TPP.lg00_kamTorus`, statements as
committed and audited, AUDIT-LG00-T2-STMT-1) and the confinement theorem `LG00.Confinement.lg00_confinement`
(kamx-conf, `lg00-conf2` `ec47bc7b`) at LG00's own constants, by the packed jet route, with nothing from the landed
Low/Full/Gram/Torsion stages:
- LG00's own modules: hand-written ones (tracked) and the generated trees of `lg00-app` (certificate data, ball and
  disc passes, static/embedding/sharp-site/frequency facts, confinement facts, box), copied read only, only those in
  the import closure of the release root;
- the three 6 GB ball chunks (`TP`, `TPP`, `Box` `Balls.T38`) split in two at their stored halves
  (`gen_port.split_ball_chunk`; the statement of `T38` is unchanged);
- kamx-packed's jet chains (`LG00P.<T>.Jet.{Low,Full}.*`, V2-PACKED-PROD), renamed `LG00P` -> `LG00`: they are stated at
  `lg00Cert`'s fields, which the packed copy shares with LG00's certificate (the copy differs only in the advice and
  witnesses, which no packed check reads); every shared module they import is LG00's own up to that renaming
  (asserted);
- kamx-pk-gen's packed modules (`gen_packed.py --stages jet --ham-ported`) emitted at LG00's constants, `LG00.<T>.PK`;
- `LG00/<T>/Main.lean`: the committed statements of `lg00_kamTorus` and `lg00_kamTorusStatement`, now proved from
  `pk_kamTorus`; `LG00/<T>/Packed.lean`: the names kamx-conf's `Theorem1` reads (kamx-pk-cons' bridge's types);
- kamx-conf's four new confinement modules, `Theorem1` importing `LG00.<T>.Packed` instead of the bridge;
- the root `LG00.lean`: the release (`Theorem1` and both `Main`s).
Then the closure check (no landed chain, no copy, no bridge, no `ConfCommon`) and the manifest
(`RELEASE_MANIFEST.tsv`: SHA-256, bytes, path of every source file the build reads in the package).
Usage: python3 -I scripts/release/gen_lg00_release.py [--app DIR] [--prod DIR] [--conf-rev REV] [--step S,...]
"""
import hashlib
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CORE = os.path.abspath(os.path.join(HERE, "..", ".."))
PKG = os.path.join(CORE, "applications", "lg00")
sys.path.insert(0, os.path.join(CORE, "scripts", "packed"))
import gen_port as GPORT      # noqa: E402

IMP = re.compile(r"^public import (\S+)", re.M)
TREES = ("TP", "TPP")
BANNED = re.compile(r"^(LG00\.(TP|TPP)\.(Low|Full|Gram|Torsion)\.|LG00\.(TP|TPP)\.Final\.(Check|Torsion|Frames|"
                    r"FrameL|FrameN|FrameT|Invariance|InvRow\d|EnergyRes)$|LG00P\.|LG00B\.|LG00Packed\.|"
                    r"LG00\.ConfCommon$)")
SHARED = ["Format", "FormatQ", "FormatK", "Coeffs0", "Coeffs1", "Ham", "Jet", "JetBridge"] + \
    ["JetOps%d" % i for i in range(7)]


def opt(name, default):
    a = sys.argv
    return a[a.index(name) + 1] if name in a else default


APP = opt("--app", "/home/scott/KAM-dev-worktrees/lg00-app/applications/lg00")
PROD = opt("--prod", "/home/scott/KAM-dev-worktrees/v2-packed/.lake/v2-packed-prod")
CONF_REV = opt("--conf-rev", "ec47bc7b")
STEPS = opt("--step", "chains,splits,conf,mains,emit,closure,manifest").split(",")


def path(root, m):
    return os.path.join(root, *m.split(".")) + ".lean"


def write(m, text):
    p = path(PKG, m)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    if not os.path.exists(p) or open(p, encoding="utf-8").read() != text:
        open(p, "w", encoding="utf-8").write(text)
    return m


def chains():
    """kamx-packed's jet chains of both trees, renamed LG00P -> LG00."""
    pk = os.path.join(PROD, "pkg")
    for s in SHARED:                          # what the chains import from kamx-packed is LG00's own
        a = re.sub(r"\bLG00P\b", "LG00", open(path(pk, "LG00P." + s), encoding="utf-8").read())
        assert a == open(path(APP, "LG00." + s), encoding="utf-8").read(), "shared module differs: " + s
    n = 0
    for t in TREES:
        root = os.path.join(pk, "LG00P", t, "Jet")
        for d, _, fs in os.walk(root):
            for f in sorted(fs):
                if f.endswith(".lean"):
                    rel = os.path.relpath(os.path.join(d, f), pk)[:-5].replace(os.sep, ".")
                    txt = re.sub(r"\bLG00P\b", "LG00", open(os.path.join(d, f), encoding="utf-8").read())
                    write("LG00" + rel[len("LG00P"):], txt)
                    n += 1
    print("chains: %d modules renamed LG00P -> LG00" % n)


def splits():
    for t in TREES + ("Box",):
        for m, txt in GPORT.split_ball_chunk(APP, t, "LG00", 38, lambda x, p: x).items():
            write(m, txt)
    print("splits: Balls.T38 of TP, TPP, Box in two parts")


def conf():
    """kamx-conf's four new modules (lg00-conf2 `ec47bc7b`), Theorem1 reading `LG00.<T>.Packed`."""
    base = "applications/lg00/LG00/Confinement/"
    for f in ("Final/BoxCheck", "Final/Common", "Final/Assembly", "Theorem1"):
        txt = subprocess.run(["git", "show", "%s:%s%s.lean" % (CONF_REV, base, f)], cwd=CORE, check=True,
                             capture_output=True, text=True).stdout
        if f == "Theorem1":
            for a, b in (("public import LG00B.TP.Main\n", "public import LG00.TP.Packed\n"),
                         ("public import LG00B.TPP.Main\n", "public import LG00.TPP.Packed\n"),
                         ("packed route's theorems about LG00's own certificates (kamx-pk-cons' bridge `LG00B`, "
                          "from\nkamx-pk-gen's jet route):",
                          "packed route's theorems about LG00's own certificates (`LG00.TP.Packed`, "
                          "`LG00.TPP.Packed`):")):
                assert txt.count(a) == 1, (f, a)
                txt = txt.replace(a, b)
        write("LG00.Confinement." + f.replace("/", "."), txt)
    print("conf: 4 modules from %s" % CONF_REV)


def mains():
    """`LG00/<T>/Main.lean`: the committed statements, proved by the packed route; `Packed.lean`; the root."""
    for t in TREES:
        p = path(PKG, "LG00.%s.Main" % t)
        src = subprocess.run(["git", "show", "HEAD:applications/lg00/LG00/%s/Main.lean" % t], cwd=CORE,
                             check=True, capture_output=True, text=True).stdout
        imps = re.search(r"^(public import .*\n)+", src, re.M)
        src = src.replace(imps.group(0), "public import LG00.%s.PK.MainJ\npublic import LG00.%s.Final.Static\n"
                          "public import LG00.%s.Balls.HamBounds\npublic import LG00.Physical.HamIdentity\n"
                          % (t, t, t), 1)
        a = re.search(r"\nProved from the kernel check of `lg00Cert`.*?the window lemma\. -/\n", src, re.S)
        assert a, t
        src = src.replace(a.group(0), "\nProved by the packed jet route at LG00's own constants (`pk_kamTorus`, "
                          "`LG00.%s.PK.MainJ`:\n`checkV2With_jetSharp_sound` with `jetBase` and "
                          "`routeARefinedPackedSJ`; LG00-RELEASE). -/\n" % t, 1)
        stmt = re.search(r"theorem lg00_kamTorus :\n(.*?) := by\n(.*?)\n\n", src, re.S)
        src = src.replace(stmt.group(0), "theorem lg00_kamTorus :\n%s :=\n  pk_kamTorus\n\n" % stmt.group(1), 1)
        open(p, "w", encoding="utf-8").write(src)
        om = re.search(r"theorem lg00_kamTorusStatement : LG00TorusStatement lg00Cert (\w+) (\w+)", src)
        omega, window = om.group(1), om.group(2)
        body = ('''/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.%(t)s.Main
public import LG00.Confinement.Main
public import LG00.Confinement.InitialPoint

/-!
# LG00 %(t)s: the packed route's theorems under the names the confinement assembly reads

The names and types of kamx-pk-cons' bridge `LG00B.%(t)s.Main` (V2-PACKED-CONS-BRIDGE), which
stated the packed route's theorem about a copy of the certificate at LG00's constants. In the
release the packed route runs at LG00's own constants, so these are LG00's own theorems
(`LG00.%(t)s.Main`), and no copy or bridge exists (LG00-RELEASE).
-/

@[expose] public noncomputable section

namespace LG00.%(t)s

open KAM KAM.Certificate LG00 LG00.Confinement KAM.CertificateSharp.V2

/-- LG00's torus theorem (`lg00_kamTorus`, the committed statement), under the bridge's name. -/
theorem lg00_kamTorus_packed :
%(stmt)s :=
  lg00_kamTorus

/-- `lg00_kamTorusStatement`, under the bridge's name. -/
theorem lg00_kamTorusStatement_packed : LG00TorusStatement lg00Cert %(omega)s %(window)s :=
  lg00_kamTorusStatement

/-- The landed `CertifiedTorus` of LG00's certificate, from the packed route. -/
theorem lg00_certifiedTorus_packed : CertifiedTorus lg00Cert %(omega)s :=
  (lg00_certifiedTorus_iff lg00Cert %(omega)s).mpr
    (let ⟨Kinf, sinf, h, _⟩ := lg00_kamTorus.2.2; ⟨Kinf, sinf, h⟩)

/-- LG00's Hamiltonian bounds (`checkHamBounds` of LG00's certificate), under the bridge's name. -/
theorem lg00_hamBounds_packed : checkHamBounds lg00Cert = true :=
  lg00_hamBounds

end LG00.%(t)s
''') % dict(t=t, stmt=stmt.group(1), omega=omega, window=window)
        write("LG00.%s.Packed" % t, body)
    root = subprocess.run(["git", "show", "HEAD:applications/lg00/LG00.lean"], cwd=CORE, check=True,
                          capture_output=True, text=True).stdout
    head = root[:root.index("public import")]
    old = ("The root of the default library `LG00`: it imports every module\nof the package.\n-/")
    rest = root[root.index("\n\n", root.rindex("public import")) + 1:]
    assert rest.count(old) == 1, "the root's docstring changed"
    rest = rest.replace(old, "The root of the default library\n`LG00`, the LG00 release (LG00-RELEASE): "
                        "`LG00.Confinement.lg00_confinement` (kamx-conf) and\nthe two torus theorems "
                        "`LG00.TP.lg00_kamTorus`, `LG00.TPP.lg00_kamTorus` (with the names the\nconfinement "
                        "assembly reads, `LG00.<T>.Packed`), by the packed jet route at LG00's own\nconstants. "
                        "Its import closure is the release (`RELEASE_MODULES.txt`, `RELEASE_MANIFEST.tsv`);\nthe "
                        "landed route's modules are not part of it.\n-/")
    open(os.path.join(PKG, "LG00.lean"), "w", encoding="utf-8").write(
        head + "public import LG00.Confinement.Theorem1\npublic import LG00.TP.Packed\npublic import "
        "LG00.TPP.Packed\n" + rest)
    print("mains: LG00.<T>.Main proved by the packed route, LG00.<T>.Packed, the root LG00.lean")


def emit():
    """kamx-pk-gen's packed modules at LG00's constants (`LG00.<T>.PK`)."""
    for t in TREES:
        tl = t.lower()
        args = [sys.executable, "-I", os.path.join(CORE, "scripts", "packed", "gen_packed.py"), "--tree", t,
                "--prefix", "LG00", "--cert", os.path.join(APP, "LG00", t), "--pkg", PKG, "--stages", "jet",
                "--ham-ported", "--asm-suffix", "", "--pk-root", "LG00.{T}.PK", "--pk-format", "LG00.PKFormat",
                "--jet-low", os.path.join(PROD, tl, "low_mirror.pkl"),
                "--jet-full", os.path.join(PROD, tl, "full_mirror.pkl")]
        r = subprocess.run(["bash", os.path.join(CORE, "scripts", "packed", "py_capped.sh")] + args[2:],
                           capture_output=True, text=True)
        assert r.returncode == 0, r.stderr[-3000:]
        print("emit %s: %s" % (t, [l for l in r.stdout.splitlines() if l.startswith("module list")]))


def closure():
    """The root's import closure inside the package; generated LG00 modules are copied from LG00's application."""
    seen, stack, copied = set(), ["LG00"], 0
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        assert not BANNED.match(m), "banned module in the release closure: " + m
        p = path(PKG, m)
        if not os.path.exists(p):
            s = path(APP, m)
            assert os.path.exists(s), "missing: " + m
            os.makedirs(os.path.dirname(p), exist_ok=True)
            shutil.copy2(s, p)
            copied += 1
        for d in IMP.findall(open(p, encoding="utf-8").read()):
            if d.split(".")[0] == "LG00":
                stack.append(d)
    mods = sorted(seen)
    open(os.path.join(PKG, "RELEASE_MODULES.txt"), "w").write("\n".join(mods) + "\n")
    print("closure: %d modules (%d copied from LG00's application)" % (len(mods), copied))
    return mods


def manifest(mods):
    files = ["lakefile.lean", "lake-manifest.json", "lean-toolchain"] + \
        [os.path.relpath(path(PKG, m), PKG) for m in mods]
    rows = []
    for f in files:
        b = open(os.path.join(PKG, f), "rb").read()
        rows.append("%s\t%d\t%s" % (hashlib.sha256(b).hexdigest(), len(b), f))
    core = subprocess.run(["git", "rev-parse", "HEAD"], cwd=CORE, capture_output=True, text=True).stdout.strip()
    open(os.path.join(PKG, "RELEASE_MANIFEST.tsv"), "w").write(
        "# LG00-RELEASE manifest: sha256, bytes, path (package-relative); branch lg00-release at %s (core and\n"
        "# hand-written modules tracked there; generated modules pinned here)\n" % core + "\n".join(rows) + "\n")
    print("manifest: %d files, %.1f MB" % (len(rows), sum(int(r.split("\t")[1]) for r in rows) / 1e6))


def main():
    for s in STEPS:
        if s == "closure":
            mods = closure()
        elif s == "manifest":
            manifest(mods if "closure" in STEPS else open(os.path.join(PKG, "RELEASE_MODULES.txt")).read().split())
        else:
            globals()[s]()


if __name__ == "__main__":
    main()
