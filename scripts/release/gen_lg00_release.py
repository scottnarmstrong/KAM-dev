#!/usr/bin/env python3
"""LG00-RELEASE-B: assemble the self-contained LG00 package (applications/lg00) on the packed route (untrusted
tooling; every module it writes is checked by the kernel when the package is built).

Option B (the owner's decisions of 2 Nov 2026): the certificates are advice-free (`advicefree`: LG00's audited
`Data.Cert` without the advice and the witnesses, which no statement reads and the packed route does not use; the
audited certificate itself, with `rfl` on every other field and the statements transferred to it by unfolding, is the
opt-in library `LG00Audit`, step `audit`); the confinement theorem is kamx-conf's v2 statement (`lg00-conf2`
`05fb31f4`); the jet chains are grouped (kamx-packed's `jet_prod_gen.py --group=8`, `v2-packed-group`) in the chain
library `LG00Chains` (`Elab.async false`, a Lake option of that library).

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
                    r"LG00\.ConfCommon$|LG00\.(TP|TPP)\.Jet\.|LG00\.(TP|TPP)\.Data\.(?!(DCoeffs|E0|W8|Cert)$)|LG00Audit\.)")
SHARED = ["Format", "FormatQ", "FormatK", "Coeffs0", "Coeffs1", "Ham", "Jet", "JetBridge"] + \
    ["JetOps%d" % i for i in range(7)]


def opt(name, default):
    a = sys.argv
    return a[a.index(name) + 1] if name in a else default


APP = opt("--app", "/home/scott/KAM-dev-worktrees/lg00-app/applications/lg00")
PROD = opt("--prod", "/home/scott/KAM-dev-worktrees/v2-packed/.lake/v2-packed-prod")
CONF_REV = opt("--conf-rev", "ec47bc7b")
APP_REV = opt("--app-rev", "d9aa4c509")      # lg00-app's commit: LG00's committed (audited) Main.lean and root
THEOREM1_REV = opt("--theorem1-rev", "05fb31f4")        # kamx-conf's v2 statement (Revision C)
THEOREM1_SHA = "5a0823589e0120a4561dcf501844574c43f1363a9a33a429f15a1d6fab37fc7c"   # kamx-conf's release file
EMIT = opt("--chains", "/home/scott/kam-data/lg00-release-b/emit")     # the grouped emission (`emitchains`)
STEPS = opt("--step", "advicefree,chains,splits,conf,mains,emit,audit,closure,manifest").split(",")
# the grouped chains (owner decision 3): kamx-packed's recipe (V2-PACKED-GROUP), at LG00's own constants
GROUP_ARGS = {"Low": ["--seg-io=40", "--led-nodes=40", "--group=8", "--group-alone=64,71"],
              "Full": ["--seg-io=13", "--led-nodes=40", "--group=8"]}


def path(root, m):
    return os.path.join(root, *m.split(".")) + ".lean"


def write(m, text):
    p = path(PKG, m)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    if not os.path.exists(p) or open(p, encoding="utf-8").read() != text:
        open(p, "w", encoding="utf-8").write(text)
    return m


def emitchains():
    """Both tori's chains, grouped, emitted at LG00's constants into EMIT (kamx-packed's `jet_prod_gen.py`, merged from
    `v2-packed-group`; module root `LG00Chains`, no tag: the ungrouped chains' names). Skips a chain already emitted."""
    for t in TREES:
        for st in ("Low", "Full"):
            lst = os.path.join(EMIT, "modules_%s.txt" % st if t == "TP" else "modules_%s_%s.txt" % (t, st))
            if os.path.exists(lst):
                continue
            d = os.path.join(PROD, t.lower())
            r = subprocess.run(["bash", os.path.join(CORE, "scripts", "packed", "py_capped.sh"),
                                os.path.join(CORE, "scripts", "packed", "jet_prod_gen.py"),
                                os.path.join(d, st.lower() + ".json"), os.path.join(d, st.lower() + "_mirror.pkl"),
                                EMIT, "--stage=" + st, "--tree=" + t, "--prefix=LG00", "--modroot=LG00Chains"] +
                               GROUP_ARGS[st], capture_output=True, text=True)
            assert r.returncode == 0, r.stderr[-3000:]
    print("emitchains: done")


def chains():
    """The grouped chains of both tori (`LG00Chains.<T>.Jet.{Low,Full}.*`) from the emission; the ungrouped ones
    (`LG00.<T>.Jet`) removed from the package."""
    for s_ in SHARED:                         # what the chains import is LG00's own (the release's shared modules)
        assert os.path.exists(path(PKG, "LG00." + s_)), s_
    n = 0
    for d, _, fs in os.walk(os.path.join(EMIT, "LG00Chains")):
        for f in sorted(fs):
            if f.endswith(".lean"):
                rel = os.path.relpath(os.path.join(d, f), EMIT)[:-5].replace(os.sep, ".")
                txt = open(os.path.join(d, f), encoding="utf-8").read()
                assert "LG00P" not in txt.replace("LG00Packed", ""), rel
                write(rel, txt)
                n += 1
    for t in TREES:
        old = os.path.join(PKG, "LG00", t, "Jet")
        if os.path.isdir(old):
            shutil.rmtree(old)
    print("chains: %d grouped modules (LG00Chains); the ungrouped LG00.<T>.Jet removed" % n)


def advicefree():
    """The release's certificates: LG00's audited `Data.Cert` without the advice and the witnesses
    (`prod_cert_gen.cert_text` at the prefix `LG00`: kamx-packed's copy's text, byte for byte up to the prefix); the
    audited certificate kept as `LG00Audit.<T>.CertAudited` (namespace `LG00.<T>.Audited`)."""
    import importlib.util
    spec = importlib.util.spec_from_file_location("pcg", os.path.join(CORE, "scripts", "packed", "prod_cert_gen.py"))
    pcg = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(pcg)
    for t in TREES:
        src = open(path(APP, "LG00.%s.Data.Cert" % t), encoding="utf-8").read()
        new = pcg.cert_text(src, "LG00", t)
        a = ("its torus and parameters. The packed route's copy\n(V2-PACKED-PROD, "
             "`scripts/packed/prod_cert_gen.py`): no advice, no witnesses.")
        assert new.count(a) == 1, t
        new = new.replace(a, "its torus and parameters: LG00's audited certificate\nwithout its advice and "
                          "witnesses, which no statement reads and the packed route does not use\n(LG00 release, owner "
                          "decision of 2 Nov 2026). The audited certificate, and `rfl` on every field\nkept here: "
                          "`LG00Audit.%s`." % t)
        write("LG00.%s.Data.Cert" % t, new)
        old = src.replace("namespace LG00.%s\n" % t, "namespace LG00.%s.Audited\n" % t, 1)
        old = old.replace("\nend LG00.%s\n" % t, "\nend LG00.%s.Audited\n" % t, 1)
        assert old.count("namespace LG00.%s.Audited\n" % t) == 1 and old.count("end LG00.%s.Audited" % t) == 1, t
        write("LG00Audit.%s.CertAudited" % t, old)
    print("advicefree: LG00.<T>.Data.Cert advice-free; the audited certificates in LG00Audit.<T>.CertAudited")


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
        if f == "Theorem1":                  # kamx-conf's v2 statement (owner decision 1)
            txt = subprocess.run(["git", "show", "%s:%s%s.lean" % (THEOREM1_REV, base, f)], cwd=CORE, check=True,
                                 capture_output=True, text=True).stdout
            for a, b in (("public import LG00B.TP.Main\n", "public import LG00.TP.Packed\n"),
                         ("public import LG00B.TPP.Main\n", "public import LG00.TPP.Packed\n"),
                         ("LG00's own certificates (kamx-pk-cons' bridge `LG00B`, from kamx-pk-gen's jet route):",
                          "LG00's own certificates (`LG00.TP.Packed`, `LG00.TPP.Packed`):")):
                assert txt.count(a) == 1, (f, a)
                txt = txt.replace(a, b)
            assert hashlib.sha256(txt.encode()).hexdigest() == THEOREM1_SHA, "Theorem1 != kamx-conf's release file"
        write("LG00.Confinement." + f.replace("/", "."), txt)
    print("conf: 3 modules from %s, Theorem1 from %s" % (CONF_REV, THEOREM1_REV))


def mains():
    """`LG00/<T>/Main.lean`: the committed statements, proved by the packed route; `Packed.lean`; the root."""
    for t in TREES:
        p = path(PKG, "LG00.%s.Main" % t)
        src = subprocess.run(["git", "show", "%s:applications/lg00/LG00/%s/Main.lean" % (APP_REV, t)], cwd=CORE,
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
    root = subprocess.run(["git", "show", "%s:applications/lg00/LG00.lean" % APP_REV], cwd=CORE, check=True,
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
                "--jet-full", os.path.join(PROD, tl, "full_mirror.pkl"), "--jet-modroot", "LG00Chains"]
        r = subprocess.run(["bash", os.path.join(CORE, "scripts", "packed", "py_capped.sh")] + args[2:],
                           capture_output=True, text=True)
        assert r.returncode == 0, r.stderr[-3000:]
        print("emit %s: %s" % (t, [l for l in r.stdout.splitlines() if l.startswith("module list")]))


COPY = ("/-\nCopyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.\nReleased under Apache 2.0 "
        "license as described in the file LICENSE.\nAuthors: Scott Armstrong, Zohar Komargodski\n-/\nmodule\n\n")
FIELDS = ["params", "ham", "weightH", "centre", "radius", "freqBox", "emb", "weight", "gramInv", "torsInv", "piEnc",
          "expHalvings", "expOrder"]


CONGR_BODY = "public import KAM.Certificate.Defs\n\n/-!\n# The static check depends only on the fields it reads\n\n`checkStatic` reads a certificate's parameters, frequency box, domain (centre and radius), the\ntwo weights, the exponential data and the enclosure of `π`: two certificates that agree on these\nfields pass it together (`checkStatic_congr`, for any two certificates).\n-/\n\n@[expose] public section\n\nnamespace LG00Audit\n\nopen KAM KAM.Certificate\n\ntheorem checkStatic_congr {n : ℕ} {α : Type} [CertArith α] {c c' : TorusCertificate n α}\n    (hp : c.params = c'.params) (hf : c.freqBox = c'.freqBox) (hce : c.centre = c'.centre)\n    (hr : c.radius = c'.radius) (hw : c.weight = c'.weight) (hh : c.expHalvings = c'.expHalvings)\n    (ho : c.expOrder = c'.expOrder) (hwh : c.weightH = c'.weightH) (hpi : c.piEnc = c'.piEnc) :\n    checkStatic c = checkStatic c' := by\n  unfold checkStatic\n  rw [hp, hf, hce, hr, hw, hh, ho, hwh, hpi]\n\nend LG00Audit\n"
CHECKS = "public import LG00.%(t)s.Main\npublic import LG00Audit.%(t)s.Fields\npublic import LG00Audit.Congr\npublic import KAM.CertificateSharp.Packed.CertCongr\n\n/-!\n# LG00 %(t)s: the static check and the Hamiltonian bounds of LG00's audited certificate\n\n`conf_static` and `conf_hamBounds` of `LG00.%(t)s.Main` about LG00's audited certificate, carried\nover by the congruence lemmas on the fields the two checks read (`Fields`); no check is evaluated.\n-/\n\n@[expose] public noncomputable section\n\nnamespace LG00Audit.%(t)s\n\nopen KAM KAM.Certificate\n\n/-- `conf_static` about LG00's audited certificate. -/\ntheorem conf_static_audited : checkStatic LG00.%(t)s.Audited.lg00Cert = true :=\n  (checkStatic_congr params_eq freqBox_eq centre_eq radius_eq weight_eq expHalvings_eq expOrder_eq\n    weightH_eq piEnc_eq).symm.trans LG00.%(t)s.conf_static\n\n/-- `conf_hamBounds` about LG00's audited certificate. -/\ntheorem conf_hamBounds_audited : checkHamBounds LG00.%(t)s.Audited.lg00Cert = true :=\n  (KAM.CertificateSharp.Packed.checkHamBounds_congr ham_eq weightH_eq centre_eq radius_eq\n    expOrder_eq (congrArg CertParams.M params_eq)).symm.trans LG00.%(t)s.conf_hamBounds\n\nend LG00Audit.%(t)s\n"


def audit():
    """The opt-in library `LG00Audit` (`lake build LG00Audit`; not part of the release's root): for each torus, `rfl`
    on every field of the release's certificate against LG00's audited one (each model configuration with its
    advice emptied; the witnesses empty), and LG00's statements transferred to the audited certificates by
    unfolding (`lg00_kamTorus`, `lg00_kamTorusStatement`, `lg00_confinement`)."""
    for t in TREES:
        c, a = "LG00.%s.lg00Cert" % t, "LG00.%s.Audited.lg00Cert" % t
        one = lambda f: "theorem %s_eq : %s.%s = %s.%s := rfl\n\n" % (f, c, f, a, f)
        two = lambda f: "theorem %s_eq :\n    %s.%s = %s.%s :=\n  rfl\n\n" % (f, c, f, a, f)
        body = "".join(one(f) if len(one(f).split("\n")[0]) <= 100 else two(f) for f in FIELDS)
        body += "".join("/-- The model configuration, its advice emptied. -/\ntheorem %s_eq :\n    %s.%s = { %s.%s with "
                        "advice := [] } :=\n  rfl\n\n" % (f, c, f, a, f) for f in ("cfgFull", "cfgLow"))
        body += "/-- No witnesses. -/\ntheorem wit_eq : %s.wit = ⟨[], [], [], []⟩ := rfl\n" % c
        write("LG00Audit.%s.Fields" % t, COPY + "public import LG00.%s.Data.Cert\npublic import LG00Audit.%s.CertAudited"
              "\n\n/-!\n# LG00 %s: the release's certificate is LG00's audited one without advice and witnesses\n\n"
              "`%s` (the release) and `%s`\n(LG00's audited certificate, `LG00Audit.%s.CertAudited`) have the same "
              "fields, by `rfl`,\nexcept the advice of the two model configurations, which the release empties, and "
              "the\nwitnesses, which it drops (owner decision of 2 Nov 2026). No statement reads them.\n-/\n\n"
              "@[expose] public noncomputable section\n\nnamespace LG00Audit.%s\n\nopen KAM KAM.Certificate\n\n"
              % (t, t, t, c, a, t, t) + body + "\nend LG00Audit.%s\n" % t)
        main = open(path(PKG, "LG00.%s.Main" % t), encoding="utf-8").read()
        stmt = re.search(r"theorem lg00_kamTorus :\n(.*?) :=\n  pk_kamTorus\n", main, re.S).group(1)
        om = re.search(r"theorem lg00_kamTorusStatement : LG00TorusStatement lg00Cert (\w+) (\w+)", main)
        opens = re.search(r"^open .*$", main, re.M).group(0)
        write("LG00Audit.%s.Statement" % t, COPY + "public import LG00.%s.Main\npublic import LG00Audit.%s.CertAudited"
              "\n\n/-!\n# LG00 %s: the torus theorem about LG00's audited certificate\n\n`lg00_kamTorus` and "
              "`lg00_kamTorusStatement` with LG00's audited certificate\n`Audited.lg00Cert` in place of the release's "
              "`lg00Cert`, from the release's theorems by\ndefinitional unfolding (the two certificates differ only "
              "in the advice and the witnesses, which\nthe statements do not read).\n-/\n\n"
              "@[expose] public noncomputable section\n\nnamespace LG00.%s\n\n%s\n\n"
              "/-- `lg00_kamTorus` about LG00's audited certificate. -/\ntheorem lg00_kamTorus_audited :\n%s :=\n"
              "  lg00_kamTorus\n\n/-- `lg00_kamTorusStatement` about LG00's audited certificate. -/\n"
              "theorem lg00_kamTorusStatement_audited :\n    LG00TorusStatement Audited.lg00Cert %s %s :=\n"
              "  lg00_kamTorusStatement\n\nend LG00.%s\n"
              % (t, t, t, t, opens, re.sub(r"\blg00Cert\b", "Audited.lg00Cert", stmt), om.group(1), om.group(2), t))
    th = open(path(PKG, "LG00.Confinement.Theorem1"), encoding="utf-8").read()
    stmt = re.search(r"theorem lg00_confinement :\n(.*?) := by\n", th, re.S).group(1)
    for t in TREES:
        stmt = stmt.replace("LG00.%s.lg00Cert" % t, "LG00.%s.Audited.lg00Cert" % t)
    opens = re.search(r"^open .*$", th, re.M).group(0)
    write("LG00Audit.Confinement", COPY + "public import LG00.Confinement.Theorem1\npublic import "
          "LG00Audit.TP.CertAudited\npublic import LG00Audit.TPP.CertAudited\n\n/-!\n# LG00's Theorem 1 about "
          "LG00's audited certificates\n\n`lg00_confinement` with LG00's audited certificates in place of the "
          "release's, from the release's\ntheorem by definitional unfolding (they differ only in the advice and the "
          "witnesses, which the\nstatement does not read).\n-/\n\n@[expose] public noncomputable section\n\n"
          "namespace LG00.Confinement\n\n%s\n\n/-- `lg00_confinement` about LG00's audited certificates. -/\n"
          "theorem lg00_confinement_audited :\n%s :=\n  lg00_confinement\n\nend LG00.Confinement\n" % (opens, stmt))
    write("LG00Audit.Congr", COPY + CONGR_BODY)
    for t in TREES:
        write("LG00Audit.%s.Checks" % t, COPY + CHECKS % dict(t=t))
    root = COPY + "".join("public import LG00Audit.%s.%s\n" % (t, m) for t in TREES
                          for m in ("Fields", "Statement", "Checks")) + \
        "public import LG00Audit.Confinement\n\n/-!\n# LG00Audit\n\nThe audit of the LG00 release's certificates "\
        "(opt-in: `lake build LG00Audit`): `rfl` on the\nfields, and the torus theorems and Theorem 1 about LG00's "\
        "audited certificates.\n-/\n"
    open(os.path.join(PKG, "LG00Audit.lean"), "w", encoding="utf-8").write(root)
    print("audit: LG00Audit (Fields, Statement per torus; Confinement)")


def closure(root="LG00", out="RELEASE_MODULES.txt", banned=BANNED):
    """The root's import closure inside the package; generated LG00 modules are copied from LG00's application."""
    seen, stack, copied = set(), [root], 0
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        assert not (banned and banned.match(m)), "banned module in the release closure: " + m
        p = path(PKG, m)
        if not os.path.exists(p):
            s = path(APP, m)
            assert os.path.exists(s), "missing: " + m
            os.makedirs(os.path.dirname(p), exist_ok=True)
            shutil.copy2(s, p)
            copied += 1
        for d in IMP.findall(open(p, encoding="utf-8").read()):
            if d.split(".")[0] in ("LG00", "LG00Chains", "LG00Audit"):
                stack.append(d)
    mods = sorted(seen)
    open(os.path.join(PKG, out), "w").write("\n".join(mods) + "\n")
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
        "# LG00-RELEASE-B manifest: sha256, bytes, path (package-relative) of the release's closure\n"
        "# (RELEASE_MODULES.txt) and the audit's (RELEASE_AUDIT_MODULES.txt); branch lg00-release-b at %s\n"
        "# (core and hand-written modules tracked there; generated modules pinned here)\n" % core + "\n".join(rows) + "\n")
    print("manifest: %d files, %.1f MB" % (len(rows), sum(int(r.split("\t")[1]) for r in rows) / 1e6))


def main():
    for s in STEPS:
        if s == "closure":
            mods = closure()
            amods = closure("LG00Audit", "RELEASE_AUDIT_MODULES.txt", None)
        elif s == "manifest":
            rd = lambda f: open(os.path.join(PKG, f)).read().split()
            manifest(sorted(set(rd("RELEASE_MODULES.txt")) | set(rd("RELEASE_AUDIT_MODULES.txt"))))
        else:
            globals()[s]()


if __name__ == "__main__":
    main()
