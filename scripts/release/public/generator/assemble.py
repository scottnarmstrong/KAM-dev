#!/usr/bin/env python3
"""Assemble the hand-shaped parts of the package from LG00's generated tree (untrusted tooling; the kernel re-checks).

Writes into OUT (a directory laid out like the repository):
- `LG00/<T>/Data/Cert.lean`: the certificate with its advice and witnesses left empty (`prod_cert_gen.cert_text`,
  KAM-dev), from the complete certificate `LG00Audit/<T>/CertAudited.lean`;
- `LG00/{TP,TPP,Box}/Balls/T38a.lean`, `T38b.lean`, `T38.lean`: the ball-pass chunk 38 split in two at its stored halves
  (`gen_port.split_ball_chunk`, KAM-dev), from the unsplit chunk `inputs/originals/<T>_T38.lean.in`;
- `LG00/<T>/Main.lean`: the torus theorem's statement, proved from the packed route's `pk_kamTorus`, from LG00's
  statement file `inputs/originals/<T>_Main.lean.in`; `LG00/<T>/Packed.lean`: the names the confinement assembly reads;
- `LG00Audit/<T>/Fields.lean`, `LG00Audit/<T>/Statement.lean`, `LG00Audit/Confinement.lean`, `LG00Audit.lean`, and
  the root `LG00.lean`.
Usage: python3 -I generator/assemble.py OUT    (run from the repository's root; KAM_DEV: a checkout of KAM-dev at the
       pinned commit, by default the one Lake fetched into `.lake/packages/kam`)
"""
import importlib.util
import os
import re
import shutil
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, ".."))
KAM_DEV = os.environ.get("KAM_DEV", os.path.join(REPO, ".lake", "packages", "kam"))
sys.path[:0] = [HERE, os.path.join(KAM_DEV, "scripts", "packed")]
ORIG = os.path.join(HERE, "inputs", "originals")
TREES = ("TP", "TPP")
COPY = ("/-\nCopyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.\nReleased under Apache 2.0 "
        "license as described in the file LICENSE.\nAuthors: Scott Armstrong, Zohar Komargodski\n-/\nmodule\n\n")
FIELDS = ["params", "ham", "weightH", "centre", "radius", "freqBox", "emb", "weight", "gramInv", "torsInv", "piEnc",
          "expHalvings", "expOrder"]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def write(out, rel, text):
    p = os.path.join(out, rel)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    open(p, "w", encoding="utf-8").write(text)


def certificates(out):
    pcg = load("prod_cert_gen", os.path.join(KAM_DEV, "scripts", "packed", "prod_cert_gen.py"))
    for t in TREES:
        aud = open(os.path.join(REPO, "LG00Audit", t, "CertAudited.lean"), encoding="utf-8").read()
        src = aud.replace("namespace LG00.%s.Audited\n" % t, "namespace LG00.%s\n" % t, 1)
        src = src.replace("\nend LG00.%s.Audited\n" % t, "\nend LG00.%s\n" % t, 1)
        new = pcg.cert_text(src, "LG00", t)
        new, n = re.subn(r"its torus and parameters\. The packed route's copy\s*\([^)]*\): no advice, no witnesses\.",
                         "its torus and parameters, with the multiplication advice and the arithmetic witnesses left "
                         "empty (no statement reads them). The complete certificate, and `rfl` on every other field: "
                         "`LG00Audit.%s`." % t, new)
        assert n == 1, t
        write(out, "LG00/%s/Data/Cert.lean" % t, new)


def splits(out):
    gp = load("gen_port", os.path.join(KAM_DEV, "scripts", "packed", "gen_port.py"))
    tmp = tempfile.mkdtemp()
    try:
        for t in TREES + ("Box",):          # the ball pass with its unsplit chunk, as split_ball_chunk reads it
            d = os.path.join(tmp, "LG00", t, "Balls")
            shutil.copytree(os.path.join(REPO, "LG00", t, "Balls"), d)
            shutil.copy2(os.path.join(ORIG, "%s_T38.lean.in" % t), os.path.join(d, "T38.lean"))
            for m, txt in gp.split_ball_chunk(tmp, t, "LG00", 38, lambda x, p: x).items():
                txt = re.sub(r" \(split in two by [\w-]+'s `gen_port\.py`\s+at the boundary", " (split in two at the "
                             "boundary", txt)
                txt = re.sub(r"; the unsplit chunk needs \d+ GB", "", txt)
                write(out, os.path.join(*m.split(".")) + ".lean", txt)
    finally:
        shutil.rmtree(tmp)


def mains(out):
    for t in TREES:
        src = open(os.path.join(ORIG, "%s_Main.lean.in" % t), encoding="utf-8").read()
        imps = re.search(r"^(public import .*\n)+", src, re.M)
        src = src.replace(imps.group(0), "public import LG00.%s.PK.MainJ\npublic import LG00.%s.Final.Static\n"
                          "public import LG00.%s.Balls.HamBounds\npublic import LG00.Physical.HamIdentity\n"
                          % (t, t, t), 1)
        a = re.search(r"\nProved from the kernel check of `lg00Cert`.*?the window lemma\. -/\n", src, re.S)
        src = src.replace(a.group(0), "\nProved by the packed jet route (`pk_kamTorus`, `LG00.%s.PK.MainJ`:\n"
                          "`checkV2With_jetSharp_sound` with `jetBase` and `routeARefinedPackedSJ`). -/\n" % t, 1)
        stmt = re.search(r"theorem lg00_kamTorus :\n(.*?) := by\n(.*?)\n\n", src, re.S)
        src = src.replace(stmt.group(0), "theorem lg00_kamTorus :\n%s :=\n  pk_kamTorus\n\n" % stmt.group(1), 1)
        write(out, "LG00/%s/Main.lean" % t, src)
        om = re.search(r"theorem lg00_kamTorusStatement : LG00TorusStatement lg00Cert (\w+) (\w+)", src)
        write(out, "LG00/%s/Packed.lean" % t, COPY + (
            "public import LG00.%(t)s.Main\npublic import LG00.Confinement.Main\npublic import "
            "LG00.Confinement.InitialPoint\n\n/-!\n# LG00 %(t)s: the packed route's theorems under the names the "
            "confinement assembly reads\n\nThe torus theorems of `LG00.%(t)s.Main` under the names the confinement "
            "assembly reads.\n-/\n\n@[expose] public noncomputable section\n\nnamespace LG00.%(t)s\n\nopen KAM "
            "KAM.Certificate LG00 LG00.Confinement KAM.CertificateSharp.V2\n\n/-- The torus theorem "
            "`lg00_kamTorus`, under the name the confinement assembly reads. -/\n"
            "theorem lg00_kamTorus_packed :\n%(stmt)s :=\n  lg00_kamTorus\n\n/-- `lg00_kamTorusStatement`, under "
            "the name the confinement assembly reads. -/\n"
            "theorem lg00_kamTorusStatement_packed : LG00TorusStatement lg00Cert %(om)s %(w)s :=\n"
            "  lg00_kamTorusStatement\n\n/-- KAM-dev's `CertifiedTorus` of the certificate, from the packed route. "
            "-/\ntheorem lg00_certifiedTorus_packed : "
            "CertifiedTorus lg00Cert %(om)s :=\n  (lg00_certifiedTorus_iff lg00Cert %(om)s).mpr\n    (let ⟨Kinf, sinf, "
            "h, _⟩ := lg00_kamTorus.2.2; ⟨Kinf, sinf, h⟩)\n\n/-- The Hamiltonian bounds (`checkHamBounds` of the "
            "certificate), under the name the confinement\nassembly reads. -/\ntheorem "
            "lg00_hamBounds_packed : checkHamBounds lg00Cert = true :=\n  lg00_hamBounds\n\nend LG00.%(t)s\n")
            % dict(t=t, stmt=stmt.group(1), om=om.group(1), w=om.group(2)))
    write(out, "LG00.lean", COPY + "public import LG00.Confinement.Theorem1\npublic import LG00.TP.Packed\npublic "
          "import LG00.TPP.Packed\n\n/-!\n# LG00\n\nThe kernel-checked KAM tori of Locatelli–Giorgilli's secular "
          "Sun–Jupiter–Saturn model. The root of\nthe default library `LG00`: `LG00.Confinement.lg00_confinement` "
          "and the two torus theorems\n`LG00.TP.lg00_kamTorus`, `LG00.TPP.lg00_kamTorus` (with the names the "
          "confinement assembly reads,\n`LG00.<T>.Packed`), by the packed jet route. -/\n")


CONGR_BODY = "public import KAM.Certificate.Defs\n\n/-!\n# The static check depends only on the fields it reads\n\n`checkStatic` reads a certificate's parameters, frequency box, domain (centre and radius), the\ntwo weights, the exponential data and the enclosure of `π`: two certificates that agree on these\nfields pass it together (`checkStatic_congr`, for any two certificates).\n-/\n\n@[expose] public section\n\nnamespace LG00Audit\n\nopen KAM KAM.Certificate\n\ntheorem checkStatic_congr {n : ℕ} {α : Type} [CertArith α] {c c' : TorusCertificate n α}\n    (hp : c.params = c'.params) (hf : c.freqBox = c'.freqBox) (hce : c.centre = c'.centre)\n    (hr : c.radius = c'.radius) (hw : c.weight = c'.weight) (hh : c.expHalvings = c'.expHalvings)\n    (ho : c.expOrder = c'.expOrder) (hwh : c.weightH = c'.weightH) (hpi : c.piEnc = c'.piEnc) :\n    checkStatic c = checkStatic c' := by\n  unfold checkStatic\n  rw [hp, hf, hce, hr, hw, hh, ho, hwh, hpi]\n\nend LG00Audit\n"
CHECKS = "public import LG00.%(t)s.Main\npublic import LG00Audit.%(t)s.Fields\npublic import LG00Audit.Congr\npublic import KAM.CertificateSharp.Packed.CertCongr\n\n/-!\n# LG00 %(t)s: the static check and the Hamiltonian bounds of the complete certificate\n\n`conf_static` and `conf_hamBounds` of `LG00.%(t)s.Main` about the complete certificate, carried\nover by the congruence lemmas on the fields the two checks read (`Fields`); no check is evaluated.\n-/\n\n@[expose] public noncomputable section\n\nnamespace LG00Audit.%(t)s\n\nopen KAM KAM.Certificate\n\n/-- `conf_static` about the complete certificate. -/\ntheorem conf_static_audited : checkStatic LG00.%(t)s.Audited.lg00Cert = true :=\n  (checkStatic_congr params_eq freqBox_eq centre_eq radius_eq weight_eq expHalvings_eq expOrder_eq\n    weightH_eq piEnc_eq).symm.trans LG00.%(t)s.conf_static\n\n/-- `conf_hamBounds` about the complete certificate. -/\ntheorem conf_hamBounds_audited : checkHamBounds LG00.%(t)s.Audited.lg00Cert = true :=\n  (KAM.CertificateSharp.Packed.checkHamBounds_congr ham_eq weightH_eq centre_eq radius_eq\n    expOrder_eq (congrArg CertParams.M params_eq)).symm.trans LG00.%(t)s.conf_hamBounds\n\nend LG00Audit.%(t)s\n"


def audit(out):
    for t in TREES:
        c, a = "LG00.%s.lg00Cert" % t, "LG00.%s.Audited.lg00Cert" % t
        one = lambda f: "theorem %s_eq : %s.%s = %s.%s := rfl\n\n" % (f, c, f, a, f)
        two = lambda f: "theorem %s_eq :\n    %s.%s = %s.%s :=\n  rfl\n\n" % (f, c, f, a, f)
        body = "".join(one(f) if len(one(f).split("\n")[0]) <= 100 else two(f) for f in FIELDS)
        body += "".join("/-- The model configuration, its advice emptied. -/\ntheorem %s_eq :\n    %s.%s = { %s.%s "
                        "with advice := [] } :=\n  rfl\n\n" % (f, c, f, a, f) for f in ("cfgFull", "cfgLow"))
        body += "/-- No witnesses. -/\ntheorem wit_eq : %s.wit = ⟨[], [], [], []⟩ := rfl\n" % c
        write(out, "LG00Audit/%s/Fields.lean" % t, COPY + "public import LG00.%s.Data.Cert\npublic import "
              "LG00Audit.%s.CertAudited\n\n/-!\n# LG00 %s: the shipped certificate is the complete one with its advice "
              "and witnesses left empty\n\n`LG00.%s.lg00Cert` (the shipped certificate) and `LG00.%s.Audited.lg00Cert` "
              "(the complete certificate, `LG00Audit.%s.CertAudited`) have the same fields, by `rfl`, except the "
              "advice of the two model configurations and the witnesses, which the shipped certificate leaves empty. "
              "No statement reads them. -/\n\n@[expose] public noncomputable section\n\nnamespace "
              "LG00Audit.%s\n\nopen KAM KAM.Certificate\n\n" % (t, t, t, t, t, t, t) + body +
              "\nend LG00Audit.%s\n" % t)
        main = open(os.path.join(out, "LG00", t, "Main.lean"), encoding="utf-8").read()
        stmt = re.search(r"theorem lg00_kamTorus :\n(.*?) :=\n  pk_kamTorus\n", main, re.S).group(1)
        om = re.search(r"theorem lg00_kamTorusStatement : LG00TorusStatement lg00Cert (\w+) (\w+)", main)
        opens = re.search(r"^open .*$", main, re.M).group(0)
        write(out, "LG00Audit/%s/Statement.lean" % t, COPY + "public import LG00.%s.Main\npublic import "
              "LG00Audit.%s.CertAudited\n\n/-!\n# LG00 %s: the torus theorem about the complete certificate\n\n"
              "`lg00_kamTorus` and `lg00_kamTorusStatement` with the complete certificate `Audited.lg00Cert` in place "
              "of the shipped `lg00Cert`, from the theorems about it by definitional unfolding (the two certificates "
              "differ only in the advice and the witnesses, which the statements do not read).\n-/\n\n"
              "@[expose] public noncomputable section\n\n"
              "namespace LG00.%s\n\n%s\n\n/-- `lg00_kamTorus` about the complete certificate. -/\ntheorem "
              "lg00_kamTorus_audited :\n%s :=\n  lg00_kamTorus\n\n/-- `lg00_kamTorusStatement` about the complete "
              "certificate. -/\ntheorem lg00_kamTorusStatement_audited :\n    LG00TorusStatement Audited.lg00Cert %s "
              "%s :=\n  lg00_kamTorusStatement\n\nend LG00.%s\n"
              % (t, t, t, t, opens, re.sub(r"\blg00Cert\b", "Audited.lg00Cert", stmt), om.group(1), om.group(2), t))
    th = open(os.path.join(REPO, "LG00", "Confinement", "Theorem1.lean"), encoding="utf-8").read()
    stmt = re.search(r"theorem lg00_confinement :\n(.*?) := by\n", th, re.S).group(1)
    for t in TREES:
        stmt = stmt.replace("LG00.%s.lg00Cert" % t, "LG00.%s.Audited.lg00Cert" % t)
    opens = re.search(r"^open .*$", th, re.M).group(0)
    write(out, "LG00Audit/Confinement.lean", COPY + "public import LG00.Confinement.Theorem1\npublic import "
          "LG00Audit.TP.CertAudited\npublic import LG00Audit.TPP.CertAudited\n\n/-!\n# Theorem 1 about the complete "
          "certificates\n\n`lg00_confinement` with the complete certificates in place of the shipped ones, from the "
          "theorem about them by definitional unfolding (they differ only in the advice and the witnesses, which the "
          "statement does not read). -/\n\n"
          "@[expose] public noncomputable section\n\nnamespace LG00.Confinement\n\n%s\n\n/-- `lg00_confinement` "
          "about the complete certificates. -/\ntheorem "
          "lg00_confinement_audited :\n%s :=\n  lg00_confinement\n\nend LG00.Confinement\n" % (opens, stmt))
    write(out, "LG00Audit/Congr.lean", COPY + CONGR_BODY)
    for t in TREES:
        write(out, "LG00Audit/%s/Checks.lean" % t, COPY + CHECKS % dict(t=t))
    write(out, "LG00Audit.lean", COPY + "".join("public import LG00Audit.%s.%s\n" % (t, m) for t in TREES
                                                 for m in ("Fields", "Statement", "Checks")) +
          "public import LG00Audit.Confinement\n\n/-!\n# LG00Audit\n\nThe audit of the shipped certificates (opt-in: "
          "`lake build LG00Audit`): `rfl` on the fields, and the torus theorems and Theorem 1 about the complete "
          "certificates.\n-/\n")


def main():
    out = os.path.abspath(sys.argv[1])
    certificates(out)
    splits(out)
    mains(out)
    audit(out)
    print("assembled into %s" % out)


if __name__ == "__main__":
    main()
