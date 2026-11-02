#!/usr/bin/env python3
"""Assemble the hand-shaped parts of the package from LG00's generated tree (untrusted tooling; the kernel re-checks).

Writes into OUT (a directory laid out like the repository):
- `LG00/<T>/Data/Cert.lean`: LG00's certificate without its advice and witnesses (`prod_cert_gen.cert_text`, KAM-dev),
  from the complete certificate `LG00Audit/<T>/CertAudited.lean`;
- `LG00/{TP,TPP,Box}/Balls/T38a.lean`, `T38b.lean`, `T38.lean`: the ball-pass chunk 38 split in two at its stored halves
  (`gen_port.split_ball_chunk`, KAM-dev), from the unsplit chunk `inputs/originals/<T>_T38.lean.in`;
- `LG00/<T>/Main.lean`: the torus theorem's statement, proved from the packed route's `pk_kamTorus`, from LG00's
  statement file `inputs/originals/<T>_Main.lean.in`; `LG00/<T>/Packed.lean`: the names the confinement assembly reads;
- `LG00Audit/<T>/Fields.lean`, `LG00Audit/<T>/Statement.lean`, `LG00Audit/Confinement.lean`, `LG00Audit.lean`, and
  the root `LG00.lean`.
Usage: python3 -I generator/assemble.py OUT    (run from the repository's root; KAM_DEV: a checkout of KAM-dev at the
       pinned commit, by default the one Lake fetched into `.lake/packages/kam`)
"""
import hashlib  # noqa: F401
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
        stmt = re.search(r"theorem lg00_kamTorus :\n(.*?) := by\n(.*?)\n\n", src, re.S)
        src = src.replace(stmt.group(0), "theorem lg00_kamTorus :\n%s :=\n  pk_kamTorus\n\n" % stmt.group(1), 1)
        write(out, "LG00/%s/Main.lean" % t, src)
        om = re.search(r"theorem lg00_kamTorusStatement : LG00TorusStatement lg00Cert (\w+) (\w+)", src)
        write(out, "LG00/%s/Packed.lean" % t, COPY + (
            "public import LG00.%(t)s.Main\npublic import LG00.Confinement.Main\npublic import "
            "LG00.Confinement.InitialPoint\n\n/-!\n# LG00 %(t)s: the torus theorems under the names the confinement "
            "assembly reads\n-/\n\n@[expose] public noncomputable section\n\nnamespace LG00.%(t)s\n\nopen KAM "
            "KAM.Certificate LG00 LG00.Confinement KAM.CertificateSharp.V2\n\n/-- `lg00_kamTorus`. -/\n"
            "theorem lg00_kamTorus_packed :\n%(stmt)s :=\n  lg00_kamTorus\n\n/-- `lg00_kamTorusStatement`. -/\n"
            "theorem lg00_kamTorusStatement_packed : LG00TorusStatement lg00Cert %(om)s %(w)s :=\n"
            "  lg00_kamTorusStatement\n\n/-- The certified torus. -/\ntheorem lg00_certifiedTorus_packed : "
            "CertifiedTorus lg00Cert %(om)s :=\n  (lg00_certifiedTorus_iff lg00Cert %(om)s).mpr\n    (let ⟨Kinf, sinf, "
            "h, _⟩ := lg00_kamTorus.2.2; ⟨Kinf, sinf, h⟩)\n\n/-- The Hamiltonian bounds. -/\ntheorem "
            "lg00_hamBounds_packed : checkHamBounds lg00Cert = true :=\n  lg00_hamBounds\n\nend LG00.%(t)s\n")
            % dict(t=t, stmt=stmt.group(1), om=om.group(1), w=om.group(2)))
    write(out, "LG00.lean", COPY + "public import LG00.Confinement.Theorem1\npublic import LG00.TP.Packed\npublic "
          "import LG00.TPP.Packed\n\n/-!\n# LG00\n-/\n")


def audit(out):
    for t in TREES:
        c, a = "LG00.%s.lg00Cert" % t, "LG00.%s.Audited.lg00Cert" % t
        one = lambda f: "theorem %s_eq : %s.%s = %s.%s := rfl\n\n" % (f, c, f, a, f)
        two = lambda f: "theorem %s_eq :\n    %s.%s = %s.%s :=\n  rfl\n\n" % (f, c, f, a, f)
        body = "".join(one(f) if len(one(f).split("\n")[0]) <= 100 else two(f) for f in FIELDS)
        body += "".join("theorem %s_eq :\n    %s.%s = { %s.%s with advice := [] } :=\n  rfl\n\n" % (f, c, f, a, f)
                        for f in ("cfgFull", "cfgLow"))
        body += "theorem wit_eq : %s.wit = ⟨[], [], [], []⟩ := rfl\n" % c
        write(out, "LG00Audit/%s/Fields.lean" % t, COPY + "public import LG00.%s.Data.Cert\npublic import "
              "LG00Audit.%s.CertAudited\n\n/-!\n# Fields\n-/\n\n@[expose] public noncomputable section\n\nnamespace "
              "LG00Audit.%s\n\nopen KAM KAM.Certificate\n\n" % (t, t, t) + body + "\nend LG00Audit.%s\n" % t)
        main = open(os.path.join(out, "LG00", t, "Main.lean"), encoding="utf-8").read()
        stmt = re.search(r"theorem lg00_kamTorus :\n(.*?) :=\n  pk_kamTorus\n", main, re.S).group(1)
        om = re.search(r"theorem lg00_kamTorusStatement : LG00TorusStatement lg00Cert (\w+) (\w+)", main)
        opens = re.search(r"^open .*$", main, re.M).group(0)
        write(out, "LG00Audit/%s/Statement.lean" % t, COPY + "public import LG00.%s.Main\npublic import "
              "LG00Audit.%s.CertAudited\n\n/-!\n# Statement\n-/\n\n@[expose] public noncomputable section\n\n"
              "namespace LG00.%s\n\n%s\n\ntheorem lg00_kamTorus_audited :\n%s :=\n  lg00_kamTorus\n\ntheorem "
              "lg00_kamTorusStatement_audited :\n    LG00TorusStatement Audited.lg00Cert %s %s :=\n  "
              "lg00_kamTorusStatement\n\nend LG00.%s\n"
              % (t, t, t, opens, re.sub(r"\blg00Cert\b", "Audited.lg00Cert", stmt), om.group(1), om.group(2), t))
    th = open(os.path.join(REPO, "LG00", "Confinement", "Theorem1.lean"), encoding="utf-8").read()
    stmt = re.search(r"theorem lg00_confinement :\n(.*?) := by\n", th, re.S).group(1)
    for t in TREES:
        stmt = stmt.replace("LG00.%s.lg00Cert" % t, "LG00.%s.Audited.lg00Cert" % t)
    opens = re.search(r"^open .*$", th, re.M).group(0)
    write(out, "LG00Audit/Confinement.lean", COPY + "public import LG00.Confinement.Theorem1\npublic import "
          "LG00Audit.TP.CertAudited\npublic import LG00Audit.TPP.CertAudited\n\n/-!\n# Confinement\n-/\n\n"
          "@[expose] public noncomputable section\n\nnamespace LG00.Confinement\n\n%s\n\ntheorem "
          "lg00_confinement_audited :\n%s :=\n  lg00_confinement\n\nend LG00.Confinement\n" % (opens, stmt))
    write(out, "LG00Audit.lean", COPY + "".join("public import LG00Audit.%s.%s\n" % (t, m) for t in TREES
                                                 for m in ("Fields", "Statement")) +
          "public import LG00Audit.Confinement\n\n/-!\n# LG00Audit\n-/\n")


def main():
    out = os.path.abspath(sys.argv[1])
    certificates(out)
    splits(out)
    mains(out)
    audit(out)
    print("assembled into %s" % out)


if __name__ == "__main__":
    main()
