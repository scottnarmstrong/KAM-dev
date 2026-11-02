#!/usr/bin/env python3
"""Sync the LG00 release package into the public repository's working tree (untrusted tooling; no commit).

Allowlist: the modules of the release's closure and of the audit's (`RELEASE_MODULES.txt`,
`RELEASE_AUDIT_MODULES.txt`), the roots `LG00.lean` and `LG00Audit.lean`, and the public furniture written here
(`lakefile.lean` with the git dependency on KAM-dev at a pinned commit, `lake-manifest.json`, `lean-toolchain`,
`.gitignore`) and copied from `scripts/release/public/` (README, LICENSE, CITATION, docs). Nothing else is copied.

The comments and docstrings of the copied modules are scrubbed of internal references (task names, workers, private
paths, internal documents, audit identifiers) by the rules below, which only rewrite text inside comments: the code is
copied byte for byte (checked: the text outside comments is unchanged). The lint then fails on any remaining
reference, anywhere in the tree.

Usage: python3 -I scripts/release/sync_public.py DEST [--kam-rev SHA]   (DEST is created or refreshed; a git
repository is initialised there without any commit: the release commit is made only at the author's sign-off)
"""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CORE = os.path.abspath(os.path.join(HERE, "..", ".."))
PKG = os.path.join(CORE, "applications", "lg00")
PUBLIC = os.path.join(HERE, "public")
KAM_URL = "https://github.com/scottnarmstrong/KAM-dev.git"
KAM_REV = "617c5ddb0b3ade0d488818b4fbb0a1c890fc1042"   # KAM-dev main: the core this package was built against

# --- the scrub: (pattern, replacement) on comment text only, applied in order ---------------------------------------
RULES = [
    # --- REVIEW-LG00-PUBLIC-1: whole sentences, matched on the private text first ---------------------------------
    # L1: the torus theorems' docstrings
    (r"# LG00 (T′|T″): the torus theorem \(generated\)\n\nThe statement of `docs/campaign/handoffs/LG00-T2-STATEMENT"
     r"\.md`;\n`scripts/sjs/lg00cert/lg00_emit_main\.py`\.",
     r"# LG00 \1: the torus theorem (generated)\n\nThe torus theorem of `\1`; its statement and its correspondence "
     r"with [LG00] are in\n`docs/STATEMENT.md`."),
    # L2: the frequency facts
    (r"`scripts/sjs/lg00cert/lg00_emit_main\.py`: `lg00_freqEncloses`",
     "The frequency facts of the certificate: `lg00_freqEncloses`"),
    # L3: the shipped certificates' docstring
    (r"`lg00Cert : TorusCertificate 2 LGF`: LG00's Hamiltonian \(11\) in the certificate's chart \(sqrt form\), its "
     r"torus and parameters: LG00's audited certificate without its advice and witnesses, which no statement reads "
     r"and the packed route does not use \(LG00 release, owner decision of 2 Nov 2026\)\. The audited certificate, "
     r"and `rfl` on every field kept here: `LG00Audit\.(TPP|TP)`\.",
     r"`lg00Cert : TorusCertificate 2 LGF`: LG00's Hamiltonian (11) in the certificate's chart (sqrt form), its torus "
     r"and parameters, with the multiplication advice and the arithmetic witnesses left empty (no statement reads "
     r"them). The complete certificate, and `rfl` on every other field: `LG00Audit.\1`."),
    # L4: the box check
    (r"(?s)`conf_boxDeriv : checkBoxDeriv LG00\.TP\.lg00Cert lg00ConfBox = true`\. This is the statement of"
     r".*?\(`LG00\.Box\.lg00BoxSlpBalls`\)\.",
     "`conf_boxDeriv : checkBoxDeriv LG00.TP.lg00Cert lg00ConfBox = true`, decided in the kernel after rewriting "
     "the certificate's jet to the literal jet (`lg00Ham_jet`), so that the kernel does not recompute the "
     "Hamiltonian's jet. The disc pass is `LG00.Box.lg00BoxSlpBalls`."),
    # L5: the common checks
    (r"`conf_commonChecks`: the statement of LG00-T2's `LG00\.conf_common` \(`LG00/ConfCommon\.lean`\), decided in "
     r"the kernel, without the box disc pass in the same module\.",
     "`conf_commonChecks`: CF1 and RB1–RB4 of the two certificates and the box, decided in the kernel."),
    # L6: the confinement assembly's last paragraph
    (r"(?s)The hypothesis-free `lg00_confinement` applies `lg00_confinement_assembly` to LG00-T2's theorems,"
     r".*?`LG00\.TPP` land\)\.",
     "The hypothesis-free theorem is `LG00.Confinement.lg00_confinement` (`LG00/Confinement/Theorem1.lean`)."),
    # L7: section numbers, not the preprint's pages
    (r"\(Sect\. 4\.3, p\. 23\)", "(Sect. 4.3)"),
    (r"Table 3 \(p\. 8\)", "Table 3 (Sect. 2.2)"),
    (r"Table 3 of LG00 \(p\. 8\)", "Table 3 of LG00 (Sect. 2.2)"),
    # L8: the internal design document
    (r" \(design section \d+(, revision \d+)?\)", ""),
    # L9: the jet bridge and the disc-pass bridges
    (r"the landed compiler's jet of the LG00 Hamiltonian equals the mirror's literal \(SO-CSPLIT mechanism M0, "
     r"`HamJet\.eq_of_segBeq`\)",
     "the jet that KAM-dev's compiler produces from `lg00Ham` equals the literal `lg00Jet` (`HamJet.eq_of_segBeq`)"),
    (r" \(SO-CSPLIT mechanism M0\)", ""),
    (r" \(SO-CSPLIT's optional item O4\)", ""),
    # L11: "landed" (merged into KAM-dev)
    (r"\(mirror of the landed compiler\)", "(mirror of KAM-dev's compiler)"),
    (r"[Tt]he landed `CertifiedTorus`", "KAM-dev's `CertifiedTorus`"),
    (r"The landed pass of a program from the reversed pass\.", "The disc pass `Slp.balls` of a program, from the "
     "reversed pass."),
    (r"the landed pass of the literal jet", "the disc pass of the literal jet"),
    (r"no landed definition changes", "no definition of KAM-dev changes"),
    (r"an unfolding of the landed body", "an unfolding of the KAM-dev definition"),
    # L12: the audit library
    (r"# LG00 (TPP|TP): the release's certificate is LG00's audited one without advice and witnesses\n\n"
     r"`LG00\.(TPP|TP)\.lg00Cert` \(the release\) and `LG00\.(TPP|TP)\.Audited\.lg00Cert` \(LG00's audited "
     r"certificate, `LG00Audit\.(TPP|TP)\.CertAudited`\) have the same fields, by `rfl`, except the advice of the two "
     r"model configurations, which the release empties, and the witnesses, which it drops \(owner decision of 2 Nov "
     r"2026\)\. No statement reads them\.",
     r"# LG00 \1: the shipped certificate is the complete one with its advice and witnesses left empty\n\n"
     r"`LG00.\2.lg00Cert` (the shipped certificate) and `LG00.\3.Audited.lg00Cert` (the complete certificate, "
     r"`LG00Audit.\4.CertAudited`) have the same fields, by `rfl`, except the advice of the two model configurations "
     r"and the witnesses, which the shipped certificate leaves empty. No statement reads them."),
    (r"in place of the release's `lg00Cert`, from the release's theorems by",
     "in place of the shipped `lg00Cert`, from the theorems about it by"),
    (r"# LG00's Theorem 1 about LG00's audited certificates", "# Theorem 1 about the complete certificates"),
    (r"in place of the release's, from the release's theorem by",
     "in place of the shipped ones, from the theorem about them by"),
    (r"The audit of the LG00 release's certificates", "The audit of the shipped certificates"),
    (r"LG00's audited certificate", "the complete certificate"),
    # L13: the packed route's names
    (r"LG00's torus theorem \(`lg00_kamTorus`, the committed statement\), under the bridge's name\.",
     "The torus theorem `lg00_kamTorus`, under the name the confinement assembly reads."),
    (r"LG00's Hamiltonian bounds \(`checkHamBounds` of LG00's certificate\), under the bridge's name\.",
     "The Hamiltonian bounds (`checkHamBounds` of the certificate), under the name the confinement assembly reads."),
    (r"under the bridge's name\.", "under the name the confinement assembly reads."),
    (r"`CertifiedTorus` of LG00's certificate, from the packed route", "`CertifiedTorus` of the certificate, from "
     "the packed route"),
    (r" \(application package `kam-lg00`, decision D51\)", ""),
    # the review of the shipped docstrings: articles and unshipped modules
    (r"kamx-adapt's real-torus", "the real-torus"),
    (r"physical corollary `lg00_physical_orbits` \(`LG00/Physical/Orbits\.lean`\); the orientation is derived from "
     r"LG00 eq\. \(2\) in AUDIT-LG00-STMT-1 §3\.",
     "solutions of Theorem 1 (`LG00.Confinement.lg00_confinement`); the orientation is derived from LG00 eq. (2)."),
    (r" \(used by the physical corollary\)", ""),
    (r"theorems about LG00's own certificates", "theorems about the two certificates"),
    # L14: build notes, the assembly's heading
    (r"# LG00-CONF final assembly: the confinement theorem at LG00's two certificates",
     "# The confinement theorem at the two certificates"),
    (r"; built once, above 4 GiB", ""),
    (r"; the unsplit chunk needs \d+ GB", ""),
    # generated-module provenance lines
    (r"Generated by `scripts/packed/gen_packed\.py` \(V2-PACKED-GEN\) from `LG00/(TPP|TP)`\.",
     r"Generated from the certificate tree `LG00/\1`."),
    (r" \(`scripts/packed/jet_prod_gen\.py`, V2-PACKED-PROD; data of\n`lg00-app [0-9a-f]+`\)", " (generated)"),
    (r" \(`scripts/packed/jet_prod_gen\.py`, V2-PACKED-PROD; data of `lg00-app [0-9a-f]+`\)", " (generated)"),
    (r" \(split in two by V2-PACKED-GEN's `gen_port\.py`\n?at the boundary", r" (split in two at the boundary"),
    (r"\(generated by `scripts/sjs/lg00cert/lg00_cert_gen\.py`\)", "(generated)"),
    (r" \(`scripts/sjs/lg00cert/lg00_emit_\w+\.py`\)", ""),
    (r"\n\n`scripts/sjs/lg00cert/lg00_emit_conf\.py (box|torus)`( \(LG00-CONF revision \d+, section \w+\))?\.\n",
     "\n"),
    (r"`scripts/sjs/lg00cert/lg00_emit_\w+\.py`( \w+)?", "the certificate generator"),
    (r"# LG00-CERT final: ", "# LG00 certificate: "),
    (r"# LG00-CERT pilot: ", "# "),
    (r"# LG00-CERT: ", "# "),
    (r"# LG00-CONF final assembly: ", "# The confinement theorem: "),
    (r"# LG00-CONF: ", "# "),
    (r"# LG00-PHYS: ", "# "),
    # workers and teams
    (r"kamx-packed's own wanted nodes", "the chains' own wanted nodes"),
    (r"kamx-[\w-]+'s ", ""),
    (r" \(kamx-[\w-]+\)", ""),
    (r"of kamx-packed \(", "("),
    # internal task names
    (r"LG00-CONF's assembly", "the confinement assembly"),
    (r" \(LG00-CONF revision \d+(, section \w+)?\)", ""),
    (r" \(LG00-CONF TF\d+\)", ""),
    (r"LG00-T2's ", "the "),
    (r"LG00-PHYS's ", ""),
    (r" \(LG00-PHYS\)", ""),
    (r"Proof \(LG00-PHYS\):", "Proof:"),
    (r"\n?Split from the generated draft `Main\.lean` \(LG00-SPLIT, [\d-]+\); hand-maintained from here on\n"
     r"\(owner: LG00-PHYS\)\. No proof holes\.", ""),
    # internal documents and audits
    (r"\s*\(`docs/campaign/design/LG00-CONFINEMENT\.md`, section \d+, revision \d+\)", ""),
    (r"`docs/campaign/design/LG00-CONFINEMENT\.md`, section \d+ \(filled in when `LG00\.TP`, `LG00\.TPP` land\)",
     "the design of the confinement argument"),
    (r"The binders are mapped to the paper in `docs/campaign/handoffs/LG00-STATEMENT\.md`\n\(audit: AUDIT-LG00-STMT-1, "
     r"PASS WITH CHANGES\) and, for the tori `T′` and `T″`, in\n`docs/campaign/handoffs/LG00-T2\.md` \(audit: "
     r"AUDIT-LG00-T2-STMT-1, PASS WITH CHANGES\)\.",
     "The binders are mapped to the paper in `docs/STATEMENT.md`."),
    (r"The statement of `docs/campaign/handoffs/LG00-T2-STATEMENT\.md`;", "The statement of `docs/STATEMENT.md`;"),
    (r" \(design section \d+, Revision C; AUDIT-LG00-CONF-PACKED-1 C1, C2\)", ""),
    (r" \(AUDIT-LG00-T2-STMT-1 F\d+\)", ""),
    (r" in AUDIT-LG00-STMT-1 §\d+", " (`docs/STATEMENT.md`)"),
    (r"AUDIT-LG00-STMT-1 §\d+: ", ""),
    (r"\(AUDIT-LG00-STMT-1 §\d+, ", "("),
    (r"deviation D-CONF-1", "deviation 1, `docs/ERRATA-AND-DEVIATIONS.md`"),
    # the release's own wording
    (r"package `kam-lg00`, decision D51\)", "package `lg00-confinement`)"),
    (r"`LG00`, the LG00 release \(LG00-RELEASE\): `LG00\.Confinement\.lg00_confinement`( \(kamx-conf\))? and",
     "`LG00`: `LG00.Confinement.lg00_confinement` and"),
    (r" Its import\nclosure is the release \(`RELEASE_MODULES\.txt`, `RELEASE_MANIFEST\.tsv`\);\nthe landed route's "
     r"modules are not part of it\.", ""),
    (r"; LG00-RELEASE\)", ")"),
    (r"The names and types of kamx-pk-cons' bridge `LG00B\.(TPP|TP)\.Main` \(V2-PACKED-CONS-BRIDGE\), which\n"
     r"stated the packed route's theorem about a copy of the certificate at LG00's constants\. In the\n"
     r"release the packed route runs at LG00's own constants, so these are LG00's own theorems\n"
     r"\(`LG00\.(TPP|TP)\.Main`\), and no copy or bridge exists \(LG00-RELEASE\)\.",
     r"The torus theorems of `LG00.\1.Main` under the names the confinement assembly reads."),
    (r"witnesses, which it drops \(owner decision of 2 Nov 2026\)\.", "witnesses, which it drops."),
    (r"\n\(LG00 release, owner decision of 2 Nov 2026\)\. The audited certificate", "\nThe audited certificate"),
    (r"\(owner ruling, 2 Nov 2026: per library, never\na `set_option` line, never the core\)", "(a Lake option)"),
    # --- REVIEW-LG00-PUBLIC-1: words, applied last ---------------------------------------------------------------
    (r" \((B2|B3b)\)", ""),                                   # L10: internal work items
    (r"\blanded ", ""),                                         # L11
    (r" at LG00's own constants", ""),                          # L1, L13
    (r"(?m)^# ([a-z])", lambda m: "# " + m.group(1).upper()),   # a heading left in lower case by a removal
]
# the lint: none of these may remain anywhere in the shipped tree
FORBIDDEN = re.compile(
    r"kamx-|\bV2-[A-Z]|\bLG00-(T2|CONF|STMT|SPLIT|PHYS|CERT|RELEASE|APP)|\bAUDIT-|owner (decision|ruling)|"
    r"orchestrator|handoff|worktree|campaign|/home/|/tmp/|docs/campaign|scripts/(sjs|release)|lg00-app|"
    r"lg00-conf\d*\b|\brun18\b|\bD51\b|D-CONF|RELEASE_MODULES|RELEASE_MANIFEST|LG00B\b|LG00P\b|Claude|"
    # REVIEW-LG00-PUBLIC-1's extended lint (phrases: `checkConfCommon`, the modules `….Data.B2` are code)
    r"\((B2|B3b)\)|\bB3b\b|\bA gate\b|SO-CSPLIT|\b[Ll]anded\b|design section|ConfCommon\.lean|\bconf_common\b|"
    r"LG00Packed|applications/|\b[Tt]he release\b|[Rr]elease's|LG00's audited|committed statement|bridge's name|"
    r"own constants|scratch package|one-ulp attack|\bp\. \d|\brevision \d|application package|item O4|"
    r"mechanism M0|\bLG00-T2\b|\bpilot\b")
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)


FLEX = [(re.sub(r"(\\n|\n| )+", r"\\s+", p), r) for p, r in RULES]     # a space or line break: any whitespace


def reflow(c, width=100):
    """Re-wrap the items of a comment that have a line over `width`: an item is a paragraph or a bullet or numbered
    item of one (kept with its hanging indent); items within `width`, headings, tables and code blocks are kept as
    they are, and code spans (`…`) are never broken."""
    if all(len(l) <= width for l in c.split("\n")):
        return c
    import textwrap
    item = re.compile(r"\s*([*-]|\d+\.) ")
    out = []
    for para in re.split(r"\n\s*\n", c):
        lines = para.split("\n")
        if any(l.lstrip().startswith(("```", "#", "|")) for l in lines) or all(len(l) <= width for l in lines):
            out.append(para)
            continue
        items, cur = [], []
        for l in lines:                          # bullets and numbered items start new items
            if item.match(l) and cur:
                items.append(cur)
                cur = []
            cur.append(l)
        items.append(cur)
        wrapped = []
        for it in items:
            if all(len(l) <= width for l in it):
                wrapped.append("\n".join(it))
                continue
            m = item.match(it[0])
            ws = it[0][:len(it[0]) - len(it[0].lstrip())]
            hang = " " * len(m.group(0)) if m else ws
            body = " ".join(x.strip() for x in it)
            body = re.sub(r"`[^`]*`", lambda k: k.group(0).replace(" ", "\x00"), body)   # code spans: unbreakable
            wrapped.append(textwrap.fill(body, width=width, initial_indent=ws, subsequent_indent=hang,
                                         break_long_words=False, break_on_hyphens=False).replace("\x00", " "))
        out.append("\n".join(wrapped))
    return "\n\n".join(out)


def scrub(text):
    def fix(m):
        c = m.group(0)
        for p, r in FLEX:
            c = re.sub(p, r, c)
        return reflow(c) if c != m.group(0) else c
    out = COMMENT.sub(fix, text)
    assert COMMENT.sub("", out) == COMMENT.sub("", text), "the scrub changed code"
    return out


def lakefile():
    src = open(os.path.join(PKG, "lakefile.lean"), encoding="utf-8").read()
    opts = re.search(r"def lg00LeanOptions : Array LeanOption := #\[.*?\n\]", src, re.S).group(0)
    return ('import Lake\n\nopen Lake DSL\n\n/-- Kernel-checked KAM tori of Locatelli–Giorgilli\'s secular '
            'Sun–Jupiter–Saturn model and the\nconfinement of the Table 3 orbit between them, on top of the KAM '
            'library `kam` (KAM-dev, pinned). -/\npackage «lg00-confinement» where\n\nrequire kam from git\n  "%s" @ '
            '"%s"\n\n/-- The Lean options of `kam`. -/\n%s\n\n/-- The torus theorems and the confinement theorem: '
            'the root `LG00.lean` and its import\nclosure. -/\n@[default_target]\nlean_lib «LG00» where\n'
            '  leanOptions := lg00LeanOptions\n\n/-- The jet chains of both tori, several block theorems per module, '
            'checked one after another\n(`Elab.async false`, an option of this library only). -/\nlean_lib '
            '«LG00Chains» where\n  leanOptions := lg00LeanOptions.push ⟨`Elab.async, false⟩\n\n/-- The audit of the '
            'certificates (opt-in: `lake build LG00Audit`): LG00\'s certificates\nwith their advice and witnesses, '
            '`rfl` on every field the shipped certificates keep, and the\ntheorems about them. -/\nlean_lib '
            '«LG00Audit» where\n  leanOptions := lg00LeanOptions\n' % (KAM_URL, KAM_REV, opts))


def manifest():
    m = json.load(open(os.path.join(PKG, "lake-manifest.json")))
    pk = [p for p in m["packages"] if p["name"] != "kam"]
    kam = {"url": KAM_URL, "type": "git", "subDir": None, "scope": "", "rev": KAM_REV, "name": "kam",
           "manifestFile": "lake-manifest.json", "inputRev": KAM_REV, "inherited": False,
           "configFile": "lakefile.lean"}
    return json.dumps({"version": m["version"], "packagesDir": ".lake/packages", "packages": [kam] + pk,
                       "name": "«lg00-confinement»", "lakeDir": ".lake", "fixedToolchain": False}, indent=1,
                      ensure_ascii=False) + "\n"


def main():
    dest = os.path.abspath(sys.argv[1])
    global KAM_REV
    if "--kam-rev" in sys.argv:
        KAM_REV = sys.argv[sys.argv.index("--kam-rev") + 1]
    mods = sorted(set(open(os.path.join(PKG, "RELEASE_MODULES.txt")).read().split()) |
                  set(open(os.path.join(PKG, "RELEASE_AUDIT_MODULES.txt")).read().split()))
    os.makedirs(dest, exist_ok=True)
    for d in os.listdir(dest):                 # refresh: everything but the git directory is rewritten
        if d != ".git":
            p = os.path.join(dest, d)
            shutil.rmtree(p) if os.path.isdir(p) else os.remove(p)
    for m in mods:
        rel = os.path.join(*m.split(".")) + ".lean"
        out = os.path.join(dest, rel)
        os.makedirs(os.path.dirname(out), exist_ok=True)
        open(out, "w", encoding="utf-8").write(scrub(open(os.path.join(PKG, rel), encoding="utf-8").read()))
    open(os.path.join(dest, "lakefile.lean"), "w", encoding="utf-8").write(lakefile())
    open(os.path.join(dest, "lake-manifest.json"), "w", encoding="utf-8").write(manifest())
    shutil.copy2(os.path.join(PKG, "lean-toolchain"), os.path.join(dest, "lean-toolchain"))
    open(os.path.join(dest, ".gitignore"), "w").write("/.lake/\n__pycache__/\n")
    if os.path.isdir(PUBLIC):
        for d, ds, fs in os.walk(PUBLIC):
            ds[:] = [x for x in ds if x != "__pycache__"]   # Python's byte code, never shipped
            for f in fs:
                rel = os.path.relpath(os.path.join(d, f), PUBLIC)
                os.makedirs(os.path.dirname(os.path.join(dest, rel)) or dest, exist_ok=True)
                shutil.copy2(os.path.join(d, f), os.path.join(dest, rel))
    # the lint
    bad = []
    for d, ds, fs in os.walk(dest):
        ds[:] = [x for x in ds if x not in (".git", ".lake")]
        if os.path.basename(d) == "__pycache__":
            bad.append("%s: byte code directory" % os.path.relpath(d, dest))
        for f in fs:
            p = os.path.join(d, f)
            try:
                t = open(p, encoding="utf-8").read()
            except UnicodeDecodeError:
                continue
            if FORBIDDEN.search(t):                   # the whole file first, then its lines
                for i, line in enumerate(t.split("\n"), 1):
                    if FORBIDDEN.search(line):
                        bad.append("%s:%d: %s" % (os.path.relpath(p, dest), i, line.strip()[:140]))
            if f.endswith(".lean"):                   # comments within 100 columns (generated data excepted)
                for c in COMMENT.findall(t):
                    for line in c.split("\n"):
                        if len(line) > 100:
                            bad.append("%s: a comment line of %d characters" % (os.path.relpath(p, dest), len(line)))
    if not os.path.isdir(os.path.join(dest, ".git")):
        subprocess.run(["git", "init", "-q", "-b", "main", dest], check=True)
    n = sum(len(fs) for _, _, fs in os.walk(dest) if ".git" not in _)
    print("synced %d modules into %s; lint findings: %d" % (len(mods), dest, len(bad)))
    for b in bad[:60]:
        print("  " + b)
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
