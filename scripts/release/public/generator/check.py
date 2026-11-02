#!/usr/bin/env python3
"""Regenerate the package's generated modules and compare their Lean code with the repository's.

Stages (untrusted tooling: whatever it writes, the kernel checks when the package is built):
1. the mirrors of the four jet chains: KAM-dev's `jet_low_gen.py --mirror-only` on `inputs/chains/<T>_<S>.json`;
2. the grouped chains `LG00Chains/<T>/Jet/<S>/`: `jet_prod_gen.py` (this directory);
3. the packed modules `LG00/<T>/PK/` and `LG00/PKFormat.lean`: `gen_packed.py` (this directory), on LG00's
   certificate tree (the repository's `LG00/<T>/` with LG00's statement file and complete certificate);
4. the assembled modules: `assemble.py`.
Then every regenerated module is compared with the repository's: the Lean code outside comments must be identical,
token for token, and the whole text, comments included, word for word (the shipped comments are wrapped at 100
columns, so line breaks may differ).
Usage: python3 -I generator/check.py WORKDIR [--jobs N]
       (from the repository's root; KAM_DEV: a checkout of KAM-dev at the pinned commit, by default the one Lake
       fetched into `.lake/packages/kam`; about 3 GB of memory per mirror, N mirrors at a time, default 2)
"""
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, ".."))
KAM_DEV = os.environ.get("KAM_DEV", os.path.join(REPO, ".lake", "packages", "kam"))
TREES, STAGES = ("TP", "TPP"), ("Low", "Full")
GROUP = {"Low": ["--seg-io=40", "--led-nodes=40", "--group=8", "--group-alone=64,71"],
         "Full": ["--seg-io=13", "--led-nodes=40", "--group=8"]}
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)


def run(cmd, log):
    with open(log, "w") as f:
        r = subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT, cwd=REPO,
                           env=dict(os.environ, KAM_DEV=KAM_DEV))
    if r.returncode != 0:
        sys.exit("failed (%d): %s; see %s" % (r.returncode, " ".join(cmd), log))


def code(path):
    return COMMENT.sub(" ", open(path, encoding="utf-8").read()).split()


def words(path):
    return open(path, encoding="utf-8").read().split()


def main():
    work = os.path.abspath(sys.argv[1])
    jobs = int(sys.argv[sys.argv.index("--jobs") + 1]) if "--jobs" in sys.argv else 2
    out = os.path.join(work, "out")
    os.makedirs(out, exist_ok=True)
    py = [sys.executable, "-I"]
    inp = lambda t, s: os.path.join(HERE, "inputs", "chains", "%s_%s.json" % (t, s))
    mirror = lambda t, s: os.path.join(work, "mirror_%s_%s.pkl" % (t, s))
    # 1. the mirrors
    todo = [(t, s) for t in TREES for s in STAGES if not os.path.exists(mirror(t, s))]
    with ThreadPoolExecutor(jobs) as ex:
        list(ex.map(lambda ts: run(py + [os.path.join(KAM_DEV, "scripts", "packed", "jet_low_gen.py"),
                                         inp(*ts), "--stage=" + ts[1], "--mirror-only", "--cache=" + mirror(*ts)],
                                   os.path.join(work, "mirror_%s_%s.log" % ts)), todo))
    print("mirrors: done")
    # 2. the grouped chains
    for t in TREES:
        for s in STAGES:
            if os.path.exists(os.path.join(out, "modules_%s.txt" % s if t == "TP" else "modules_%s_%s.txt" % (t, s))):
                continue                      # emitted by an earlier run
            run(py + [os.path.join(HERE, "jet_prod_gen.py"), inp(t, s), mirror(t, s), out, "--stage=" + s,
                      "--tree=" + t, "--prefix=LG00", "--modroot=LG00Chains"] + GROUP[s],
                os.path.join(work, "chains_%s_%s.log" % (t, s)))
    print("chains: done")
    # 3. the packed modules, on LG00's certificate tree
    app = os.path.join(work, "app", "LG00")
    if os.path.exists(app):
        shutil.rmtree(app)
    shutil.copytree(os.path.join(REPO, "LG00"), app)
    for t in TREES:
        shutil.copy2(os.path.join(HERE, "inputs", "originals", "%s_Main.lean.in" % t),
                     os.path.join(app, t, "Main.lean"))
        aud = open(os.path.join(REPO, "LG00Audit", t, "CertAudited.lean"), encoding="utf-8").read()
        aud = aud.replace("namespace LG00.%s.Audited\n" % t, "namespace LG00.%s\n" % t, 1)
        aud = aud.replace("\nend LG00.%s.Audited\n" % t, "\nend LG00.%s\n" % t, 1)
        open(os.path.join(app, t, "Data", "Cert.lean"), "w", encoding="utf-8").write(aud)
        os.makedirs(os.path.join(app, t, "Torsion"), exist_ok=True)   # the torsion slot models the generator reads
        for f in ("D0", "V0"):
            shutil.copy2(os.path.join(HERE, "inputs", "torsion", "%s_%s.lean.in" % (t, f)),
                         os.path.join(app, t, "Torsion", f + ".lean"))
        run(py + [os.path.join(HERE, "gen_packed.py"), "--tree", t, "--prefix", "LG00", "--cert",
                  os.path.join(app, t), "--pkg", out, "--stages", "jet", "--ham-ported", "--asm-suffix", "",
                  "--pk-root", "LG00.{T}.PK", "--pk-format", "LG00.PKFormat", "--jet-low", mirror(t, "Low"),
                  "--jet-full", mirror(t, "Full"), "--jet-modroot", "LG00Chains"],
            os.path.join(work, "packed_%s.log" % t))
    print("packed modules: done")
    # 4. the assembled modules
    run(py + [os.path.join(HERE, "assemble.py"), out], os.path.join(work, "assemble.log"))
    print("assembly: done")
    # the comparison
    same, diff, missing, wdiff = 0, [], [], []
    for d, _, fs in os.walk(out):
        for f in fs:
            if not f.endswith(".lean"):
                continue
            rel = os.path.relpath(os.path.join(d, f), out)
            if not os.path.exists(os.path.join(REPO, rel)):
                missing.append(rel)
            elif code(os.path.join(d, f)) == code(os.path.join(REPO, rel)):
                same += 1
                if words(os.path.join(d, f)) != words(os.path.join(REPO, rel)):
                    wdiff.append(rel)
            else:
                diff.append(rel)
    expected = []
    for root in ("LG00Chains", os.path.join("LG00", "TP", "PK"), os.path.join("LG00", "TPP", "PK")):
        for d, _, fs in os.walk(os.path.join(REPO, root)):
            expected += [os.path.relpath(os.path.join(d, f), REPO) for f in fs if f.endswith(".lean")]
    absent = [e for e in expected if not os.path.exists(os.path.join(out, e))]
    print("regenerated %d modules: %d identical in code, %d different, %d not in the repository; %d repository "
          "modules not regenerated" % (same + len(diff) + len(missing), same, len(diff), len(missing), len(absent)))
    print("comments: %d of the %d identical in code are identical word for word, %d differ"
          % (same - len(wdiff), same, len(wdiff)))
    for x in (diff + missing + absent + ["comments: " + w for w in wdiff])[:30]:
        print("  " + x)
    return 0 if not (diff or missing or absent or wdiff) else 1


if __name__ == "__main__":
    sys.exit(main())
