#!/usr/bin/env python3
"""MAG-PACKED-GATE: the MAG certificate's Lean data in the opt-in scratch package, under the prefix `MagP`.

Runs the MAG orchestrator's own emitter `scripts/magnetic/mag_sofx_lean.py` (read from `origin/mag-pilot` at the pinned
commit into a temporary directory, never edited) on the packed-gate package (`certificates/magnetic/`, copied to
DATA), then moves its tree `KAM/Magnetic/Data/Mag/*` to `MagP/Data/*` of the scratch package. The only change to the
emitted text: the module names `KAM.Magnetic.Data.Mag.X` become `MagP.Data.X`, the namespace `KAM.Magnetic.Data.Mag`
becomes `MagP.Data`, the import `KAM.Magnetic.Support.Format` (mag-pilot's path) becomes main's
`KAM.Magnetic.Data.Format` (the same file, moved on mag-pilot), and every file opens `KAM.Magnetic KAM.Magnetic.Data` (whose names the nested namespace
resolved). Everything else (`KAM.Magnetic.Params`, `KAM.Magnetic.HamExpr`, `KAM.Magnetic.Data.Format`,
`KAM.SpinOrbit.Graph.Cert`) is imported from main. So the definitions are the MAG emitter's, text for text, and a
later `KAM.Magnetic.Data.Mag` tree generated from the same JSON is the same data under another name.

Writes PKG/MagP/Data/*.lean and PKG/MagP/Data/EMIT.json (the pins: mag-pilot commit, emitter blob, the JSON
checksums, the SHA-256 of every emitted file).
With `--keep-ns --root=R` (the bridge to MAG's own constants, AUDIT-MAG-PACKED-GATE-1 C1): the declarations keep
MAG's namespace `KAM.Magnetic.Data.Mag` (so every constant has the name it will have in MAG's own data modules, e.g.
`KAM.Magnetic.Data.Mag.base`), no `open` line is added, and only the module paths change, to `R.Data.X` (a scratch
package cannot host modules under `KAM.`: the core library claims that prefix), with the same Format import path.
Writes PKG/R/Data/*.lean and EMIT.json.
Usage: python3 -I scripts/packed/mag_data_emit.py DATA PKG [--rev=0098a0310] [--keep-ns --root=R]
"""
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
CORE = os.path.abspath(os.path.join(HERE, "..", ".."))
REV = "0098a0310"
SRC = {"magnetic": ["mag_sofx_lean.py"], "spin_orbit": []}


def git(*a):
    return subprocess.run(["git", "-C", CORE] + list(a), check=True, capture_output=True).stdout


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    rev = next((a.split("=", 1)[1] for a in sys.argv[1:] if a.startswith("--rev=")), REV)
    data, pkg = os.path.abspath(args[0]), os.path.abspath(args[1])
    keep = "--keep-ns" in sys.argv[1:]
    root = next((a.split("=", 1)[1] for a in sys.argv[1:] if a.startswith("--root=")), "MagP")
    assert keep or root == "MagP", "--root needs --keep-ns"
    out = os.path.join(pkg, root, "Data")
    if os.path.exists(out) and os.listdir(out):
        sys.exit("refusing to write into a non-empty %s" % out)
    sums = subprocess.run(["sha256sum", "-c", "SHA256SUMS"], cwd=data, capture_output=True, text=True)
    if sums.returncode:
        sys.exit("SHA256SUMS fails:\n" + sums.stdout + sums.stderr)
    tmp = tempfile.mkdtemp(prefix="magemit-")
    try:
        os.makedirs(os.path.join(tmp, "scripts", "magnetic"))
        path = "scripts/magnetic/mag_sofx_lean.py"
        blob = git("rev-parse", "%s:%s" % (rev, path)).decode().strip()
        open(os.path.join(tmp, path), "wb").write(git("show", "%s:%s" % (rev, path)))
        gen = os.path.join(tmp, "gen")
        r = subprocess.run([sys.executable, "-I", os.path.join(tmp, path), "mag", data,
                            os.path.join(data, "mag_witness.json"), gen], capture_output=True, text=True)
        if r.returncode:
            sys.exit("emitter failed:\n" + r.stdout + r.stderr)
        print(r.stdout.strip())
        src = os.path.join(gen, "KAM", "Magnetic", "Data", "Mag")
        os.makedirs(out, exist_ok=True)
        files = {}
        for f in sorted(os.listdir(src)):
            t = open(os.path.join(src, f), encoding="utf-8").read()
            if keep:                  # module paths only; the declarations keep MAG's namespace and names
                t0 = t
                t = re.sub(r"^((?:public )?import )KAM\.Magnetic\.Data\.Mag\.", r"\g<1>%s.Data." % root, t,
                           flags=re.M)
                t = t.replace("public import KAM.Magnetic.Support.Format\n",
                              "public import KAM.Magnetic.Data.Format\n")
                assert t0.count("namespace KAM.Magnetic.Data.Mag\n") == 1, f
                assert not re.search(r"^(?:public )?import KAM\.Magnetic\.(?:Data\.Mag|Support)\.", t, re.M), f
                open(os.path.join(out, f), "w", encoding="utf-8").write(t)
                files[f] = hashlib.sha256(t.encode()).hexdigest()
                continue
            t = re.sub(r"\bKAM\.Magnetic\.Data\.Mag\.", "MagP.Data.", t)
            # mag-pilot moved `KAM/Magnetic/Data/Format.lean` to `KAM/Magnetic/Support/` (same text, same namespace)
            t = t.replace("public import KAM.Magnetic.Support.Format\n", "public import KAM.Magnetic.Data.Format\n")
            n0 = t.count("namespace KAM.Magnetic.Data.Mag\n")
            # `KAM.Magnetic.Data` exists only where the format module is in scope (directly or through a data module)
            fmt = "public import KAM.Magnetic.Data.Format\n" in t or "public import MagP.Data." in t
            opens = "KAM.Magnetic KAM.Magnetic.Data" if fmt else "KAM.Magnetic"
            t = t.replace("namespace KAM.Magnetic.Data.Mag\n", "namespace MagP.Data\n\nopen %s\n" % opens)
            t = t.replace("end KAM.Magnetic.Data.Mag\n", "end MagP.Data\n")
            assert n0 == 1 and "KAM.Magnetic.Data.Mag" not in t, f
            open(os.path.join(out, f), "w", encoding="utf-8").write(t)
            files[f] = hashlib.sha256(t.encode()).hexdigest()
        pins = dict(rev=git("rev-parse", rev).decode().strip(), emitter=path, emitter_blob=blob,
                    data_sha256sums=open(os.path.join(data, "SHA256SUMS")).read().splitlines(), files=files)
        json.dump(pins, open(os.path.join(out, "EMIT.json"), "w"), indent=1)
        print("wrote %d modules to %s" % (len(files), out))
    finally:
        shutil.rmtree(tmp)


if __name__ == "__main__":
    main()
