#!/usr/bin/env python3
"""Regenerate and compare the external 250-year Kepler-47 calculation.

Requires x86-64 AVX-512 IFMA and g++ with C++20. Allow several CPU-minutes.
No Lean programs run. Keep the 251 checkpoints local and out of Git.
"""
from pathlib import Path
import argparse
import hashlib
import os
import shutil
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DATA = HERE/"results/250"


def verify(folder):
    for line in (DATA/"archive.sha256").read_text().splitlines():
        expected, name = line.split("  ", 1)
        f = folder/name
        if not f.resolve().is_relative_to(folder) or not f.is_file() or f.is_symlink():
            raise ValueError(f"missing or invalid archive file {name}")
        with f.open("rb") as src:
            if hashlib.file_digest(src,"sha256").hexdigest()!=expected:
                raise ValueError(f"different archive file {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeat", action="store_true", help="rerun even if already present")
    args = parser.parse_args()
    dest = DATA/"run"
    if dest.exists():
        verify(DATA)
        print("Checked the saved archive.",flush=True)
        if not args.repeat:
            return

    os.chdir(HERE)
    print("Beginning 256,000 external steps on one core.",flush=True)
    sp.run(["bash","build.sh"],check=True)
    sp.run(["sha256sum","-c","--quiet",DATA/"sources.sha256"],cwd="generated",check=True)
    with tempfile.TemporaryDirectory(dir=DATA) as work:
        stage = Path(work)
        for k in ("input.txt","model.json","sources.sha256"):
            shutil.copyfile(DATA/k,stage/k)
        output = stage/"run"
        output.mkdir()
        with (output/"run.log").open("xb") as log:
            sp.run(["build/run-k47",stage/"input.txt","250","1","1",output],
                   stdout=log,check=True)
        sp.run([sys.executable,"-B","report.py",output,stage/"input.txt","--rho","1e-23",
                "--out",stage/"report"], check=True, stdout=sp.DEVNULL)
        verify(stage)
        if not dest.exists():
            output.rename(dest)
        verify(DATA)
    print("Verified 251 checkpoints, annual data, log and reports. No Lean decisions ran.")


if __name__=="__main__":
    os.umask(0o077)
    main()
