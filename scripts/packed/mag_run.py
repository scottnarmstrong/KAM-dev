#!/usr/bin/env python3
"""MAG-PACKED-GATE: `run_packed.py` (the capped, serial-or-`--jobs` Lean harness) for the scratch package of the MAG
gate, whose modules live under the root `MagP` (run_packed's package-local roots are LG00's). Same arguments.
Usage: python3 -I scripts/packed/mag_run.py LOGDIR CAP TARGET... --pkg .lake/mag-packed/pkg [--jobs 2 --anon-gb 18]
       [--local=MagB,MagP]
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run_packed as RP  # noqa: E402

RP.LOCAL = ("MagP",)
RP.ANON_MAX = 18 * 10 ** 9
# `--local=R1,R2,...`: the package-local roots (a second package that requires the gate's: its own root plus `MagP`,
# whose modules are then neither built here nor checked as core; Lake finds them up to date in the gate's package)
_loc = next((a.split("=", 1)[1] for a in sys.argv[1:] if a.startswith("--local=")), None)
if _loc:
    RP.LOCAL = tuple(_loc.split(","))
    sys.argv = [a for a in sys.argv if not a.startswith("--local=")]


def predict_stale(pkg, mods, deps, lg00_core):
    """`run_packed.predict_stale` for the MAG package: every `MagP` module is built here, against this core, so it
    is stale only if its olean is missing or it imports a stale package module (the core's own staleness is checked
    by the harness's `lake build --no-build`, and the prediction by Lake)."""
    stale = set()
    for m in mods:
        olean = os.path.join(pkg, ".lake", "build", "lib", "lean", *m.split(".")) + ".olean"
        if not os.path.exists(olean) or any(d in stale for d in deps[m]):
            stale.add(m)
    return stale


RP.predict_stale = predict_stale

if __name__ == "__main__":
    sys.exit(RP.main())
