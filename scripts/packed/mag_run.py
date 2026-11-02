#!/usr/bin/env python3
"""MAG-PACKED-GATE: `run_packed.py` (the capped, serial-or-`--jobs` Lean harness) for the scratch package of the MAG
gate, whose modules live under the root `MagP` (run_packed's package-local roots are LG00's). Same arguments.
Usage: python3 -I scripts/packed/mag_run.py LOGDIR CAP TARGET... --pkg .lake/mag-packed/pkg [--jobs 2 --anon-gb 18]
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run_packed as RP  # noqa: E402

RP.LOCAL = ("MagP",)
RP.ANON_MAX = 18 * 10 ** 9

if __name__ == "__main__":
    sys.exit(RP.main())
