#!/usr/bin/env python3
"""Locate bad checkpoint rows or diagnose a single direct step sequence. No proofs are built."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tools import HERE, BLOCK, ROW, need, sha
from engine import Engine


def diagnose(e, table, side, length, pieces, unit=BLOCK, piece=None, *, reserve=False):
    need(side in ("F", "B") and length in (10, 100, 1000, 10000), "invalid design")
    need(0 < unit <= BLOCK and BLOCK % unit == 0 and
         pieces > 0 and pieces*unit <= 4000000*length, "dimensions outside the plan")
    need(not reserve or length == 1000, "second inverse limit for a billion years only")
    label = "1000r" if reserve else str(length)
    table = table.resolve()
    need(table.stat().st_size == (pieces+1)*ROW, "wrong file length")
    need(piece is None or 0 <= piece < pieces, "invalid piece number")
    src = HERE/"Inspect.lean"
    cmd = [e.lean, "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
           "--load-dynlib="+str(e.lib), "--run", src]
    out = dict(side=side, length=length, unit=unit, pieces=pieces, tool=sha(src), engine=e.key)
    if reserve:
        out["reserve"] = True
    with tempfile.TemporaryDirectory() as td:
        if piece is None:
            data = table
            cmd += ["rows", label, side, str(pieces), str(unit), data]
        else:
            data = Path(td)/"selected.bin"
            with table.open("rb") as f:
                f.seek(piece*ROW)
                data.write_bytes(f.read(2*ROW))
            cmd += ["piece", label, side, str(piece*unit), str(unit), data]
        digest = sha(data)
        p = subprocess.run(cmd, check=False, capture_output=True, text=True, env=e.env, cwd=HERE)
        need(p.returncode == 0 and not p.stderr, (p.stdout+p.stderr)[:2000])
        need(sha(data) == digest and sha(src) == out["tool"], "diagnostic input changed")
        fields = p.stdout.split()
        if piece is None:
            need(fields[:2] == ["ROWS", str(pieces+1)] and len(fields) == 6, "row report")
            b, ib, peak, ip = map(int, fields[2:])
            out.update(rows=pieces+1, table=digest, max_frame=b/2**96, frame_row=ib,
                       max_proposed_inverse=peak/2**32, proposed_inverse_row=ip,
                       frame_cap=6, proposed_inverse_cap=26000000000 if reserve else
                       (100000000000 if length == 10000 else 11000000*length))
        else:
            need(fields[:3] == ["PIECE", str(piece*unit), str((piece+1)*unit)] and len(fields) == 4,
                 "piece report")
            out.update(piece=piece, pair=digest, retries=int(fields[3]))
        return out


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--engine", type=Path, required=True)
    p.add_argument("--table", type=Path, required=True)
    p.add_argument("--side", required=True, choices=["F", "B"])
    p.add_argument("--million-years", type=int, required=True, choices=[10, 100, 1000, 10000])
    p.add_argument("--billion-reserve", action="store_true")
    p.add_argument("--pieces", type=int, required=True)
    p.add_argument("--unit", type=int, default=BLOCK)
    p.add_argument("--piece", type=int, help="recompute only one piece, using direct Lean proposals")
    a = p.parse_args()
    print(json.dumps(diagnose(Engine(a.engine, audit=True), a.table, a.side, a.million_years,
                              a.pieces, a.unit, a.piece, reserve=a.billion_reserve),
                     indent=2, sort_keys=True))
