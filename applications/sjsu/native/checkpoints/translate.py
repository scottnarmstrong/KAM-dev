#!/usr/bin/env python3
"""Convert complete 160/96-bit SJSU1 log records to proposed worker checkpoints."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from demo import example
from engine import Engine, need, sha
from plan import BLOCK, ROW, WIDTHS, pack, unpack


def reading(line, i, side):
    words = line.split()
    need(words[:2] == ["STATE", str(i)] and len(words) == 158, "bad state or tick")
    x = []
    for j, (s, width) in enumerate(zip(words[2:], WIDTHS, strict=True)):
        need(len(s) == 2*width and re.fullmatch("[0-9a-f]+", s), "invalid state word")
        v = int.from_bytes(bytes.fromhex(s), "big", signed=True)
        # The old log uses a negative time step. Workers use positive time with reversed velocities.
        x.append(-v if side == "B" and (6 <= j < 12 or j >= 84) else v)
    return x


def convert(e, src, dest, side):
    sign = {"F": "1", "B": "-1"}[side]
    dest = dest.resolve()
    need(not dest.exists() and not dest.is_relative_to(e.kam), "choose a fresh scratch file")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with src.open(encoding="ascii") as f, tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        h = f.readline().split()
        need(len(h) == 5 and h[:3] == ["SJSU1", sign, "0"] and h[-1] == "2", "wrong header")
        ticks = int(h[3])
        need(ticks > 0 and ticks % BLOCK == 0, "incomplete block")
        path = Path(tmp) / "table"
        with path.open("xb") as out:
            for i in range(0, ticks+1, BLOCK):
                x = reading(f.readline(), i, side)
                if i == 0:
                    need(x[:12] == example(e, side)[:12], "wrong signed epoch")
                out.write(pack(x))
                if i < ticks:
                    b = f.readline().split()
                    need(len(b) == 18 and b[:3] == ["BLOCK", str(i), str(i+BLOCK)],
                         "wrong block order")
            need(f.readline().split() == ["END", str(ticks)] and not f.read(), "wrong end")
        need(path.stat().st_size == (ticks//BLOCK+1)*ROW, "wrong packed length")
        path.rename(dest)
    return dict(pieces=ticks//BLOCK, years=ticks//4, side=side, source=sha(src), table=sha(dest))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--engine", type=Path, required=True)
    p.add_argument("--log", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--side", required=True, choices=["F", "B"])
    a = p.parse_args()
    print(convert(Engine(a.engine), a.log, a.out, a.side))
