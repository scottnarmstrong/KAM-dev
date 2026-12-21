#!/usr/bin/env python3
"""Propose the remainder of an ordered checkpoint table. No Lean decisions."""
from __future__ import annotations

import argparse
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tools import Tools, BLOCK, ROW, get, need, pack, put, read_row, sha, stamp
from demo import example
from engine import Engine


def extend(engine, tools, root, side, length, prefix, pieces, chunk, full):
    """Serial fallback for a missing suffix. Rerun with unchanged arguments to resume."""
    root = root.resolve()
    need(not root.is_relative_to(engine.kam) and not root.is_relative_to(engine.home),
         "choose scratch outside checkout and engine")
    need(side in ("F", "B") and length in (10, 100, 1000, 10000), "design")
    need(0 < pieces <= 400*length and 0 < chunk <= pieces, "piece count")
    if prefix is None:
        with tempfile.TemporaryDirectory() as td:
            initial = Path(td)/"seed.bin"
            initial.write_bytes(pack(example(engine, side)))
            return extend(engine, tools, root, side, length, initial, pieces, chunk, full)
    rows, remainder = divmod(prefix.stat().st_size, ROW)
    need(remainder == 0 and 1 <= rows <= pieces+1, "prefix size")
    with prefix.open("rb") as f:
        need(read_row(f, 0)[:12] == example(engine, side)[:12], "wrong signed epoch")
        current = read_row(f, rows-1)
    cfg = dict(engine=engine.key, binaries=tools.key, side=side, length=length, block=BLOCK,
               source=sha(Path(__file__)), helper=sha(Path(__file__).with_name("tools.py")),
               prefix=sha(prefix), initial_pieces=rows-1, pieces=pieces, chunk=chunk, full=full)
    index = root/"settings.json"
    if root.exists():
        need(get(index) == cfg, "settings changed, choose a fresh directory")
    else:
        root.mkdir(parents=True)
        put(index, cfg)
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        base = Path(tmp)
        merged = base/"proposals.bin"
        shutil.copyfile(prefix, merged)
        need(sha(merged) == cfg["prefix"], "changed prefix")
        with merged.open("ab") as dst:
            for i in range(rows-1, pieces, chunk):
                n = min(pieces-i, chunk)
                folder = root/f"from-{i:06d}"
                state = stamp(current)
                if not folder.exists():
                    stage = base/"pending"
                    stage.mkdir()
                    path = stage/"endpoints.bin"
                    y = current
                    with path.open("xb") as f:
                        for _ in range(n):
                            y = tools.advance(y, BLOCK, length, full)
                            f.write(pack(y))
                    put(stage/"record.json", dict(first=i, count=n, start=state, sha=sha(path)))
                    stage.rename(folder)
                path = folder/"endpoints.bin"
                need(get(folder/"record.json") == dict(first=i, count=n, start=state, sha=sha(path))
                     and path.stat().st_size == n*ROW, "wrong or damaged suffix")
                with path.open("rb") as f:
                    shutil.copyfileobj(f, dst)
                    current = read_row(f, n-1)
                print("Proposed", side, "through piece", i+n, "of", pieces, flush=True)
        need(merged.stat().st_size == ROW*(pieces+1), "wrong number of rows")
        dest = root/("forward.bin" if side == "F" else "backward.bin")
        if dest.exists():
            need(sha(merged) == sha(dest), "existing table differs")
        else:
            merged.rename(dest)
        return dict(path=str(dest), pieces=pieces, sha=sha(dest), new=pieces-rows+1)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--engine", type=Path, required=True)
    p.add_argument("--tools", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--side", required=True, choices=["F", "B"])
    p.add_argument("--million-years", required=True, type=int, choices=[10, 100, 1000, 10000])
    p.add_argument("--prefix", type=Path, help="if omitted use just the published Ten epoch")
    p.add_argument("--pieces", type=int, required=True, help="total, including the prefix")
    p.add_argument("--chunk", type=int, default=1)
    p.add_argument("--full-degree", action="store_true")
    a = p.parse_args()
    print(extend(Engine(a.engine, audit=True), Tools(a.tools), a.out, a.side, a.million_years,
                 a.prefix, a.pieces, a.chunk, a.full_degree))
