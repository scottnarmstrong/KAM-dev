#!/usr/bin/env python3
"""Propose the missing suffix of a checkpoint file with parallel corrections."""
from __future__ import annotations

import argparse
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import coarse
from tools import HERE, BLOCK, ROW, Tools, get, need, pack, put, read_row, sha, signed_seed
from shooting import Pass
from demo import example
from engine import Engine
from render import SETTINGS


def inspect(prefix, pieces):
    rows, remainder = divmod(prefix.stat().st_size, ROW)
    need(remainder == 0 and 2 <= rows <= pieces, "expected a nonempty proper prefix")
    with prefix.open("rb") as f:
        return rows-1, read_row(f, 0), read_row(f, rows-1)


def prepare(e, tools, root, side, length, prefix, pieces, chunk=400, scale=14):
    """Continue the old basis. The first proposed row is the last supplied checkpoint."""
    root = root.resolve()
    need(not root.is_relative_to(e.kam) and not root.is_relative_to(e.home),
         "use scratch outside the repository and engine")
    need(length in SETTINGS and side in ("F", "B") and 1 < pieces <= 400*length, "plan")
    need(0 <= scale <= 60 and chunk > 0, "positive chunk and scale between 0 and 60")
    key = sha(prefix)
    saved, initial, seed = inspect(prefix, pieces)
    need(initial[:12] == example(e, side)[:12], "wrong signed epoch")
    count, span = pieces-saved, BLOCK//4
    src = {f: sha(HERE/f) for f in ("suffix.py", "tools.py", "coarse.py")}
    spec = dict(side=side, length=length, count=count, span=span, chunk=chunk, scale=scale,
                engine=e.key, tools=tools.key, source=src, prefix=key, saved=saved)
    if root.exists():
        need(get(root/"settings.json") == spec, "previous plan differs")
    else:
        root.mkdir(parents=True)
        put(root/"settings.json", spec)
    (root/"coarse").mkdir(exist_ok=True)
    identity = [int(i == j) << (96-scale) for i in range(12) for j in range(12)]
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        stage = Path(tmp)/"rough"
        stage.mkdir()
        (stage/"epoch.bin").write_bytes(pack(seed))
        stream = coarse.rough(tools, root/"coarse", side, seed, count, span, chunk, saved*span)
        with (stage/"starts.bin").open("xb") as f:
            size = 0
            for i, (z, _) in stream:
                need(i == size, "missing or reordered pilot record")
                size += 1
                x = signed_seed(z+[0]*144, side)[:12]
                if i == 0:
                    need(all(abs(a-b) < 2**64 for a, b in zip(x, seed[:12], strict=True)),
                         "pilot restarted on another state")
                    x = seed[:12]
                if i < count:
                    f.write(pack(x+identity))
        need(size == count+1 and sha(prefix) == key, "incomplete pilot or changed prefix")
        info = dict(initial=sha(stage/"epoch.bin"), starts=sha(stage/"starts.bin"),
                    settings=sha(root/"settings.json"))
        put(stage/"fit.json", info)
        if (root/"rough").exists():
            for f in stage.iterdir():
                need(sha(f) == sha(root/"rough"/f.name), "changed suffix " + f.name)
        else:
            stage.rename(root/"rough")
    return dict(preserved=saved, remaining=count, prefix=key, start=info["initial"])


def join(tools, root, prefix, group, full=False):
    """Check all common bytes, the original boundary, and the complete table length."""
    spec = get(root/"settings.json")
    saved, count = spec["saved"], spec["count"]
    pieces = saved+count
    need(spec["span"]*4 == BLOCK and spec["length"] in SETTINGS and
         spec["side"] in ("F", "B") and 0 < pieces <= 400*spec["length"], "wrong suffix plan")
    run = Pass(root, tools, 0, group, full)
    record = run.final()
    need(run.count == count and run.steps == BLOCK, "wrong pass size")
    filename = "forward.bin" if spec["side"] == "F" else "backward.bin"
    dest = root/filename
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        table = Path(tmp)/"checkpoints.bin"
        shutil.copyfile(prefix, table)
        need(sha(table) == spec["prefix"], "changed prefix")
        n, _, checkpoint = inspect(table, pieces)
        need(n == saved and pack(checkpoint) == run.epoch, "wrong boundary")
        extra = run.dest/"table.bin"
        with extra.open("rb") as src, table.open("ab") as dst:
            need(src.read(ROW) == run.epoch, "changed first suffix row")
            shutil.copyfileobj(src, dst)
        need(sha(extra) == record["table"] and table.stat().st_size == (pieces+1)*ROW,
             "extra, missing or changed records")
        if dest.exists():
            need(sha(dest) == sha(table), "existing table differs")
        else:
            table.rename(dest)
        return dict(path=str(dest), pieces=pieces, preserved=saved, new=count, sha=sha(dest))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="action", required=True)
    for action in ("plan", "join"):
        p = modes.add_parser(action)
        p.add_argument("--tools", type=Path, required=True)
        p.add_argument("--out", type=Path, required=True)
        p.add_argument("--prefix", type=Path, required=True)
        if action == "plan":
            p.add_argument("--engine", type=Path, required=True)
            p.add_argument("--side", required=True, choices=["F", "B"])
            p.add_argument("--million-years", type=int, required=True, choices=sorted(SETTINGS))
            p.add_argument("--pieces", type=int, required=True, help="total, including the prefix")
            p.add_argument("--chunk", type=int, default=400, help="pieces per pilot segment")
            p.add_argument("--scale", type=int, default=14)
        else:
            p.add_argument("--group", type=int, default=8, help="same value as the correction jobs")
            p.add_argument("--full-degree", action="store_true")
    args = parser.parse_args()
    tool = Tools(args.tools)
    if args.action == "plan":
        print(prepare(Engine(args.engine, audit=True), tool, args.out, args.side,
                      args.million_years, args.prefix, args.pieces, args.chunk, args.scale))
    else:
        print(join(tool, args.out, args.prefix, args.group, args.full_degree))
