#!/usr/bin/env python3
"""Compare six years of serial and restarted samples in both time directions."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from test import change, rejects
import coarse
import resample as rs
from engine import Engine, get, need
from tools import Tools


def test(e, tools, root, side):
    base = root/side
    base.mkdir()
    serial = base/"serial"
    fit = coarse.fit(e, tools, serial, side, 100, 6, span=1, chunk=2, cycles=0)
    anchors = []
    for i in range(3):
        file = serial/"coarse"/f"from-{2*i:06d}"/"samples"
        lines = file.read_bytes().splitlines(keepends=True)
        if i:
            need(anchors[-1] == lines[1], "serial drift between pieces")
        else:
            anchors.append(lines[1])
        anchors.append(lines[-2])
    source = base/"pilot"
    header = f"SJSU-PILOT 1 {side} 6 2\n".encode()
    src = header + b"".join(anchors)
    source.write_bytes(src)
    original = base/"anchors"
    for stride in (0, 4, 7):
        rejects(lambda: rs.export(e, tools, serial, original, stride))
    change(serial/"coarse"/"from-000002"/"samples",
           lambda: rs.export(e, tools, serial, original, 2))
    need(not original.exists(), "incomplete export")
    need(rs.export(e, tools, serial, original, 2) == 4, "wrong sample count")
    need(original.read_bytes() == src, "wrong restart export")
    rejects(lambda: rs.export(e, tools, serial, original, 2))
    name = base/"parallel"
    def prepare():
        return rs.prepare(e, tools, name, source, side, 100, span=1)
    wrong = anchors[0].split()
    wrong[14] = b"0x1.fffffffffffffp+1"
    bad = [src+b"tail", src[:-1], src.replace(b" 6 2\n", b" 6 4\n"),
           src.replace(anchors[0], b" ".join(wrong)+b"\n"),
           src.replace(b"SNAP 2 ", b"SNAP 3 "), src.replace(b"SNAP 4 ", b"DATA 4 ")]
    for data in bad:
        source.write_bytes(data)
        rejects(prepare)
        need(not name.exists(), "incomplete plan")
    source.write_bytes(src)
    cache = prepare()
    rejects(prepare)
    rejects(lambda: cache.job(3))
    rejects(lambda: cache.job(-1))
    rejects(lambda: cache.fit(base/"incomplete", cycles=0))
    rejects(lambda: rs.script(cache, 0))
    for f in ("epoch", "data", "index", "plan.json", "id"):
        change(name/f, lambda: rs.Cache(name, audit=True))
    for f in ("data", "index", "epoch"):
        change(name/f, lambda: cache.job(0))
    program = rs.script(cache, 2)
    need("srun --ntasks=2 " in program and "sbatch" not in program, "incorrect allocation")
    subprocess.run(["bash", "-n"], input=program, text=True, check=True)
    for rank in [1, 0]:
        env = dict(os.environ, SLURM_STEP_NUM_TASKS="2", SLURM_PROCID=str(rank))
        cmd = [sys.executable, "-I", rs.FILE, "rank", "--cache", name, "--key", cache.key,
               "--tasks", "2"]
        subprocess.run(cmd, check=True, env=env)
        if rank:
            rejects(lambda: cache.fit(base/"incomplete", cycles=0))
    for i in range(cache.count):
        cache.job(i)
        folder = name/"parts"/f"from-{2*i:06d}"
        for f in ("samples", "record.json"):
            change(folder/f, lambda: cache.job(i))
        a = (folder/"samples").read_bytes().splitlines()
        b = (serial/"coarse"/folder.name/"samples").read_bytes().splitlines()
        need(a[:-1] == b[:-1], "different pilot sample")
    saved = base/"from-cache"
    need(fit == cache.fit(saved, cycles=0), "different fit")
    for f in ("starts.bin", "epoch.bin"):
        need((serial/"rough"/f).read_bytes() == (saved/"rough"/f).read_bytes(),
             "different proposed rows")
    need(get(saved/"settings.json")["pilot_restart"] == cache.key, "missing source")
    rejects(lambda: cache.fit(saved, scale=12, cycles=0))
    print("PASS six years of serial and parallel samples, fitted frames and rejection tests", side)


if __name__ == "__main__":
    q = argparse.ArgumentParser(description=__doc__)
    q.add_argument("--engine", type=Path, required=True)
    q.add_argument("--tools", type=Path, required=True)
    opt = q.parse_args()
    e = Engine(opt.engine, audit=True)
    tools = Tools(opt.tools)
    with tempfile.TemporaryDirectory() as tmp:
        for side in "FB":
            test(e, tools, Path(tmp), side)
