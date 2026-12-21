#!/usr/bin/env python3
"""Regenerate a dense, untrusted pilot in parallel from sparse restart records."""
from __future__ import annotations

import argparse
import errno
import hashlib
import math
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile

FILE = Path(__file__).resolve()
sys.path.insert(0, str(FILE.parent))
import coarse
from tools import HERE, Tools, get, need, put, sha, signed_seed, stamp
from engine import Engine
from demo import example
from allocation.run import rank_number

INDEX = 40
MAX_LINE = 16384


def sources():
    files = ("resample.py", "tools.py", "coarse.py", "../allocation/run.py", "../demo.py")
    return {f: sha(HERE / f) for f in files}


def anchor(line, year):
    need(0 < len(line) <= MAX_LINE and line.endswith(b"\n"), "invalid restart line")
    text = line.decode("ascii")
    items = text.split()
    state, _ = coarse.snap(text, year)
    need(all(re.fullmatch("[0-9a-f]{32}", s) for s in items[2:14]), "bad state digits")
    values = [float.fromhex(s) for s in items[14:]]
    need(all(math.isfinite(x) and abs(x) < 10**6 for x in values), "invalid frame or carry")
    return state, values


def initial(line, seed, side):
    state, v = anchor(line, 0)
    raw = signed_seed(seed, side)
    need(all(abs(x-y) <= 2**64 for x, y in zip(state, raw[:12], strict=True)), "wrong epoch")
    for j in range(144):
        a, b = v[j]*2**96, v[144+j]*2**96
        need(a.is_integer() and b.is_integer() and int(a)+int(b) == raw[12+j], "wrong initial frame")
    return coarse.epoch_input(seed, side).encode("ascii")


def export(e, tools, folder, target, stride):
    """Select complete restart rows from a recorded serial pilot. Never launch a pilot."""
    serial, target = folder.resolve(), target.resolve()
    need(not target.exists() and not any(target.is_relative_to(p)
         for p in (e.kam, e.home, tools.home, serial)), "choose a new path in scratch storage")
    spec = get(serial/"settings.json")
    side, count, span, chunk = (spec[k] for k in ("side", "count", "span", "chunk"))
    need(spec["engine"] == e.key and spec["tools"] == tools.key and "pilot_restart" not in spec,
         "wrong serial run")
    years = count*span
    need(side in ("F", "B") and 0 < span <= 2500 and chunk > 0 and
         0 < stride <= years <= spec["length"]*10**6 and years % stride == stride % span == 0,
         "bad export spacing")
    seed = example(e, side)
    source = coarse.rough(tools, serial/"coarse", side, seed, count, span, chunk,
                          saved_only=True, raw_lines=True)
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
        pending = Path(tmp)/"restart"
        total = 0
        with pending.open("xb") as out:
            out.write(f"SJSU-PILOT 1 {side} {years} {stride}\n".encode())
            for i, line in source:
                if i*span % stride:
                    continue
                need(i*span == total*stride, "unexpected pilot index")
                row = (line+"\n").encode("ascii")
                if i:
                    anchor(row, total*stride)
                else:
                    initial(row, seed, side)
                out.write(row)
                total += 1
        need(total == years//stride+1, "incomplete pilot")
        os.link(pending, target)
    return total


def prepare(e, tools, root, source, side, length, span=2500):
    root, source = root.resolve(), source.resolve()
    need(not root.exists(), "choose a new pilot scratch directory")
    need(not any(root.is_relative_to(p) for p in (e.kam, e.home, tools.home)), "use scratch storage")
    need(length in (10, 100, 1000, 10000) and side in ("F", "B"), "bad plan")
    need(1 <= span <= 2500 and 2500 % span == 0, "bad output spacing")
    root.parent.mkdir(parents=True, exist_ok=True)
    seed = example(e, side)
    with tempfile.TemporaryDirectory(dir=root.parent) as tmp:
        stage = Path(tmp) / "pending"
        stage.mkdir()
        (stage/"parts").mkdir()
        with source.open("rb") as src, (stage/"data").open("xb") as data, (stage/"index").open("xb") as idx:
            header = src.readline(MAX_LINE).decode("ascii").split()
            need(len(header) == 5 and header[:3] == ["SJSU-PILOT", "1", side], "bad side or format")
            years, stride = map(int, header[3:])
            need(0 < stride <= years <= length*10**6 and years % stride == 0 and stride % span == 0,
                 "invalid pilot duration or stride")
            count = years//stride
            for i in range(count+1):
                line = src.readline(MAX_LINE+1)
                if i == 0:
                    (stage/"epoch").write_bytes(initial(line, seed, side))
                else:
                    anchor(line, i*stride)
                idx.write(data.tell().to_bytes(8, "little") + hashlib.sha256(line).digest())
                data.write(line)
            need(not src.read(1), "extra restart records")
        files = {f: sha(stage/f) for f in ("epoch", "data", "index")}
        spec = dict(engine=str(e.home), key=e.key, generators=str(tools.home), tools=tools.key,
                    source=sources(), files=files, length=length, side=side, years=years,
                    stride=stride, span=span, jobs=count)
        put(stage/"plan.json", spec)
        (stage/"id").write_text(stamp(spec)+"\n")
        stage.rename(root)
    return Cache(root, audit=True)


class Cache:
    def __init__(self, path, *, audit=False):
        self.home = path.resolve()
        self.parts = self.home/"parts"
        self.spec = s = get(self.home/"plan.json")
        self.key = stamp(s)
        need(self.key == (self.home/"id").read_text().strip(), "changed plan")
        self.tools = Tools(Path(s["generators"]))
        need(self.tools.key == s["tools"] and sources() == s["source"], "different pilot")
        self.count, self.stride, self.span = s["jobs"], s["stride"], s["span"]
        self.chunk = self.stride//self.span
        self.side = s["side"]
        need(self.side in ("F", "B") and self.count*self.stride == s["years"]
             and self.stride == self.span*self.chunk and self.count > 0, "corrupt pilot plan")
        if audit:
            self.engine = Engine(Path(s["engine"]), audit=True)
            need(self.engine.key == s["key"], "changed engine")
            for f in ("epoch", "data", "index"):
                need(s["files"][f] == sha(self.home/f), "changed " + f)
            seed = example(self.engine, self.side)
            need((self.home/"epoch").read_bytes() == initial(self.row(0), seed, self.side), "epoch")

    def row(self, i):
        need(0 <= i <= self.count, "missing snapshot")
        with (self.home/"index").open("rb") as index:
            index.seek(INDEX*i)
            ref = index.read(INDEX)
        need(len(ref) == INDEX, "short index")
        with (self.home/"data").open("rb") as stream:
            stream.seek(int.from_bytes(ref[:8], "little"))
            line = stream.readline(MAX_LINE+1)
        need(hashlib.sha256(line).digest() == ref[8:], "changed restart")
        anchor(line, i*self.stride)
        return line

    def job(self, i, *, verify_only=False):
        need(0 <= i < self.count, "bad pilot task")
        src, end = self.row(i), self.row(i+1)
        year = i*self.stride
        if not i:
            need(sha(self.home/"epoch") == self.spec["files"]["epoch"], "changed initial frame")
        seed = src if i else (self.home/"epoch").read_bytes()
        first = i*self.chunk
        key = dict(first=first, count=self.chunk, side=self.side, span=self.span,
                   initial=hashlib.sha256(seed).hexdigest(), tools=self.tools.key)
        folder = self.parts / f"from-{first:06d}"
        sign = "1" if self.side == "F" else "-1"

        def verify(d):
            f = d/"samples"
            need(get(d/"record.json") == dict(**key, sha=sha(f)), "different pilot chunk")
            lines = f.read_bytes().splitlines(keepends=True)
            need(len(lines) == self.chunk+3 and lines[1] == src and lines[-2] == end,
                 "incompatible pilot endpoint in task " + str(i))
            head = lines[0].decode("ascii").split()
            need(head[:5] == ["PILOT", sign, str(year), str(year+self.stride), str(self.span)]
                 and head[-2:] == ["4", "1"], "wrong pilot interval")
            need(lines[-1].split()[:2] == [b"END", str(year+self.stride).encode()], "wrong end date")

        if not folder.exists():
            need(not verify_only, "missing pilot task " + str(i))
            with tempfile.TemporaryDirectory(dir=self.parts) as tmp:
                start = Path(tmp)/"restart"
                start.write_bytes(seed)
                staging = Path(tmp)/"pending"
                staging.mkdir()
                cmd = [self.tools.pilot, sign, str(year), str(self.stride), str(self.span), start]
                with (staging/"samples").open("xb") as out:
                    subprocess.run(cmd, check=True, stdout=out)
                put(staging/"record.json", dict(**key, sha=sha(staging/"samples")))
                verify(staging)
                try:
                    staging.rename(folder)
                except OSError as exc:
                    if exc.errno not in (errno.ENOTEMPTY, errno.EEXIST):
                        raise
        verify(folder)

    def fit(self, dest, **opts):
        need(hasattr(self, "engine"), "audit before fitting")
        for i in range(self.count):
            self.job(i, verify_only=True)
        return coarse.fit(self.engine, self.tools, dest, self.side, self.spec["length"],
                          self.count*self.chunk, self.span, self.chunk, saved=self, **opts)


def script(cache, workers):
    need(workers > 0, "positive worker count required")
    tasks = min(workers, cache.count)
    cmd = ["srun", f"--ntasks={tasks}", "--cpus-per-task=1", "--kill-on-bad-exit=0", "--wait=0",
           "python3", "-I", str(FILE), "rank", "--cache", str(cache.home),
           "--key", cache.key, "--tasks", str(tasks)]
    return ("#!/bin/bash\nset -euo pipefail\n"
            ': "${SLURM_JOB_ID:?run inside an existing allocation}"\n' + shlex.join(cmd))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    sub = p.add_subparsers(dest="action", required=True)
    q = sub.add_parser("export")
    for arg in ("engine", "tools", "serial", "out"):
        q.add_argument("--"+arg, type=Path, required=True)
    q.add_argument("--stride", type=int, required=True)
    for name in ("prepare", "script", "job", "rank", "fit"):
        q = sub.add_parser(name)
        q.add_argument("--cache", type=Path, required=True)
        if name == "prepare":
            q.add_argument("--input", type=Path, required=True)
            q.add_argument("--engine", type=Path, required=True)
            q.add_argument("--tools", type=Path, required=True)
            q.add_argument("--side", choices=["F", "B"], required=True)
            q.add_argument("--million-years", type=int, required=True)
            q.add_argument("--span", type=int, default=2500)
        elif name == "script":
            q.add_argument("--workers", type=int, required=True)
        elif name == "job":
            q.add_argument("--id", type=int, required=True)
        elif name == "rank":
            q.add_argument("--tasks", type=int, required=True)
            q.add_argument("--key", required=True)
        else:
            q.add_argument("--out", type=Path, required=True)
            q.add_argument("--cycles", type=int, default=4)
            q.add_argument("--spacing", type=int, default=3)
            q.add_argument("--sample-limit", type=int, default=16000)
            q.add_argument("--inverse-ratio", type=float, default=8)
            q.add_argument("--scale", type=int, default=14)
    a = p.parse_args()
    if a.action == "export":
        n = export(Engine(a.engine, audit=True), Tools(a.tools), a.serial, a.out, a.stride)
        print(n, "pilot restarts", sha(a.out))
        return
    if a.action == "prepare":
        cache = prepare(Engine(a.engine, audit=True), Tools(a.tools), a.cache, a.input,
                        a.side, a.million_years, a.span)
        print(cache.count, "pilot jobs,", cache.chunk, "output intervals per job,", cache.key)
        return
    cache = Cache(a.cache, audit=a.action in ("script", "fit"))
    if a.action == "job":
        cache.job(a.id)
    elif a.action == "rank":
        need(a.key == cache.key and 1 <= a.tasks <= cache.count, "changed pilot jobs")
        for i in range(rank_number(a.tasks, os.environ), cache.count, a.tasks):
            cache.job(i)
    elif a.action == "script":
        print(script(cache, a.workers))
    else:
        print("Sampled fit only", cache.fit(a.out, cycles=a.cycles, spacing=a.spacing,
              sample_limit=a.sample_limit, inverse_ratio=a.inverse_ratio, scale=a.scale))


if __name__ == "__main__":
    main()
