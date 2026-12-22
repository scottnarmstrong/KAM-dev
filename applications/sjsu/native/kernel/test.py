#!/usr/bin/env python3
"""Offline checks and an optional 1.5-year proof with standalone kernel replay."""
from __future__ import annotations

import argparse
from dataclasses import asdict
import gzip
import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import block
import capture
import demo
import export
import jobs
import million
import private
import render
import verify
from engine import Engine, get, need, sha
from plan import Shape, prepare


def reject(call):
    try:
        call()
    except (ValueError, FileNotFoundError):
        return
    raise AssertionError("bad input was accepted")


def names(shape, part):
    tag = shape.tag(part)
    if part.side:
        reports = ["valid"]
    elif shape.length == 1:
        reports = million.conclusions(shape.count)[2]
    else:
        reports = render.conclusions(shape.length, shape.ticks)[2]
    labels = [tag + "." + claim for claim in reports]
    info = dict(shape=asdict(shape), root=asdict(part), module=tag, reports=reports,
                compiled_decisions=len(shape.leaves(part)), claims=labels)
    expected = verify.STANDARD | {render.root_of(m) for m in shape.leaves(part)}
    verify.match_jobs(info, expected)
    verify.match_jobs(dict(info, claims=labels[:1]), expected)
    reject(lambda: verify.match_jobs(dict(info, claims=[]), expected))
    reject(lambda: verify.match_jobs(dict(info, module=tag+"x"), expected))
    bad = expected - {render.root_of(shape.leaves(part)[0])} | {"wrong.axiom"}
    reject(lambda: verify.match_jobs(info, bad))


def export_names():
    header = {"meta": {"lean": verify.HEADER, "format": {"version": "3.1.0"}}}
    rows = [header, {"in": 1, "str": {"pre": 0, "str": "A"}},
            {"in": 2, "num": {"pre": 1, "i": 0}},
            {"in": 3, "str": {"pre": 0, "str": "T"}},
            {"axiom": {"name": 2, "isUnsafe": False}}, {"thm": {"name": 3, "type": 1, "value": 2}}]

    def read(items, tail=b""):
        lines = [(json.dumps(obj) + "\n").encode() for obj in items]
        return verify.inspect(lines + ([tail] if tail else []), ["T"], {"A.0"})

    need(read(rows)["theorems"] == 1, "theorem count")
    for item in (b'{ "axiom" : {"name":1,"isUnsafe":false}}',
                 b'{"a\\u0078iom":{"name":1,"isUnsafe":false}}',
                 b'{"thm" : {"name":3,"type":1,"value":2}}', b'{"ie":12,"ie":13}'):
        reject(lambda: read(rows, item))
    for node in ({"pre": 0, "str": "A.0"}, {"pre": 1, "str": "0"}):
        reject(lambda: read(rows[:2] + [{"in": 2, "str": node}] + rows[3:]))
    for index in (-1, False, 2.0, 4):
        reject(lambda: read(rows[:4] + [{"axiom": {"name": index, "isUnsafe": False}}]
                            + rows[5:]))


def offline(tmp):
    export_names()
    for length in (1, 10, 100, 1000, 10000):
        for n in (1, 3, 400, 4000) if length > 1 else (1, 3, 400):
            shape = Shape(length, n)
            names(shape, shape.part(shape.depth+1, 0))
            if n > 1:
                for slot in (0, 1):
                    names(shape, shape.part(1, slot))
            plan = SimpleNamespace(shape=shape, key="1"*64, home=tmp/"x y'$(false)")
            text = capture.script(plan, 3, per_node=2)
            subprocess.run(["bash", "-n"], input=text, text=True, check=True)
            steps = [shlex.split(s) for s in text.splitlines() if s.startswith("srun ")]
            need(len(steps) == len(shape.jobs), "step count")
            for index, args in enumerate(steps):
                need(args[args.index("--out")+1] == str(plan.home), "shell quoting")
                need(int(args[args.index("--tasks")+1]) == min(3, shape.jobs[index]), "ranks")
    src = tmp / "object"
    hint = tmp / "proposal"
    text = bytes(range(256)) * 5317
    hint.write_bytes(text)
    for start, end in [(b"", b""), (b"abc", b""), (b"def", b"ghi")]:
        src.write_bytes(start + text + end)
        for token in (None, hint):
            private.store(src, token, tmp)
            meta = get(tmp / "private.json")
            dst = tmp / "copy"
            private.insert(tmp, hint, dst, meta)
            need(sha(src) == sha(dst), "different reconstructed object")
            dst.unlink()
            reject(lambda: private.insert(tmp, hint, dst, dict(meta, original="0"*64)))
            dst.unlink()
    hint.write_bytes(text[:-1] + b"!")
    reject(lambda: private.store(src, hint, tmp))
    hint.write_bytes(b"absent")
    reject(lambda: private.store(src, hint, tmp))
    print("PASS exact decisions, schedules, altered proposals and private objects", flush=True)


def invalid_term(bundle, target, scratch, checker):
    """Alter the final theorem body while keeping a well-formed export."""
    raw = gzip.decompress((bundle / "proof.ndjson.gz").read_bytes())
    prefix, last = raw.rstrip(b"\n").rsplit(b"\n", 1)
    item = json.loads(last)
    proof = item["thm"]
    proof["value"] = proof["type"]
    bad = scratch / "rejected.ndjson"
    bad.write_bytes(prefix + b"\n" + json.dumps(item, separators=(",", ":")).encode() + b"\n")
    r = subprocess.run([checker, "--from-export", bad], capture_output=True, text=True)
    need(r.returncode != 0 and "declaration type mismatch" in r.stdout and target in r.stdout,
         "unexpected result on changed proof term")


def trial(base, engine, full):
    shape = Shape(10, 3, unit=2, fan=2, method="alternate", batched=True)
    rows = demo.tables(engine, base / "tables", 10, 3, 2)
    plan = prepare(base / "plan", engine, shape, rows)
    reject(lambda: capture.job(plan, shape.depth+1, 0))
    code = capture.script(plan, 2, per_node=2)
    # Execute just the Python commands for each emulated rank. No scheduler is contacted.
    for command in code.splitlines():
        if not command.startswith("srun "):
            continue
        args = shlex.split(command)
        count = int(args[args.index("--tasks")+1])
        for number in range(count):
            env = dict(os.environ, SLURM_STEP_NUM_TASKS=str(count), SLURM_PROCID=str(number))
            subprocess.run(args[args.index("python3"):], env=env, check=True)
    summary = capture.audit(plan.home, restore=True)
    need(summary["compiled_decisions"] == 6 and summary["methods"] ==
         {"join": 5, "direct": 3, "c": 3}, "different schedule")
    need(summary["omitted_proposal_bytes"] > 0, "missing proposal compression")
    need(jobs.status(plan.home, audit=True)["present"] == 11, "ordinary audit")
    part = shape.part(0, 1)
    folder = plan.folder(part)
    for name in (*private.CONTENT, "terms.json", "proof.olean"):
        path = folder / name
        raw = path.read_bytes()
        path.write_bytes(raw + b"!")
        reject(lambda: capture.check(plan, part))
        path.write_bytes(raw)
    need(capture.job(plan, 0, 1)["method"] == "c", "repeat call")
    need(block.replay(plan.home, 1, False)["compiled_decisions"] == 1, "leaf replay")
    checker = engine.lean.parent / "leanchecker"
    targets = [("small", 1, 0, False), ("first", None, None, True)]
    if full:
        targets.append(("all", None, None, False))
    for label, stage, slot, first in targets:
        bundle = base / label
        result = export.make(plan.home, bundle, stage, slot, first)
        key = result["receipt"]
        verify.verify(bundle, key, checker)
        reject(lambda: verify.verify(bundle, "x"*64))
        if first:
            invalid_term(bundle, result["claims"][0], base, checker)
        path = bundle / "report.log"
        path.write_bytes(path.read_bytes() + b"x")
        reject(lambda: verify.verify(bundle, key))
    print("PASS reversible storage, block, joins, standalone replay and changed-term rejection")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", type=Path, help="engine with C or Rust/C proposals")
    parser.add_argument("--full", action="store_true", help="also export the dynamical conclusions")
    args = parser.parse_args()
    need(not args.full or args.engine, "--full requires --engine")
    with tempfile.TemporaryDirectory() as work:
        offline(Path(work))
        if args.engine:
            trial(Path(work), Engine(args.engine, audit=True), args.full)
