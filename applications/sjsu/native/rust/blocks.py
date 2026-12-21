#!/usr/bin/env python3
"""Check the proposal files against complete blocks previously accepted by Lean."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parent / "bench")]
import symmetric
from compare import propose
from engine import Engine, get, need, put, sha
from plan import BLOCK, ROW, unpack


def check(data):
    reference = symmetric.calibration()
    need(set(data) == set(reference), "missing or extra design")
    for n, rows in data.items():
        ref = reference[n]["symmetric"]["leaves"]
        need([v["name"] for v in rows] == [v["name"] for v in ref], "different blocks")
        for r, b in zip(rows, ref):
            need(b["witness"] == r["witness"], "proposal differs from the accepted input")
            need(0 < r["bytes"] <= BLOCK*135000, "wrong file size")
            need(0 < r["cpu"] < float("inf") and 0 < r["wall"] < float("inf"), "timing")
            need(len(r["endpoint"]) == 64 and len(bytes.fromhex(r["endpoint"])) == 32, "endpoint")
        print(f"{n} million-year settings, first pair. "
              f"{sum(x['bytes'] for x in rows):,} bytes, "
              f"{sum(x['cpu'] for x in rows):.3f} CPU s for Rust-assisted proposals.")


def trial(engine):
    need(engine.data["with_rust"], "use --with-rust for this comparison")
    data = {}
    for n, record in symmetric.calibration().items():
        rows = []
        for side, leaf in zip("FB", record["symmetric"]["leaves"]):
            raw = symmetric.checkpoints(int(n), side)
            need(hashlib.sha256(raw).hexdigest() == record["table"][side], "different input")
            with tempfile.TemporaryDirectory() as tmp:
                work = Path(tmp)
                end, t = propose(engine, work, unpack(raw[:ROW]), BLOCK, int(n))
                f = work / "proposal.txt"
                digest = sha(f)
                need(digest == leaf["witness"], "changed proposal " + leaf["name"])
                encoded = (" ".join(map(str, end)) + "\n").encode()
                rows.append(dict(name=leaf["name"], bytes=f.stat().st_size, witness=digest,
                                 endpoint=hashlib.sha256(encoded).hexdigest(), **t))
                print(n, side, "matched", digest, flush=True)
        data[n] = rows
    return data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--engine", type=Path)
    p.add_argument("--out", type=Path)
    a = p.parse_args()
    if a.engine is None and a.out is None:
        return check(get(HERE / "blocks.json"))
    need(a.engine and a.out and not a.out.exists(), "specify a Rust engine and new output path")
    data = trial(Engine(a.engine, audit=True))
    check(data)
    put(a.out, data)


if __name__ == "__main__":
    main()
