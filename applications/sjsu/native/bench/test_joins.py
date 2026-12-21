#!/usr/bin/env python3
"""Check the published assembly benchmark or an individual run of joins.py."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import math
import re
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import joins
from joins import Node, need


def reports(node, children, count, batch, labels):
    """Lean 4.35.0 prints these names in lexicographic order, one per line."""
    names = []
    for i in range(node.lo, node.hi):
        prefix = ""
        if children:
            half = count//2
            start = half if i >= half else 0
            x = start + batch*((i-start)//batch)
            t = f"NatJoinBench.L{x:08d}To{min(x+batch,start+half):08d}"
            prefix = f"_private.{t}.0.{t}."
        names.append(f"{prefix}step{i}._native.native_decide.ax_1")
    body = ",\n ".join(sorted(names)).encode("ascii")
    for label in labels:
        yield f"'{node.tag}.{label}' depends on axioms: [".encode("ascii")
        yield body
        yield b"]\n"


def check_row(row, node, children, kind, count, batch):
    need(row["tag"] == node.tag and row["kind"] == kind, "wrong join")
    need(row["children"] == len(children) and row["leaves"] == node.hi-node.lo, "wrong size")
    need(row["reports"] == (6 if kind == "final" else 1), "wrong report count")
    for key in ("cpu_seconds", "wall_seconds", "inspect_cpu_seconds", "max_rss_kib", "olean_bytes"):
        need(math.isfinite(row[key]) and row[key] > 0, "invalid measurement")
    need(re.fullmatch(r"[a-f0-9]{64}", row["interface"]), "invalid interface hash")
    text, labels = joins.module(node, children, kind == "final")
    need(hashlib.sha256(text.encode("ascii")).hexdigest() == row["source"], "wrong Lean module")
    size, h = 0, hashlib.sha256()
    for chunk in reports(node, children, count, batch, labels):
        h.update(chunk)
        size += len(chunk)
    need(h.hexdigest() == row["log"] and size == row["log_bytes"], "wrong dependency report")


def check(sample):
    """For a full result, reproduce every module and dependency log. Also accept a root extract."""
    count, batch, fan = (sample[k] for k in ("count", "batch", "fan"))
    need(sample["driver"] == joins.sha(HERE/"joins.py"), "different driver")
    need(0 < count <= 8000000 and count % 2 == 0, "bad size")
    need(1 <= batch <= 512 and 2 <= fan <= 64, "bad branching")
    half = count//2
    roots = [Node(0, half), Node(half, count)]
    if "jobs" in sample:
        data = iter(sample["jobs"])
        for side in roots:
            level = [Node(i, min(i+batch, side.hi)) for i in range(side.lo, side.hi, batch)]
            for node in level:
                check_row(next(data), node, [], "leaves", count, batch)
            while len(level) > 1:
                out = []
                for i in range(0, len(level), fan):
                    children = level[i:i+fan]
                    parent = Node(children[0].lo, children[-1].hi)
                    if len(children) > 1:
                        check_row(next(data), parent, children, "join", count, batch)
                    out.append(parent)
                level = out
            need(level == [side], "missing join")
        final = next(data)
        need(next(data, None) is None, "unexpected measurements")
    else:
        final = sample["final"]
    check_row(final, Node(0, count), roots, "final", count, batch)
    print("Reconstructed", count, "dependencies per final claim in", final["log_bytes"], "bytes")


def altered():
    # A short last batch and one repeated boundary index exercise this parser.
    with tempfile.TemporaryDirectory() as d:
        path = Path(d)/"report.log"
        node = Node(0, 10)
        text = b"".join(reports(node, True, 10, 4, ["valid"]))
        def test(log):
            path.write_bytes(log)
            joins.verify(path, node, True, ["valid"], 4, 5)
        test(text)
        for log in (text[:-2], text+b" ", text.replace(b"step1.", b"step2."),
                    text.replace(b"To00000004", b"To00000003", 1),
                    text.replace(b"step1.", b"step11."), text.replace(b"valid", b"other"),
                    text.replace(b"._native", b"._extra", 1), text[:text.rfind(b",")]+b"]\n"):
            try:
                test(log)
            except ValueError:
                continue
            raise ValueError("altered report accepted")


if __name__ == "__main__":
    altered()
    if sys.argv[1:]:
        for arg in sys.argv[1:]:
            check(json.loads(Path(arg).read_text()))
    else:
        for record in json.loads((HERE/"joins.json").read_text()):
            check(record)
