#!/usr/bin/env python3
"""Measure Lean join overhead on natural number comparisons. No SJSU orbit data."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

FILE = Path(__file__).resolve()
sys.path.insert(0, str(FILE.parents[1]))
from engine import need, put, sha
from reports import read_line


@dataclass(frozen=True)
class Node:
    lo: int
    hi: int

    @property
    def tag(self):
        return f"NatJoinBench.L{self.lo:08}To{self.hi:08}"


HEADER = """/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Init
"""


def module(node, children, root):
    """Use one compiled decision for each i < i+1. All other terms use transitivity."""
    lines = [*HEADER.splitlines(), *("import "+v.tag for v in children), "",
             "/-! Synthetic dependency counts. This file proves natural number inequalities. -/",
             "public section", "namespace "+node.tag, ""]
    inputs = []
    if children:
        for i, v in enumerate(children):
            lines.append(f"private theorem h{i} : ({v.lo} : Nat) < {v.hi} := {v.tag}.valid")
            inputs.append((v, f"h{i}"))
    else:
        for i in range(node.lo, node.hi):
            lines.append(f"private theorem step{i} : ({i} : Nat) < {i+1} := by native_decide")
            inputs.append((Node(i, i+1), f"step{i}"))
    next_id = len(inputs)
    while len(inputs) > 1:
        layer = []
        for i in range(0, len(inputs)-1, 2):
            (a, x), (b, y) = inputs[i:i+2]
            need(a.hi == b.lo, "disconnected intervals")
            name = f"h{next_id}"
            next_id += 1
            lines.append(f"private theorem {name} : ({a.lo} : Nat) < {b.hi} := Nat.lt_trans {x} {y}")
            layer.append((Node(a.lo, b.hi), name))
        if len(inputs) % 2:
            layer.append(inputs[-1])
        inputs = layer
    need(inputs[0][0] == node, "incorrect join")
    labels = ["valid"] + ([f"report{i}" for i in range(1, 6)] if root else [])
    for label in labels:
        term = inputs[0][1] if label == "valid" else "valid"
        lines.append(f"theorem {label} : ({node.lo} : Nat) < {node.hi} := {term}")
    lines.extend(["", *("#print axioms "+k for k in labels), "", "end "+node.tag, ""])
    need(len(lines) <= 1500 and all(len(s) <= 100 for s in lines), "source too large")
    return "\n".join(lines), labels


def verify(path, node, child, labels, batch, half):
    """Check all printed private compiler names including provenance and multiplicities."""
    expected = node.hi-node.lo
    with path.open(encoding="utf-8") as f:
        for name in labels:
            prefix = f"'{node.tag}.{name}' depends on axioms: ["
            text = read_line(f)
            need(text.startswith(prefix), "missing claim")
            text = text[len(prefix):]
            bits = bytearray((expected+7)//8)
            count = 0
            while True:
                need(text and text[-1] in ",]", "malformed axiom list")
                for raw in text[:-1].split(","):
                    value = raw.strip()
                    match = re.search(r"step(\d+)\._native\.native_decide\.ax_1$", value)
                    need(match, "unexpected axiom "+value[:200])
                    index = int(match[1])
                    need(node.lo <= index < node.hi, "unexpected index")
                    target = f"step{index}._native.native_decide.ax_1"
                    if child:
                        base = index//half*half
                        a = base+(index-base)//batch*batch
                        tag = Node(a, min(a+batch, base+half)).tag
                        target = f"_private.{tag}.0.{tag}."+target
                    need(value == target, "different name "+value[:200])
                    k, bit = divmod(index-node.lo, 8)
                    need(not bits[k] & (1 << bit), "repeated compiler assumption")
                    bits[k] |= 1 << bit
                    count += 1
                if text.endswith("]"):
                    break
                text = read_line(f)
            need(count == expected, "missing assumption")
        need(not f.read(1), "unexpected log contents")


def build(lean, home, node, children, kind, batch, half):
    """As in the cluster driver, import just the immediate public .olean files."""
    text, labels = module(node, children, kind == "final")
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env.pop("LEAN_PATH", None)
    with tempfile.TemporaryDirectory(dir=home) as tmp:
        cwd = Path(tmp)
        f = cwd/Path(*node.tag.split(".")).with_suffix(".lean")
        f.parent.mkdir()
        f.write_text(text, encoding="utf-8")
        parts = {p.tag: [[str(home/(p.tag+".olean"))], []] for p in children}
        setup = cwd/"setup.json"
        put(setup, dict(name=node.tag, isModule=True, plugins=[], dynlibs=[], options={},
                        importArts=parts))
        out = cwd/"test.olean"
        cmd = [lean, "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
        if not children:
            # A single file contains multiple independent native checks.
            cmd += ["-DElab.async=false"]
        cmd += ["-R", cwd, "-o", out, "--setup="+str(setup), f]
        log = cwd/"report.log"
        before = time.monotonic()
        with log.open("wb") as stream:
            with subprocess.Popen(cmd, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT) as p:
                _, status, usage = os.wait4(p.pid, 0)
                p.returncode = os.waitstatus_to_exitcode(status)
        wall = time.monotonic()-before
        if p.returncode:
            with log.open("rb") as stream:
                raise ValueError(f"{node.tag} failed {p.returncode}: "+
                                 stream.read(1024).decode(errors="replace"))
        t0 = time.process_time()
        verify(log, node, bool(children), labels, batch, half)
        audit = time.process_time()-t0
        record = dict(tag=node.tag, kind=kind, leaves=node.hi-node.lo, children=len(children),
                      reports=len(labels), cpu_seconds=usage.ru_utime+usage.ru_stime,
                      wall_seconds=wall, inspect_cpu_seconds=audit, max_rss_kib=usage.ru_maxrss,
                      olean_bytes=out.stat().st_size, log_bytes=log.stat().st_size,
                      source=sha(f), log=sha(log), interface=sha(out))
        out.rename(home/(node.tag+".olean"))
        return record


def generate(lean, folder, count, batch, fan):
    need(count > 0 and count % 2 == 0 and count <= 8000000, "positive even count up to 8000000")
    need(1 <= batch <= 512 and 2 <= fan <= 64, "bad file or branch size")
    half = count//2
    roots, rows = [], []
    for side in (0, half):
        group = [Node(a, min(a+batch, side+half)) for a in range(side, side+half, batch)]
        for node in group:
            rows.append(build(lean, folder, node, [], "leaves", batch, half))
        while len(group) > 1:
            upper = []
            for j in range(0, len(group), fan):
                children = group[j:j+fan]
                node = Node(children[0].lo, children[-1].hi)
                if len(children) > 1:
                    rows.append(build(lean, folder, node, children, "join", batch, half))
                    for p in children:
                        (folder/(p.tag+".olean")).unlink()
                upper.append(node)
            group = upper
        roots.append(group[0])
        print("Joined", group[0].tag, file=sys.stderr, flush=True)
    rows.append(build(lean, folder, Node(0, count), roots, "final", batch, half))
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="Lean 4.35.0 executable")
    parser.add_argument("--count", type=int, default=128)
    parser.add_argument("--batch", type=int, default=32)
    parser.add_argument("--fan", type=int, default=16)
    parser.add_argument("--out", type=Path, required=True, help="new JSON report path")
    args = parser.parse_args()
    need(not args.out.exists(), "choose a fresh result path")
    exe = shutil.which(args.lean)
    need(exe is not None, "missing Lean")
    version = subprocess.check_output([exe, "--version"], text=True).strip()
    need("version 4.35.0," in version, "use the pinned Lean toolchain")
    prefix = subprocess.check_output([exe, "--print-prefix"], text=True).strip()
    binary = Path(prefix)/"bin"/"lean"
    need(subprocess.check_output([binary, "--version"], text=True).strip() == version,
         "unexpected toolchain prefix")
    with tempfile.TemporaryDirectory() as d:
        rows = generate(str(binary), Path(d).resolve(), args.count, args.batch, args.fan)
    with args.out.open("x", encoding="ascii") as f:
        json.dump(dict(lean=version, count=args.count, batch=args.batch, fan=args.fan,
                       driver=sha(FILE), jobs=rows),
                  f, sort_keys=True, indent=2)
        f.write("\n")
    print("Validated all synthetic assumption sets", rows[-1])


if __name__ == "__main__":
    main()
