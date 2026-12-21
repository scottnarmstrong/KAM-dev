#!/usr/bin/env python3
"""Check input representation, interval composition, assumption names and rejections."""
from __future__ import annotations

import argparse
from dataclasses import replace
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import batch
import generate
import inputs
import proof
from generate import Span
from runtime import Runtime, need
import jobs
import plan
import render


def rejected(f, message=""):
    try:
        f()
    except ValueError as exc:
        need(message in str(exc), "unexpected error " + str(exc)[:480])
        return
    raise AssertionError("invalid input accepted")


def small(work):
    x = [0, -1, 1, -(1 << 119), (1 << 119)-1]
    need(inputs.decode(inputs.encode(x)) == x, "codec")
    rejected(lambda: inputs.encode([1 << 119]))
    rejected(lambda: inputs.decode(b"\0"*20))
    for side in "FB":
        pin = inputs.example(side)
        target = work / (side + ".pin")
        target.write_bytes(pin.data())
        need(inputs.Pin.read(target) == pin, "endpoint")
        need(pin.frame()[:12] == inputs.base(side)[:12], "different epoch")
        need(inputs.magnitude(inputs.decode(pin.chart)) <= 2**95, "initial chart")
        rejected(lambda: replace(pin, chart=pin.chart[1:]))
    for key, (_, _, num, exp, stop) in generate.DESIGNS.items():
        a, b = [Span(key, d, 0, stop) for d in "FB"]
        code = generate.root(a, b)
        need(f"Region {stop} ({num}/10^{exp})" in code and code.count("#print axioms") == 6,
             "wrong conclusion")
        rejected(lambda: generate.union(b, a))
        rejected(lambda: generate.union(a, a))
        rejected(lambda: generate.union(a, replace(b, start=1)))
        rejected(lambda: generate.union(a, replace(b, end=stop-1)))
        rejected(lambda: replace(a, end=stop+1))
        rejected(lambda: replace(a, start=-1))
    a, b = Span("10", "F", 0, 3), Span("10", "F", 3, 6)
    rejected(lambda: generate.union(a, replace(b, design="100")))
    rejected(lambda: generate.union(a, replace(b, start=2)))
    rejected(lambda: generate.union(a, replace(b, start=4)))
    ab = generate.union(a, b)
    start = f"'{ab.tag}.valid' depends on axioms: [propext, Classical.choice, Quot.sound,\n"
    x, y = [render.root_of(i.tag) for i in (a, b)]
    log = work / "check.log"
    log.write_text(start + x + ",\n" + y + "]\n")
    batch.check_report(log, ab, 3)
    for extra in [x, x+","+x, y+","+x+",sorryAx", y.replace("F3", "B3")+","+x,
                  y.replace("To6", "To7")+","+x, y.replace("Q10", "Q100")+","+x]:
        log.write_text(start + extra + "]\n")
        rejected(lambda: batch.check_report(log, ab, 3))
    # The last tick of ten billion years has an eleven-digit start index.
    a, b = [Span("10000staged", "F", i, i+1) for i in (39999999998, 39999999999)]
    ab = generate.union(a, b)
    start = f"'{ab.tag}.valid' depends on axioms: [propext, Classical.choice, Quot.sound,\n"
    x, y = [render.root_of(i.tag) for i in (a, b)]
    log.write_text(start + x + ",\n" + y + "]\n")
    batch.check_report(log, ab, 1)
    for wrong in ("F039999999999", "B39999999999", "F39999999998"):
        log.write_text(start + x + ",\n" + y.replace("F39999999999", wrong) + "]\n")
        rejected(lambda: batch.check_report(log, ab, 1))
    print("PASS integer inputs, eight designs, segment indices, joins and assumption names")


def change(b, start):
    """Disturb a coefficient by 2^90 grid units, keeping the alphabet and size."""
    x = bytearray(b)
    x[start+15] = 33+((x[start+15]-33) ^ 1)
    return bytes(x)


def designs(rt, work):
    """Prove a quarter year each way under each of the eight designs."""
    root = work / "designs"
    for design in generate.DESIGNS:
        segs = []
        for side in "FB":
            values = inputs.base(side)[:12]+[int(i == j)*2**96 for i in range(12)
                                            for j in range(12)]
            x = inputs.Pin(plan.pack(values), inputs.encode([0]*inputs.ENTRIES))
            segs.append(proof.series(rt, root, design, side, 0, x, 1, 1))
        batch.join(rt, root, *segs)
        costs = batch.audit(rt, root, generate.union(*segs))
        need(costs["leaves"] == 2 and costs["joins"] == 1, "wrong calculation")
        print("PASS one quarter each way and six conclusions under", design, flush=True)


def larger(rt, work):
    """Use a chart of norm 5/8 with an identity frame to exercise the new limits."""
    out = work / "larger"
    for side in "FB":
        row = inputs.base(side)[:12]+[int(i == j)*2**96 for i in range(12) for j in range(12)]
        values = [0]*inputs.ENTRIES
        values[0] = 5*2**93
        x = inputs.Pin(plan.pack(row), inputs.encode(values))
        rejected(lambda: batch.leaf(rt, out, Span("1000", side, 0, 1), x), "is false")
        for design in ("1000staged", "10000staged"):
            s = proof.series(rt, out, design, side, 0, x, 2, 1)
            batch.audit(rt, out, s, regenerate=True)
    for design in ("1000staged", "10000staged"):
        a, b = [Span(design, d, 0, 2) for d in "FB"]
        batch.join(rt, out, a, b)
        cost = batch.audit(rt, out, generate.union(a, b))
        need(cost["leaves"] == 4 and cost["joins"] == 3, "missing half-year proof")
        print("PASS 5/8 chart rejected under tight limits and accepted under", design, flush=True)


def live(rt, work):
    out = work / "joined"
    s = proof.example(rt, out, 2, 1, {})
    k = batch.audit(rt, out, s, regenerate=True)
    need(k["leaves"] == 4 and k["joins"] == 3, "join structure")
    print("PASS joined calculation and proposal regeneration", k, flush=True)
    a = Span("1000", "F", 0, 1)
    x, y = batch.get_pins(out / a.tag, batch.verify(rt, out, a))
    rejected(lambda: batch.leaf(rt, out, a, x, x), "wrong cached endpoint")
    rejected(lambda: batch.leaf(rt, out, a, x, terms=29), "wrong cached trial")
    origin = out / a.tag / "finish.pin"
    origin.write_bytes(x.data())
    rejected(lambda: batch.verify(rt, out, a), "changed endpoint")
    origin.write_bytes(y.data())
    batch.audit(rt, out, s)
    print("PASS stale trial and changed endpoint rejections", flush=True)

    raw = work / "scratch"
    raw.mkdir()
    target, _, _, _ = batch.run_leaf(rt, raw, a, x, 28, 13, False)
    need(target == y, "proposal reproduction")
    extra = raw / "extra"
    good = extra.read_bytes()
    src = jobs.source_file(raw, a.tag)
    src.parent.mkdir()
    src.write_text(generate.leaf(a, x, y), encoding="utf-8")
    (raw / "right").write_bytes(y.chart)

    def verify():
        return rt.engine.compile(raw, a.tag, {}, True)

    for bad in [good[:-1], good+b"!", change(good, 2), change(good, 2+20*(24*28+2))]:
        extra.write_bytes(bad)
        rejected(verify, "is false")
    extra.write_bytes(good)
    # The join convention permits an integer difference of 2^52 after rounding.
    row = inputs.decode(y.chart)
    row[0] += 1 << 52
    (raw / "right").write_bytes(inputs.encode(row))
    log, _ = verify()
    render.check(log, a.tag, [a.tag])
    row[0] += 1
    (raw / "right").write_bytes(inputs.encode(row))
    rejected(verify, "is false")
    print("PASS truncated, extra, wrong edge, wrong acceleration and over-limit join")
    print("PASS exact join tolerance at 2^52 units")
    for bad in [b"\x00", x.chart[:-1], x.chart+b"!"]:
        (raw / "left").write_bytes(bad)
        cmd = [rt.bend, "proposal.txt", "left", "trial", "stop", "1", "28", "13"]
        p = subprocess.run(cmd, cwd=raw, env=rt.engine.env, capture_output=True)
        need(p.returncode == 1 and p.stderr.startswith(b"bend:"), "bad left input accepted")
    print("PASS malformed input rejection in the standalone proposal generator")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--runtime", type=Path)
    p.add_argument("--designs", action="store_true", help="run a short proof for each plan")
    args = p.parse_args()
    need(not args.designs or args.runtime, "--designs requires --runtime")
    with tempfile.TemporaryDirectory() as tmp:
        small(Path(tmp))
        if args.runtime:
            rt = Runtime(args.runtime, audit=True)
            if args.designs:
                designs(rt, Path(tmp))
                larger(rt, Path(tmp))
            else:
                live(rt, Path(tmp))
