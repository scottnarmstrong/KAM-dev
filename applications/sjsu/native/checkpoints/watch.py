#!/usr/bin/env python3
"""Check an imported basis at every Taylor pilot step of a single restart interval."""
from __future__ import annotations

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import axes
from axes import HERE, need, sha
from axes_exact import Change, dyadic, eye, inverse, matrix, multiply

MODES = ("pilot", "direct", "form", "both")
SOURCES = ("watch.py", "watch.cpp", "pilot.cpp", "step.hpp", "fixed.hpp", "initial.h",
           "axes.py", "axes_exact.py", "coarse.py", "tools.py", "resample.py", "../demo.py",
           "../plan.py", "../engine.py", "../allocation/run.py")
DIAGNOSTICS = ("norm_gap", "inverse_gap", "form_residual", "direct_residual", "skew_gap")


def sources():
    return {f: sha(HERE/f) for f in SOURCES}


def build(dest):
    dest = dest.resolve()
    dest.mkdir(parents=True, exist_ok=False)
    initial = sources()
    pilot = (HERE/"pilot.cpp").read_bytes()
    marker = b"\nint main(int argc,char**argv){\n"
    need(pilot.count(marker) == 1, "changed pilot entry point")
    flags = ["-std=c++20", "-O3", "-Wall", "-Wextra", "-ffp-contract=off", "-fwrapv"]
    compiler = shlex.split(os.environ.get("CXX", "c++"))
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp)/"pilot-core.hpp").write_bytes(pilot.split(marker)[0])
        subprocess.run(compiler+flags+["-I", tmp, "-I", str(HERE), str(HERE/"watch.cpp"),
                                      "-o", str(dest/"watch")], check=True)
    need(initial == sources(), "changed diagnostic")
    info = dict(sources=initial, binary=sha(dest/"watch"), flags=flags)
    (dest/"build.json").write_text(json.dumps(info, indent=2)+"\n", encoding="ascii")


def select(path, index, out):
    """Extract the epoch, start and stop. A single job never walks the full history."""
    key = sha(path)
    with path.open("rb") as f:
        line = f.readline(128)
        side = line.decode("ascii").split()[2]
        need(side in ("F", "B"), "bad side")
        f.seek(0)
        count, span = axes.header(f, side, max(axes.LENGTHS))
        need(0 <= index < count, "missing interval")
        start, stop = index*span, (index+1)*span
        rows = [f"SJSU-GAP 1 {side} {start} {stop} {key}\n".encode()]
        for i in range(count+1):
            line = f.readline(axes.resample.MAX_LINE+1)
            need(line.endswith(b"\n"), "truncated input")
            if i == 0:
                rows.append(line)
            if i in (index, index+1):
                axes.resample.anchor(line, i*span)
                rows.append(line)
        need(not f.read(1) and sha(path) == key, "changed or extra pilot data")
    with out.open("xb") as f:
        f.writelines(rows)


def divide(a, p):
    return [[Fraction(x, p) for x in row] for row in a]


def transpose(a):
    return list(zip(*a, strict=True))


def forms():
    """Heliocentric positions and relative velocities, divided by the solar mass."""
    src = (HERE/"initial.h").read_text(encoding="ascii").split("init_ratios[] = {")[1].split("}")[0]
    terms = re.findall(r"make_real\((\d+), (0x[\da-f]+)ULL, (0x[\da-f]+)ULL\)", src)
    c = [Fraction((int(a) << 128)+(int(b, 16) << 64)+int(d, 16), 1 << 160)
         for a, b, d in terms]
    need(len(c) == 3 and min(c) > 0, "missing masses")
    omega, opposite = eye(0), eye(0)
    for i in range(6):
        for j in range(i % 2, 6, 2):
            a, b = c[i//2], c[j//2]
            m = (a if i == j else 0)-a*b/(1+sum(c))
            n = 1+(1/a if i == j else 0)
            omega[i][j+6], omega[i+6][j] = m, -m
            opposite[i][j+6], opposite[i+6][j] = -n, n
    need(multiply(omega, opposite) == eye(1), "mass form inverse")
    return omega, opposite


def coefficients(seed, side, values):
    initial = axes.signed_seed(seed, side)[12:]
    need(all(x % (1 << 36) == 0 for x in initial), "pilot not on 60-bit grid")
    a, d = matrix([x >> 36 for x in initial]), matrix(values)
    change = Change(a, d)
    right = divide(change.right, change.r)
    omega, opposite = forms()
    di, p = inverse(d)
    f = divide(d, axes.UNIT)
    fi = [[Fraction(x*axes.UNIT, p) for x in row] for row in di]
    k = multiply(multiply(transpose(f), omega), f)
    ki = multiply(multiply(fi, opposite), transpose(fi))
    need(multiply(ki, k) == eye(1), "frame form inverse")
    with localcontext() as ctx:
        ctx.prec = 42
        text = "".join(" ".join(str(Decimal(v.numerator)/v.denominator) for v in row)+"\n"
                       for block in (right, omega, ki, k) for row in block)
    return change, text.encode()


def read_gap(path, expected):
    with path.open("rb") as f:
        header = f.readline(192).decode("ascii").split()
        need(len(header) == 6 and header[:2] == ["SJSU-GAP", "1"]
             and header[2] in ("F", "B") and re.fullmatch("[0-9a-f]{64}", header[5]),
             "wrong interval header")
        side = header[2]
        start, stop = map(int, header[3:5])
        need(0 <= start < stop <= 10**10 and stop-start == expected, "unexpected duration")
        rows = [f.readline(axes.resample.MAX_LINE+1) for _ in range(3)]
        need(not f.read(1), "extra interval data")
    seed = axes.example(SimpleNamespace(app=HERE.parents[1]/"validated"), side)
    axes.resample.initial(rows[0], seed, side)
    need(start or rows[0] == rows[1], "wrong initial sample")
    for line, t in zip(rows[1:], (start, stop), strict=True):
        axes.resample.anchor(line, t)
    return side, seed, header[5], start, stop, rows[1], rows[2]


def exact_candidate(change, line, tick):
    _, values = axes.resample.anchor(line, tick)
    b, c = change.at(*dyadic(values))
    return dict(B=float(b), C=float(c), record=hashlib.sha256(line).hexdigest())


def parse(raw, a, b, first, last, change, mode):
    lines = iter(raw.splitlines(keepends=True))
    need(next(lines) == first, "starting sample mismatch")
    label, time, bits = next(lines).split()
    seconds = float(time)
    need(label == b"CPU" and 0 <= seconds < math.inf and int(bits) >= 53, "bad timing")
    need(next(lines) == last, "restart did not reproduce the saved endpoint")
    names = {"pilot": (), "direct": ("B", "C"), "form": ("B", "G"),
             "both": ("B", "C", "G")}[mode]
    peaks = {}

    def peak(key):
        name, value, quarter = next(lines).split()
        x, t = float(value), int(quarter)
        need(key == name.decode("ascii") and 0 <= x < math.inf and 4*a <= t <= 4*b, "bad peak")
        return dict(value=x, quarter=t)

    for key in names+(DIAGNOSTICS if mode == "both" else ()):
        peaks[key] = peak(key)
    rows = {}
    for key, label in (("C", "direct"), ("G", "form")):
        if key in names:
            rows[label] = [peak(label+"_row") for _ in range(12)]
            need(max(r["value"] for r in rows[label]) == peaks[key]["value"], "row mismatch")
    for key in names:
        x = peaks[key]
        x["rational_at_candidate"] = exact_candidate(change, next(lines), x["quarter"])
    need(not list(lines), "extra diagnostic records")
    return dict(cpu_seconds=seconds, significand_bits=int(bits), peaks=peaks, rows=rows)


def job(build, basis, path, expected, mode):
    info = json.loads((build/"build.json").read_text(encoding="ascii"))
    need(info["sources"] == sources() and info["binary"] == sha(build/"watch"), "rebuild watch")
    key = sha(path)
    side, seed, parent, a, b, first, last = read_gap(path, expected)
    d, digest = axes.load(basis)
    change, coef = coefficients(seed, side, d)
    data = f"{1 if side == 'F' else -1} {MODES.index(mode)} {a} {b}\n".encode()+coef+first
    run = subprocess.run([build/"watch"], input=data, stdout=subprocess.PIPE, check=True)
    stats = parse(run.stdout, a, b, first, last, change, mode)
    need(sha(path) == key and sha(basis) == digest and sha(build/"watch") == info["binary"]
         and sources() == info["sources"], "changed inputs")
    return dict(side=side, start=a, stop=b, vertices=4*(b-a)+1, mode=mode, axes=digest,
                gap=key, snapshots=parent, build=info, **stats)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="action", required=True)
    p = subs.add_parser("build")
    p.add_argument("--out", type=Path, required=True)
    p = subs.add_parser("select")
    p.add_argument("--snapshots", type=Path, required=True)
    p.add_argument("--index", type=int, required=True)
    p.add_argument("--out", type=Path, required=True)
    p = subs.add_parser("job")
    p.add_argument("--build", type=Path, required=True)
    p.add_argument("--axes", type=Path, required=True)
    p.add_argument("--gap", type=Path, required=True)
    p.add_argument("--years", type=int, required=True, help="length of this single interval")
    p.add_argument("--mode", choices=MODES, default="both")
    a = parser.parse_args()
    if a.action == "build":
        build(a.out)
    elif a.action == "select":
        select(a.snapshots, a.index, a.out)
    else:
        print("Floating point pilot only. No orbit proof.", file=sys.stderr)
        print(json.dumps(job(a.build, a.axes, a.gap, a.years, a.mode), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
