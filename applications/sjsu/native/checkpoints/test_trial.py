#!/usr/bin/env python3
"""Check exact chart changes and imported first-order rows. No proof jobs."""
from __future__ import annotations

import argparse
from fractions import Fraction
import math
from pathlib import Path
import subprocess
import sys
import tempfile
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import trial
import translate
import watch
from trial import axes, inputs, need, plan, reframe


def reject(fn):
    try:
        fn()
    except ValueError:
        return
    raise AssertionError("invalid input accepted")


def check(folder, side):
    engine = SimpleNamespace(app=axes.HERE.parents[1] / "validated")
    seed = axes.example(engine, side)
    unit = [int(i == j)*2**60 for i in range(12) for j in range(12)]
    epoch = axes.epoch(seed, side, unit)
    # Distinct signed entries exercise all 12 output matrices and each symmetric pair.
    chart = [4*(k-410) for k in range(inputs.ENTRIES)]
    pin = inputs.Pin(epoch, inputs.encode(chart))
    source = folder / "test.pin"
    source.write_bytes(pin.data())
    other = "B" if side == "F" else "F"
    need(trial.start(engine, side, source, True) == (pin.frame(), pin.digest()), "pin import")
    reject(lambda: trial.start(engine, other, source, True))
    reject(lambda: reframe.change(pin, other, unit, 1, 1))
    reject(lambda: reframe.change(pin, side, unit, 1, 0))
    reject(lambda: reframe.change(pin, side, [0]*144, 1, 1))
    need(reframe.change(pin, side, unit, 1, 1) == pin, "identity")
    # Change the sign of one column and cycle all twelve, crossing position and velocity.
    order = [(j+5) % 12 for j in range(12)]
    signs = [1]*11+[-1]
    d = [int(i == order[j])*signs[j]*2**60 for i in range(12) for j in range(12)]
    text = folder / "axes.txt"
    text.write_text(" ".join(map(str, d)), encoding="ascii")
    x, key = trial.start(engine, side, text, False)
    need(key == axes.sha(text) and plan.pack(x) == axes.epoch(seed, side, d), "axes import")
    changed = reframe.change(pin, side, d, 1, 2)
    need(changed.frame() == x[:12]+[v//2 for v in x[12:]], "backward signs or scaling")
    restored = reframe.change(changed, side, unit, 1, 1)
    need(restored == pin, "basis round trip")
    got = inputs.decode(changed.chart)
    for k in range(12):
        for r, (i, j) in enumerate(inputs.PAIRS):
            ij = tuple(sorted((order[i], order[j])))
            want = signs[i]*signs[j]*chart[k*78+inputs.PAIRS.index(ij)]//4
            need(got[k*78+r] == want, "bilinear transformation")
    # A shear mixes two diagonal values with the off-diagonal entry twice.
    shear = unit.copy()
    shear[1] = 2**60
    new = inputs.decode(reframe.change(pin, side, shear, 1, 1).chart)
    need(new[12] == chart[0]+2*chart[1]+chart[12], "shear")
    # Check ties to even, then round the columns with a non-dyadic scale.
    tiny = inputs.Pin(epoch, inputs.encode([2, 6, -2, -6]+[0]*932))
    half = reframe.change(tiny, side, unit, 1, 2)
    need(inputs.decode(half.chart)[:4] == [0, 2, 0, -2], "nearest grid point")
    third = reframe.change(pin, side, unit, 1, 3)
    need(third.frame()[12] == (1 << 96)//3, "rounded column")


def backward(directory, info, results, build, replay):
    """Short probes from earlier SJSU1 checkpoints with a numerical endpoint comparison."""
    record = info["reverse"]
    file = directory / "backward.txt"
    need(axes.sha(file) == record["samples"], "different backward records")
    times = (0, 6200000, 6250000, 6350000, 6400000, 6550000, 6600000, 6650000)
    rows = {t: translate.reading(line, 4*t, "B") for t, line in
            zip(times, file.read_text(encoding="ascii").splitlines(), strict=True)}
    seed = axes.example(SimpleNamespace(app=HERE.parents[1] / "validated"), "B")
    need(rows[0] == seed, "backward convention")
    if not replay:
        return
    d, _ = axes.load(results / "axes_bwd_1e9.txt")
    change, coef = watch.coefficients(seed, "B", d)
    for gap in record["intervals"]:
        a, b = gap["start"], gap["stop"]
        need(b == a+50000 and b in rows and a in rows, "unexpected backward times")
        # Translate back to physical velocities for the negative-step pilot.
        x, y = [axes.signed_seed(rows[t], "B") for t in (a, b)]
        start = axes.coarse.restart_line(a, x).encode("ascii")
        raw = subprocess.check_output([build / "watch"],
                                      input=f"-1 1 {a} {b}\n".encode()+coef+start)
        first, _, last = raw.splitlines(keepends=True)[:3]
        need(axes.resample.anchor(first, a) == axes.resample.anchor(start, a), "changed start")
        # This pilot starts independently from a higher precision calculation. Its
        # endpoint is compared in physical units, unlike a same-pilot forward restart.
        z, v = axes.resample.anchor(last, b)
        dx = max(abs(j-k) for j, k in zip(z, y[:12], strict=True))/2**160
        df = max(abs(j-k/2**96) for j, k in zip(v[:144], y[12:], strict=True))
        need(dx < 1e-12 and df < 1e-7, "backward endpoint differs")
        measured = watch.parse(raw, a, b, first, last, change, "direct")
        for key in ("B", "C"):
            need(math.isclose(measured["peaks"][key]["value"], gap[key], rel_tol=2e-6),
                 "different backward peak")
        print("Replayed backward", a, b, "endpoint differences", dx, df)


def supplied(results, folder, replay):
    """Check the two saved witnesses and the hashes of the transformed epoch charts."""
    directory = HERE / "basis/billion"
    info = axes.get(directory / "trial.json")
    for name, digest in info["inputs"].items():
        need(axes.sha(results / name) == digest, "different external input " + name)
    for side, label in [("F", "fwd"), ("B", "bwd")]:
        d = axes.load(results / f"axes_{label}_1e9.txt")[0]
        early = inputs.Pin.read(results / f"chart_{label}_1e7.pin")
        reframe.initial(early, side)
        pin = inputs.Pin.read(results / f"chart_{label}_1e8.pin")
        changed = reframe.change(pin, side, d, *info["scale"])
        need(changed.digest() == info["runs"]["transformed"]["chart_pins"][side],
             "different transformed pin")
    if replay:
        watch.build(folder / "watch")
    backward(directory, info, results, folder / "watch", replay)
    path = results / "axes_fwd_1e9.txt"
    product = Fraction(1, info["target_years"])
    for j, k in enumerate(("B", "C")):
        row = info["gaps"][k]
        gap = directory / (str(row["index"])+".txt")
        side, seed, parent, a, b, _, _ = watch.read_gap(gap, 25000)
        need(side == "F" and parent == info["forward100"]["snapshots"] and
             axes.sha(gap) == row["gap"] and a == row["index"]*25000 and
             4*a <= row["quarter"] <= 4*b, "different restart data")
        change, _ = watch.coefficients(seed, side, axes.load(path)[0])
        line = (directory / (k+".txt")).read_bytes()
        candidate = watch.exact_candidate(change, line, row["quarter"])
        need(all(row[x] == v for x, v in candidate.items()), "changed peak")
        _, values = axes.resample.anchor(line, row["quarter"])
        product *= change.at(*watch.dyadic(values))[j]
        if replay:
            job = watch.job(folder / "watch", path, gap, 25000, "direct")
            peak = job["peaks"][k]
            need(math.isclose(peak["value"], row[k], rel_tol=2e-6), "different replay peak")
            if peak["quarter"] == row["quarter"]:
                need(peak["rational_at_candidate"] == candidate, "different replay witness")
            print("Replayed interval", a, b, k, peak["value"])
    guarded = product*Fraction(*info["guard"])
    need(product < Fraction(999, 40) < guarded, "unexpected guarded comparison")
    print("Stored lower bounds on BC/target and its guarded value", float(product), float(guarded))
    print("PASS external inputs and two pilot witnesses. No trajectory proof.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results", type=Path, help="directory of external basis and chart inputs")
    parser.add_argument("--replay", action="store_true", help="repeat six short Taylor intervals")
    args = parser.parse_args()
    need(not args.replay or args.results, "replay needs the matching external inputs")
    with tempfile.TemporaryDirectory() as tmp:
        for s in "FB":
            check(Path(tmp), s)
        if args.results:
            supplied(args.results, Path(tmp), args.replay)
    print("PASS signed axes, directions, chart transport, shear, rounding and rejection cases")
