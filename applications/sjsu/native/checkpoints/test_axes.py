#!/usr/bin/env python3
"""Check imported frame signs, rational arithmetic, restarts and optional Lean joins."""
from __future__ import annotations

import argparse
from fractions import Fraction
import math
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import axes
import axes_exact as exact
from test import rejects
from axes import example, need, pack, sha
import jobs
import plan
from shooting import Pass


def small(work):
    a = exact.eye(16)
    d = exact.eye(32)
    d[0], d[1] = d[1], d[0]
    x = exact.eye(9)
    x[2][4] = -3
    x[0], x[3] = x[3], x[0]
    b, c = exact.Change(a, d).at(x, 4)
    need(b == 6 and c == Fraction(8, 27), "wrong rational norms")
    rejects(lambda: exact.inverse(exact.eye(0)))
    y = [float(k) for k in range(144)] + [2.**-73]*144
    m, q = exact.dyadic(y)
    need(m[5][4] == 64*q+1 and q == 2**73, "missing carry")
    for mode in ("F", "B"):
        seed = list(range(156))
        frame = [k+10000*(k % 13 == 0) for k in range(144)]
        f = work/(mode+".bin")
        out = work/(mode+".txt")
        f.write_bytes(axes.epoch(seed, mode, frame))
        row = plan.unpack(f.read_bytes())
        need(row[:12] == seed[:12] and row[13] == 1 << 36 and
             row[84] == (72 if mode == "F" else -72) << 36, "orientation")
        axes.export(f, mode, out)
        need(axes.load(out)[0] == frame, "round trip")
        valid = out.read_text()
        out.write_text(" ".join(valid.split())+"\n")
        need(axes.load(out)[0] == frame, "single line basis")
        for bad in (valid.rsplit(" ", 1)[0], valid+"1", valid.replace("10000 ", "0.5 ", 1),
                    valid.replace("10000 ", str(1 << 91)+" ", 1), "0 "*144):
            out.write_text(bad)
            rejects(lambda: axes.load(out))
        row[12] = 1
        f.write_bytes(pack(row))
        rejects(lambda: axes.export(f, mode, work/"broken"))
    values = {"B": 2.45, "C": 8e8}
    need(axes.scales(values, 100, 1.15)["tight"]["current_in_range"] and
         not axes.scales(values, 100, 1.5)["tight"]["overlap"], "scale interval")
    need("reserve" in axes.scales(values, 1000, 1) and
         "tight" not in axes.scales(values, 10000, 1), "wrong target")
    prefix = dict(years=10**8, B=3.25, C=6.5e9)
    need(axes.target(prefix, 1000) == dict(years=10**9, sampled_through=10**8,
                                           C_over_target=6.5, BC_over_target=21.125),
         "normalized a prefix by the wrong duration")
    need(axes.target(prefix, 100)["BC_over_target"] == 211.25, "full duration")
    rejects(lambda: axes.target(prefix, 10))
    print("PASS exact norms, frame orientation, scale intervals and prefix normalization", flush=True)


def samples():
    source = axes.HERE/"basis"
    data = axes.get(source/"observed.json")
    sparse, dense = data["sparse"], data["denser"]
    actual = exact.compare(source/"samples.txt", source/"forward.txt", 100, "F")
    need(actual == sparse and sparse["samples"] == 11, "changed sparse calculation")
    need(sparse["axes"] == dense["axes"] and dense["side"] == "F" and
         dense["years"] == sparse["years"] == 10**8 and dense["samples"] == 4001,
         "unexpected dense summary")
    for record in (sparse, dense):
        norms = []
        for name in ("B", "C"):
            peak = record["peaks"][name]
            x = Fraction(int(peak["numerator"]), int(peak["denominator"]))
            need(peak["value"] == float(x) and peak["year"] % 25000 == 0 and
                 0 <= peak["year"] <= record["years"], "stored norm")
            norms.append(x)
        need(float(norms[0]*norms[1]/record["years"]) == record["BC_over_T"], "wrong ratio")
    print("PASS 11 saved samples and the arithmetic of the 4,001-sample report", flush=True)


def trial(work, e, tools, side):
    base = work/side
    base.mkdir()
    raw = base/"raw"
    axes.coarse.fit(e, tools, raw, side, 100, 2, span=1, chunk=1, cycles=0)
    snap = base/"pilot"
    axes.resample.export(e, tools, raw, snap, 1)
    original = base/"epoch.bin"
    seed = example(e, side)
    # A signed column permutation changes the initial matrix but preserves both row norms.
    row = seed[:12]+[-a if j % 12 == 3 else a for j, a in enumerate(seed[12:])]
    original.write_bytes(pack(row))
    basis = base/"matrix.txt"
    axes.export(original, side, basis)
    run = base/"import"
    info = axes.evaluate(basis, side, 100, snapshots_file=snap, engine=e, tools=tools, out=run)
    check = exact.compare(snap, basis, 100, side, app=e.app)
    need(math.isclose(check["BC_over_T"], info["rounded"]["BC_over_T"], rel_tol=1e-5), "norms")
    need((run/"rough/epoch.bin").read_bytes() == original.read_bytes(), "changed epoch")
    need(sha(run/"rough/starts.bin") == sha(raw/"rough/starts.bin"), "changed pilot states")
    rejects(lambda: axes.evaluate(basis, side, 100, snapshots_file=snap, engine=e, tools=tools, out=run))
    other = "B" if side == "F" else "F"
    rejects(lambda: axes.evaluate(basis, other, 100, snapshots_file=snap, engine=e))
    rejects(lambda: axes.evaluate(basis, side, 100, snapshots_file=snap, engine=e, guard=0))
    broken = base/"bad"
    broken.write_bytes(snap.read_bytes().splitlines(keepends=True)[0])
    rejects(lambda: axes.evaluate(basis, side, 100, snapshots_file=broken, engine=e))
    cache = axes.resample.prepare(e, tools, base/"cache", snap, side, 100, span=1)
    dest = base/"restart"
    rejects(lambda: axes.evaluate(basis, side, 100, cache_dir=cache.home, out=dest))
    need(not dest.exists(), "partial result published")
    for i in range(cache.count):
        cache.job(i)
    restored = axes.evaluate(basis, side, 100, cache_dir=cache.home, out=dest)
    need(restored["rounded"] == info["rounded"], "different sampled fit")
    for f in ("epoch.bin", "starts.bin"):
        need(sha(run/"rough"/f) == sha(dest/"rough"/f), "changed proposal")
    for k in range(4):
        stage = Pass(dest, tools, k, 1)
        for j in range(stage.tasks):
            stage.job(j)
        if stage.merge()["ready"]:
            break
    need(stage.final()["bad_joins"] == 0, "unresolved join")
    print("PASS imported matrix, dense and restarted comparison, corrections", side, flush=True)
    return stage.dest/"table.bin"


def replay(work, e, tables):
    p = plan.prepare(work/"native", e, plan.Shape(100, 2, unit=4, method="c", batched=True), tables)
    for level, count in enumerate(p.shape.jobs):
        for slot in range(count):
            jobs.run(p, level, slot)
    result = jobs.status(p.home, audit=True, regenerate=True)
    need(result["compiled_decisions"] == 4 and result["years_each_way"] == 2, "wrong proof size")
    print("PASS two years each way with four native decisions and three joins", flush=True)


if __name__ == "__main__":
    q = argparse.ArgumentParser(description=__doc__)
    q.add_argument("--engine", type=Path)
    q.add_argument("--tools", type=Path)
    q.add_argument("--replay", action="store_true")
    args = q.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        small(folder)
        samples()
        if args.engine or args.tools or args.replay:
            need(args.engine and args.tools, "supply --engine and --tools")
            eng = axes.Engine(args.engine, audit=True)
            data = axes.Tools(args.tools)
            files = {side: trial(folder, eng, data, side) for side in "FB"}
            if args.replay:
                replay(folder, eng, files)
