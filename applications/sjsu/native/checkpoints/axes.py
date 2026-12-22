#!/usr/bin/env python3
"""Compare a supplied dyadic basis with saved pilot samples and optionally start corrections."""
from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import sys
import tempfile
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import coarse
import resample
from tools import HERE, Tools, get, need, pack, sha, signed_seed, unpack
from demo import example
from engine import Engine, put

BATCH = 512
UNIT = 1 << 60
LENGTHS = (10, 100, 1000, 10000)


def load(path):
    """The integers have physical velocity signs in both time directions."""
    with path.open("rb") as f:
        raw = f.read(16385)
    rows = raw.decode("ascii").splitlines()
    need(len(raw) <= 16384 and ((len(rows) == 12 and all(len(r.split()) == 12 for r in rows))
         or (len(rows) == 1 and len(rows[0].split()) == 144)), "expected a 12 by 12 matrix")
    tokens = [v for r in rows for v in r.split()]
    need(all(re.fullmatch(r"[+-]?[0-9]{1,28}", x) for x in tokens), "expected decimal integers")
    values = list(map(int, tokens))
    need(all(abs(x) < (1 << 91) for x in values), "frame outside signed storage")
    # Check rank in integers before converting a potentially ill-conditioned basis to binary64.
    a = [values[i:i+12] for i in range(0, 144, 12)]
    for j in range(12):
        k = next((i for i in range(j, 12) if a[i][j]), None)
        need(k is not None, "singular initial frame")
        a[j], a[k] = a[k], a[j]
        for i in range(j+1, 12):
            z = [a[j][j]*x-a[i][j]*y for x, y in zip(a[i], a[j], strict=True)]
            div = math.gcd(*z) or 1
            a[i] = [v//div for v in z]
    return values, hashlib.sha256(raw).hexdigest()


def epoch(seed, side, axes):
    """Keep the original epoch state, including the backward velocity convention."""
    need(len(seed) == 156 and len(axes) == 144, "bad epoch")
    return pack(seed[:12]+signed_seed([0]*12+[v << 36 for v in axes], side)[12:])


def export(path, side, out):
    seed = unpack(path.read_bytes())
    vals = signed_seed(seed, side)[12:]
    need(all(v % (1 << 36) == 0 for v in vals), "not an exact 60-bit matrix")
    with out.open("x", encoding="ascii") as f:
        for i in range(0, 144, 12):
            print(*(v >> 36 for v in vals[i:i+12]), file=f)


def header(f, side, length):
    tokens = f.readline(128).decode("ascii").split()
    need(len(tokens) == 5 and tokens[:3] == ["SJSU-PILOT", "1", side], "wrong side or format")
    years, span = map(int, tokens[3:])
    need(0 < span <= years <= length*10**6 and years % span == 0, "bad duration")
    return years//span, span


def snapshots(path, seed, side, length, count, span):
    with path.open("rb") as stream:
        need(header(stream, side, length) == (count, span), "pilot changed")
        for i in range(count+1):
            raw = stream.readline(resample.MAX_LINE+1)
            if not i:
                resample.initial(raw, seed, side)
            state, frame = resample.anchor(raw, i*span)
            yield i, (state, frame[:144])
        need(not stream.read(1), "extra pilot samples")


def cached(cache, seed):
    for i in range(cache.count):
        cache.job(i, verify_only=True)
    yield from coarse.rough(cache.tools, cache.parts, cache.side, seed, cache.count*cache.chunk,
                            cache.span, cache.chunk, saved_only=True)


def numpy():
    for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
        os.environ[key] = "1"
    import numpy as np
    return np


def screen(records, seed, axes, side, count, span, scale, starts=None):
    """Only sample the linearized pilot. A pass here confers no proof."""
    np = numpy()
    d = np.array(axes, dtype=float).reshape(12, 12)/float(UNIT)
    diag = [int(i == j) << (96-scale) for i in range(12) for j in range(12)]
    transform = None
    pending = []
    peaks = {"B": (-1., 0), "C": (-1., 0), "inverse_residual": (-1., 0)}
    seen = 0

    def flush():
        x = np.asarray(pending) @ transform
        try:
            inverse = np.linalg.inv(x)
        except np.linalg.LinAlgError as exc:
            raise ValueError("singular mapped sample in batch ending at "+str(seen-1)) from exc
        residual = np.eye(12)-inverse@x
        for key, t in zip(peaks, (x, inverse, residual), strict=True):
            rows = np.max(np.sum(np.abs(t), axis=2), axis=1)
            need(np.isfinite(rows).all(), "non-finite sample")
            j = int(rows.argmax())
            if rows[j] > peaks[key][0]:
                peaks[key] = (float(rows[j]), (seen-len(pending)+j)*span)
        pending.clear()

    for i, (z, raw) in records:
        need(i == seen and i <= count and len(raw) == 144, "out-of-order sample")
        frame = np.array(raw, dtype=float).reshape(12, 12)
        need(np.isfinite(frame).all(), "non-finite frame")
        if not i:
            try:
                transform = np.linalg.solve(frame, d)
            except np.linalg.LinAlgError as exc:
                raise ValueError("singular initial pilot matrix") from exc
        pending.append(frame)
        x = signed_seed(z+[0]*144, side)[:12]
        if not i:
            need(max(abs(a-b) for a, b in zip(x, seed[:12], strict=True)) <= 2**64, "wrong origin")
            x = seed[:12]
        if starts is not None and i < count:
            starts.write(pack(x+diag))
        seen += 1
        if len(pending) == BATCH:
            flush()
    need(seen == count+1, "incomplete sample series")
    if pending:
        flush()
    b, c = peaks["B"][0], peaks["C"][0]
    return dict(years=count*span, samples=seen, B=b, C=c, BC_over_T=b*c/(count*span),
                C_over_T=c/(count*span), inverse_residual=peaks["inverse_residual"][0],
                peak_years={k: t for k, (_, t) in peaks.items()})


def target(report, length):
    """Express prefix measurements in units of the requested design duration."""
    years = length*10**6
    need(0 < report["years"] <= years, "bad sample duration")
    b, c = report["B"], report["C"]
    return dict(years=years, sampled_through=report["years"], C_over_target=c/years,
                BC_over_target=b*c/years)


def scales(report, length, guard):
    """Intervals of uniform rescalings allowed by two sampled norm estimates."""
    b, c = report["B"], report["C"]
    t = length*10**6
    caps = {"linear": (6, (10 if length == 10000 else 11)*t),
            "staged": (3, 999*(t//100))}
    if length != 10000:
        caps["tight"] = (2.5, 999*(t//100))
    if length == 1000:
        caps["reserve"] = (6, 26*t)
    ratios = {}
    for key, (u, v) in caps.items():
        low, high = guard*c/v, u/b
        ratios[key] = dict(frame_cap=u, inverse_cap=v, lower_scale=low, upper_scale=high,
                           current_in_range=low <= 1 <= high, overlap=low <= high)
    return ratios


def evaluate(axes, side, length, *, snapshots_file=None, cache_dir=None, engine=None,
             tools=None, out=None, scale=14, guard=1.0):
    need(length in LENGTHS and side in ("F", "B") and 0 <= scale <= 60, "bad settings")
    need(1 <= guard < 1e6 and math.isfinite(guard), "invalid inverse multiplier")
    need((snapshots_file is None) != (cache_dir is None), "choose one pilot")
    values, digest = load(axes)
    if cache_dir is not None:
        need(engine is None and tools is None, "cache supplies its own engine and tools")
        source = cache_dir.resolve()
        cache = resample.Cache(source, audit=True)
        need((side, length) == (cache.side, cache.spec["length"]), "wrong pilot design")
        engine, tools = cache.engine, cache.tools
        seed = example(engine, side)
        span, count = cache.span, cache.count*cache.chunk
        key = dict(cache=cache.key)
        records = cached(cache, seed)
    else:
        source = snapshots_file.resolve()
        with source.open("rb") as f:
            count, span = header(f, side, length)
        seed = example(engine or SimpleNamespace(app=HERE.parents[1]/"validated"), side)
        key = dict(snapshots=sha(source))
        records = snapshots(source, seed, side, length, count, span)

    def evaluate_stream(stream):
        data = screen(records, seed, values, side, count, span, scale, stream)
        if snapshots_file is not None:
            need(key["snapshots"] == sha(source), "pilot changed during read")
        need(load(axes)[1] == digest, "basis changed during read")
        return dict(side=side, length=length, span=span, inputs=dict(**key, axes=digest),
                    rounded=data, guard=guard, scales=scales(data, length, guard))

    if out is None:
        return evaluate_stream(None)
    need(span >= 1 and 2500 % span == 0, "use a dense table or a completed resampling cache")
    need(engine is not None and tools is not None, "corrections require an engine and tools")
    dest = out.resolve()
    need(not dest.exists() and not out.is_symlink() and not any(dest.is_relative_to(p)
         for p in (source, engine.home, engine.kam, tools.home)), "choose fresh scratch storage")
    spec = dict(side=side, length=length, count=count, span=span, scale=scale,
                engine=engine.key, tools=tools.key, pilot=key, axes=digest,
                source={**resample.sources(), "axes.py": sha(HERE/"axes.py")})
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        pending = Path(tmp)/"pending"
        data = pending/"rough"
        data.mkdir(parents=True)
        put(pending/"settings.json", spec)
        with (data/"starts.bin").open("xb") as f:
            result = evaluate_stream(f)
        (data/"epoch.bin").write_bytes(epoch(seed, side, values))
        put(data/"fit.json", dict(**result, initial=sha(data/"epoch.bin"),
                                 starts=sha(data/"starts.bin"), settings=sha(pending/"settings.json")))
        pending.rename(dest)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    emit = sub.add_parser("export", help="recover a 60-bit basis from a single epoch.bin")
    emit.add_argument("--epoch", type=Path, required=True)
    emit.add_argument("--side", required=True, choices=["F", "B"])
    emit.add_argument("--out", type=Path, required=True)
    scan = sub.add_parser("inspect", help="stream saved pilot samples without integrating")
    scan.add_argument("--axes", type=Path, required=True)
    scan.add_argument("--side", required=True, choices=["F", "B"])
    scan.add_argument("--million-years", type=int, required=True, choices=LENGTHS)
    source = scan.add_mutually_exclusive_group(required=True)
    source.add_argument("--snapshots", type=Path)
    source.add_argument("--cache", type=Path)
    scan.add_argument("--guard", type=float, default=1.,
                      help="multiply the sampled inverse norm by this factor for a sensitivity test")
    scan.add_argument("--out", type=Path, help="optionally prepare a new correction directory")
    scan.add_argument("--engine", type=Path)
    scan.add_argument("--tools", type=Path)
    scan.add_argument("--scale", type=int, default=14, help="derivative scale for corrections")
    opt = parser.parse_args()
    if opt.action == "export":
        export(opt.epoch, opt.side, opt.out)
    else:
        e = Engine(opt.engine, audit=True) if opt.engine else None
        t = Tools(opt.tools) if opt.tools else None
        results = evaluate(opt.axes, opt.side, opt.million_years, snapshots_file=opt.snapshots,
                           cache_dir=opt.cache, engine=e, tools=t, out=opt.out,
                           scale=opt.scale, guard=opt.guard)
        results["target"] = target(results["rounded"], opt.million_years)
        print("Floating-point samples only. No interval or orbit proof.", file=sys.stderr)
        print(json.dumps(results, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
