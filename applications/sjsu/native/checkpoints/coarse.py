#!/usr/bin/env python3
"""Propose rough state histories and a fitted basis. Runs separately for each direction."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tools import HERE, get, need, pack, put, sha, signed_seed, Tools
from demo import example
from engine import Engine


def snap(line, year):
    f = line.split()
    need(len(f) == 2+12+144*2 and f[:2] == ["SNAP", str(year)], "wrong pilot date")
    need(all(len(a) == 32 for a in f[2:14]), "wrong state precision")
    x = [int.from_bytes(bytes.fromhex(a), "big", signed=True) << 64 for a in f[2:14]]
    return x, [float.fromhex(a) for a in f[14:158]]


def restart_line(offset, raw):
    """The pilot wants ordinary velocity signs and 96-bit positions and velocities."""
    need(offset > 0 and len(raw) == 156, "invalid pilot restart")
    state = [(x >> 64).to_bytes(16, "big", signed=True).hex() for x in raw[:12]]
    heads = [float(x) for x in raw[12:]]
    tails = [float(x-int(a)) for x, a in zip(raw[12:], heads, strict=True)]
    need(all(int(a)+int(b) == x for x, a, b in zip(raw[12:], heads, tails, strict=True)),
         "frame outside the two-part pilot precision")
    frame = [(a * 2.0**-96).hex() for a in heads + tails]
    return " ".join(["SNAP", str(offset), *state, *frame]) + "\n"


def epoch_input(epoch, side):
    raw = signed_seed(epoch, side)[12:]
    need(all(x % (1 << 36) == 0 for x in raw), "pilot expects 60-bit initial frame")
    return " ".join(str(a >> 36) for a in raw)+"\n"


def rough(tools, directory, side, epoch, count, span, chunk, offset=0, *, saved_only=False,
          raw_lines=False):
    """Emit the sample at each block start and one at the end. Preserve rounding carries."""
    sign = 1 if side == "F" else -1
    last = None
    with tempfile.TemporaryDirectory(dir=directory) as tmp:
        base = Path(tmp)
        restart = base/"start"
        raw = signed_seed(epoch, side)
        if offset:
            restart.write_text(restart_line(offset, raw), encoding="ascii")
        else:
            restart.write_text(epoch_input(epoch, side), encoding="ascii")
        for i in range(0, count, chunk):
            n = min(chunk, count-i)
            d = directory/f"from-{i:06d}"
            key = dict(first=i, count=n, side=side, span=span, initial=sha(restart), tools=tools.key)
            if not d.exists():
                need(not saved_only, "missing pilot job " + str(i//chunk))
                stage = base/"new"
                stage.mkdir()
                cmd = [tools.pilot, str(sign), str(offset+i*span), str(n*span), str(span), restart]
                with (stage/"samples").open("xb") as out:
                    subprocess.run(cmd, check=True, stdout=out)
                put(stage/"record.json", dict(**key, sha=sha(stage/"samples")))
                stage.rename(d)
            f = d/"samples"
            need(get(d/"record.json") == dict(**key, sha=sha(f)), "different pilot segment")
            lines = f.read_text(encoding="ascii").splitlines()
            start = offset+i*span
            end = start+n*span
            header = lines[0].split()
            need(len(lines) == n+3 and header[:5] == ["PILOT", str(sign), str(start),
                 str(end), str(span)] and header[-2:] == ["4", "1"], "wrong pilot interval")
            need(lines[-1].split()[:2] == ["END", str(end)], "wrong terminal time")
            need(last is None or last == lines[1], "pilot continuation mismatch")
            for j in range(1 if i else 0, n+1):
                line = lines[1+j]
                parsed = snap(line, start+j*span)
                yield i+j, line if raw_lines else parsed
            last = lines[-2]
            restart.write_text(last+"\n", encoding="ascii")


def fit(e, tools, root, side, length, count, span=2500, chunk=400, cycles=4,
        spacing=3, sample_limit=16000, inverse_ratio=8.0, scale=14, *, saved=None):
    for env in ["OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"]:
        os.environ[env] = "1"
    import balance
    import numpy as np
    need(length in (10, 100, 1000, 10000) and side in ("F", "B"), "bad plan")
    need(span >= 1 and 2500 % span == 0 and 1 <= count and count*span <= length*1000000,
         "invalid duration or sample spacing")
    need(chunk > 0 and cycles >= 0 and spacing > 0 and sample_limit > 1, "bad sampling options")
    need(0 < inverse_ratio and np.isfinite(inverse_ratio) and 0 <= scale <= 60, "bad scaling")
    root = root.resolve()
    need(not root.is_relative_to(e.kam) and not root.is_relative_to(e.home), "use scratch storage")
    seed = example(e, side)
    source = {f: sha(HERE/f) for f in ("tools.py", "balance.py", "coarse.py")}
    spec = dict(side=side, length=length, count=count, span=span, chunk=chunk, cycles=cycles,
                spacing=spacing, limit=sample_limit, ratio=inverse_ratio, scale=scale,
                engine=e.key, tools=tools.key, source=source)
    if saved is not None:
        spec["pilot_restart"] = saved.key
    if root.exists():
        need(get(root/"settings.json") == spec, "changed pilot settings")
    else:
        root.mkdir(parents=True)
        put(root/"settings.json", spec)
    samples = root/"coarse" if saved is None else saved.parts
    if saved is None:
        samples.mkdir(exist_ok=True)
    dates = sorted(set(range(0, count, max(1, (count+sample_limit-2)//(sample_limit-1)))) | {count})
    chosen = set(dates)
    frames = np.empty((len(dates), 12, 12), dtype=np.float64)
    diag = [int(i == j) << (96-scale) for i in range(12) for j in range(12)]
    j = 0
    with tempfile.TemporaryDirectory(dir=root) as tmp:
        stage = Path(tmp)/"rough"
        stage.mkdir()
        with (stage/"starts.bin").open("xb") as f:
            records = rough(tools, samples, side, seed, count, span, chunk, saved_only=saved is not None)
            for i, (z, frame) in records:
                if i in chosen:
                    need(i == dates[j], "wrong sample order")
                    frames[j] = np.asarray(frame).reshape(12, 12)
                    j += 1
                x = signed_seed(z+[0]*144, side)[:12]
                if not i:
                    need(max(abs(a-b) for a, b in zip(x, seed[:12])) <= 2**64, "wrong origin")
                    x = seed[:12]
                if i < count:
                    f.write(pack(x+diag))
        need(j == len(dates) and np.isfinite(frames).all(), "incomplete frame sample")
        years = count*span
        stride = spacing if len(frames) >= 3*spacing else 1
        axes, info = balance.fit(frames, years, inverse_ratio*years, cycles, stride)
        new_frame = [int(v) << 36 for v in axes.flat]
        initial = seed[:12]+signed_seed([0]*12+new_frame, side)[12:]
        (stage/"epoch.bin").write_bytes(pack(initial))
        info.update(times=[i*span for i in dates], initial=sha(stage/"epoch.bin"),
                    starts=sha(stage/"starts.bin"), settings=sha(root/"settings.json"))
        put(stage/"fit.json", info)
        if (root/"rough").exists():
            for f in stage.iterdir():
                need(sha(f) == sha(root/"rough"/f.name), "changed fit " + f.name)
        else:
            stage.rename(root/"rough")
    return info["rounded"]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--engine", type=Path, required=True)
    p.add_argument("--tools", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--side", required=True, choices=["F", "B"])
    p.add_argument("--million-years", type=int, required=True, choices=[10, 100, 1000, 10000])
    p.add_argument("--pieces", type=int, required=True)
    p.add_argument("--span", type=int, default=2500, help="years per piece, normally 2500")
    p.add_argument("--chunk", type=int, default=400, help="pieces between saved pilot restarts")
    p.add_argument("--cycles", type=int, default=4)
    p.add_argument("--spacing", type=int, default=3)
    p.add_argument("--sample-limit", type=int, default=16000)
    p.add_argument("--inverse-ratio", type=float, default=8)
    p.add_argument("--scale", type=int, default=14)
    a = p.parse_args()
    print("Sampled fit only", fit(Engine(a.engine, audit=True), Tools(a.tools), a.out, a.side,
                                  a.million_years, a.pieces, a.span, a.chunk, a.cycles,
                                  a.spacing, a.sample_limit, a.inverse_ratio, a.scale))
