#!/usr/bin/env python3
"""Turn the sparse records of a finished Taylor pilot into a correction directory.

The correction passes (native/checkpoints/shooting.py) need a proposed state at the
start of every 2,500-year piece and an initial frame. The states do not depend on the
frame that the pilot carried. So a finished run of the pilot from any basis can supply
them: this program restarts the pilot at each saved record, with the identity as its
frame, and keeps the states in between. The state at the end of each stretch must
reproduce the next saved record exactly.

  states  pack the states of a pilot run (chunk-*.txt) into one binary file
  fill    compute the states every --span years, on --jobs processors
  table   write the correction directory for shooting.py and arrays.py
  restart write a new correction directory from the states that a pass has corrected.
          shooting.py keeps the derivatives of its pass 0. Each pass then gains a factor
          that worsens like the fourth power of the duration. Pass 0 of the new directory
          costs the same as the next pass of the old one and renews the derivatives.

Everything here is a proposal. Only the Lean replay can prove a bound.
"""
from __future__ import annotations

import argparse
import hashlib
import os
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from types import SimpleNamespace

STATE = 192  # 12 signed big-endian 128-bit words: q, then Sun-relative v, scale 2^-96


def need(ok, what):
    if not ok:
        raise ValueError(what)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def snap(line):
    p = line.split(None, 14)
    need(p[0] == "SNAP" and all(len(w) == 32 for w in p[2:14]), "bad pilot record")
    return int(p[1]), bytes.fromhex("".join(p[2:14]))


def states(folder, out):
    rows = {}
    for f in sorted(folder.glob("chunk-*.txt")):
        with f.open() as src:
            for line in src:
                if line.startswith("SNAP "):
                    year, x = snap(line)
                    need(rows.setdefault(year, x) == x, f"two records for year {year}")
    years = sorted(rows)
    gap = years[1]
    need(years == list(range(0, years[-1]+1, gap)), "missing records")
    raw = b"".join(rows[y] for y in years)
    out.write_bytes(raw)
    print(f"{len(years)} records every {gap} years, sha256 {sha(raw)}")


def stretch(pilot, side, x, y, year, gap, span):
    """States at year, year+span, ... below year+gap. Check both ends."""
    one = [int(i == j) for i in range(12) for j in range(12)]
    if year:
        words = [x[i:i+16].hex() for i in range(0, STATE, 16)]
        start = " ".join(["SNAP", str(year), *words, *(float(v).hex() for v in one+[0]*144)])
    else:  # the pilot has the epoch built in and reads a frame scaled by 2^60
        start = " ".join(str(v << 60) for v in one)
    with tempfile.NamedTemporaryFile("w", suffix=".start") as f:
        f.write(start+"\n")
        f.flush()
        text = subprocess.run([pilot, "1" if side == "F" else "-1", str(year), str(gap),
                               str(span), f.name], check=True, capture_output=True, text=True).stdout
    rows = [snap(line) for line in text.splitlines() if line.startswith("SNAP ")]
    need([r[0] for r in rows] == list(range(year, year+gap+1, span)), "wrong pilot dates")
    need(rows[0][1] == x, f"wrong start at year {year}")
    need(rows[-1][1] == y, f"the restart from year {year} does not reproduce the next record")
    return b"".join(r[1] for r in rows[:-1])


def fill(pilot, side, source, out, gap, span, years, jobs):
    raw = source.read_bytes()
    n = years//gap
    need(years % gap == gap % span == 0 and len(raw) % STATE == 0 and
         (n+1)*STATE <= len(raw), "bad dates")
    size = gap//span*STATE
    part = out.with_name(out.name+".part")
    done = out.with_name(out.name+".done")   # one byte per finished stretch, for restarts
    if not part.exists():
        with part.open("wb") as f:
            f.truncate(n*size)
        done.write_bytes(bytes(n))
    flags = done.read_bytes()
    need(part.stat().st_size == n*size and len(flags) == n, "different unfinished run")
    todo = [i for i in range(n) if not flags[i]]
    fp, fd = os.open(part, os.O_RDWR), os.open(done, os.O_RDWR)

    def work(i):
        x, y = (raw[k*STATE:(k+1)*STATE] for k in (i, i+1))
        data = stretch(pilot, side, x, y, i*gap, gap, span)
        need(os.pwrite(fp, data, i*size) == size, "short write")
        os.pwrite(fd, b"\1", i)

    with ThreadPoolExecutor(jobs) as pool:
        for k, _ in enumerate(pool.map(work, todo), 1):
            if k % 1000 == 0 or k == len(todo):
                print(f"{k} of {len(todo)} stretches", flush=True)
    os.fsync(fp)
    os.close(fp)
    os.close(fd)
    need(done.read_bytes() == b"\1"*n, "unfinished stretches")
    part.rename(out)
    done.unlink()
    print(f"{n*gap//span} states every {span} years, sha256 {sha(out.read_bytes())}")


def table(native, engine, tools, side, length, source, axes, span, years, scale, out):
    sys.path.insert(0, str(native/"checkpoints"))
    import axes as basis
    from demo import example
    from engine import Engine
    from tools import Tools, pack, put, signed_seed
    from tools import sha as file_sha
    t = Tools(tools)
    if engine is None:  # enough to test the corrections, not to prepare a proof
        e = SimpleNamespace(app=native.parent/"validated", kam=native.parents[2], home=t.home, key=None)
    else:
        e = Engine(engine, audit=True)
    need(length in (10, 100, 1000, 10000) and side in ("F", "B") and 2500 % span == 0 and
         0 < years <= length*10**6 and years % span == 0, "bad plan")
    count = years//span
    need(source.stat().st_size >= count*STATE, "the states do not reach the end")
    values, digest = basis.load(axes)
    seed = example(e, side)
    diag = [int(i == j) << (96-scale) for i in range(12) for j in range(12)]
    out = out.resolve()
    need(not out.exists() and not any(out.is_relative_to(p) for p in (e.kam, e.home, t.home)),
         "choose a new directory in scratch storage")
    out.parent.mkdir(parents=True, exist_ok=True)
    used = hashlib.sha256()
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        stage = Path(tmp)/"stage"
        (stage/"rough").mkdir(parents=True)
        with source.open("rb") as src, (stage/"rough/starts.bin").open("xb") as f:
            for i in range(count):
                raw = src.read(STATE)
                used.update(raw)
                z = [int.from_bytes(raw[k:k+16], "big", signed=True) << 64
                     for k in range(0, STATE, 16)]
                x = signed_seed(z+[0]*144, side)[:12]
                if not i:
                    need(max(abs(a-b) for a, b in zip(x, seed[:12])) <= 2**64, "wrong origin")
                    x = seed[:12]
                f.write(pack(x+diag))
        (stage/"rough/epoch.bin").write_bytes(basis.epoch(seed, side, values))
        put(stage/"settings.json", dict(
            side=side, length=length, count=count, span=span, scale=scale, engine=e.key,
            tools=t.key, axes=digest, pilot=dict(states=used.hexdigest()),
            source={"starts.py": file_sha(Path(__file__))}))
        put(stage/"rough/fit.json", dict(
            side=side, length=length, inputs=dict(axes=digest, states=used.hexdigest()),
            initial=file_sha(stage/"rough/epoch.bin"), starts=file_sha(stage/"rough/starts.bin"),
            settings=file_sha(stage/"settings.json")))
        stage.rename(out)
    print(f"{count} pieces of {span} years, side {side}, in {out}")


def restart(native, tools, old, iteration, out):
    sys.path.insert(0, str(native/"checkpoints"))
    from tools import ROW, Tools, get, pack, put, unpack
    from tools import sha as file_sha
    t = Tools(tools)
    old, out = old.resolve(), out.resolve()
    spec, fit = get(old/"settings.json"), get(old/"rough/fit.json")
    source = old/f"pass-{iteration}/result/starts.bin"
    done = get(source.parent/"comparison.json")
    need(spec["tools"] == t.key and fit["settings"] == file_sha(old/"settings.json") and
         done["iteration"] == iteration and done["pieces"] == spec["count"] and
         done["next"] == file_sha(source), "changed correction directory")
    epoch = (old/"rough/epoch.bin").read_bytes()
    need(file_sha(old/"rough/epoch.bin") == fit["initial"], "changed epoch")
    need(not out.exists() and not out.is_relative_to(old), "choose a new directory")
    diag = [int(i == j) << (96-spec["scale"]) for i in range(12) for j in range(12)]
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        stage = Path(tmp)/"stage"
        (stage/"rough").mkdir(parents=True)
        with source.open("rb") as src, (stage/"rough/starts.bin").open("xb") as f:
            for i in range(spec["count"]):
                raw = src.read(ROW)
                need(i or raw == epoch, "wrong initial checkpoint")
                f.write(pack(unpack(raw)[:12]+diag))
            need(not src.read(1), "too many rows")
        (stage/"rough/epoch.bin").write_bytes(epoch)
        states = dict(key=done["key"], iteration=iteration, starts=done["next"])
        put(stage/"settings.json", dict(spec, pilot=dict(restart=states),
                                        source={"starts.py": file_sha(Path(__file__))}))
        put(stage/"rough/fit.json", dict(
            fit, inputs=dict(fit["inputs"], states=done["next"]),
            starts=file_sha(stage/"rough/starts.bin"), settings=file_sha(stage/"settings.json")))
        stage.rename(out)
    print(f"{spec['count']} pieces from pass {iteration} of {old.name}, in {out}")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    sub = p.add_subparsers(dest="action", required=True)
    q = sub.add_parser("states")
    q.add_argument("--run", type=Path, required=True, help="folder with chunk-*.txt")
    q.add_argument("--out", type=Path, required=True)
    q = sub.add_parser("fill")
    q.add_argument("--pilot", type=Path, required=True)
    q.add_argument("--states", type=Path, required=True)
    q.add_argument("--gap", type=int, default=50000, help="years between the saved records")
    q.add_argument("--jobs", type=int, default=os.cpu_count())
    r = sub.add_parser("table")
    r.add_argument("--native", type=Path, required=True)
    r.add_argument("--engine", type=Path, help="proof engine, recorded in the settings if given")
    r.add_argument("--tools", type=Path, required=True)
    r.add_argument("--million-years", type=int, required=True, help="design duration")
    r.add_argument("--states", type=Path, required=True, help="output of fill")
    r.add_argument("--axes", type=Path, required=True, help="initial basis, axes_*.txt")
    r.add_argument("--scale", type=int, default=14)
    c = sub.add_parser("restart")
    c.add_argument("--native", type=Path, required=True)
    c.add_argument("--tools", type=Path, required=True)
    c.add_argument("--from", dest="old", type=Path, required=True, help="correction directory")
    c.add_argument("--pass", dest="iteration", type=int, required=True)
    c.add_argument("--out", type=Path, required=True)
    for s in (q, r):
        s.add_argument("--side", choices=["F", "B"], required=True)
        s.add_argument("--span", type=int, default=2500)
        s.add_argument("--years", type=int, default=10**9)
        s.add_argument("--out", type=Path, required=True)
    a = p.parse_args()
    if a.action == "states":
        states(a.run, a.out)
    elif a.action == "fill":
        fill(a.pilot.resolve(), a.side, a.states, a.out, a.gap, a.span, a.years, a.jobs)
    elif a.action == "restart":
        restart(a.native.resolve(), a.tools, a.old, a.iteration, a.out)
    else:
        table(a.native.resolve(), a.engine, a.tools, a.side, a.million_years, a.states, a.axes,
              a.span, a.years, a.scale, a.out)


if __name__ == "__main__":
    main()
