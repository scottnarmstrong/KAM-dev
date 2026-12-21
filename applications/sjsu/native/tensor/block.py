#!/usr/bin/env python3
"""Check or reproduce a 2,500-year two-sided proof with the tight billion-year bounds."""
from __future__ import annotations

import argparse
import hashlib
import math
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import batch
import affine
import generate
from generate import Span
import inputs
import proof
from runtime import Runtime, get, need, sha
import transfer
from compare import propose
import plan

RECORD = HERE / "block"
FRONT = "8f76e64e7034ec25757a1cc23927915fdacc1846d7e0d00e1af3c61e4dffef05"
BASE = "756fca6beb0c5aa69bd8132edb24e7fbd659cf32232b5ad9301e65003c325cab"
BENT = "d70ca4793959e6e898169e735aa95782af73d53b15f8e1407c4bd94a91eef14b"
UNIT = 500
COUNT = 20
F, B = [Span("1000", side, 0, COUNT*UNIT) for side in "FB"]
ROOT = generate.union(F, B)


def tick(side):
    row = inputs.base(side)
    scales = [29]*12 if side == "F" else [27]*3+[23]*9
    return plan.pack([*row[:12], *(x*scales[i%12]//32 for i, x in enumerate(row[12:]))])


def forward():
    rows = (RECORD / "forward.txt").read_text(encoding="ascii").splitlines()
    need(len(rows) == 12 and all(len(r.split()) == 78 for r in rows), "chart shape")
    pin = inputs.Pin(tick("F"), inputs.encode(int(z) for r in rows for z in r.split()))
    need(pin.digest() == FRONT, "changed forward input")
    return pin


def fit(rt, work):
    """Regenerate the prescribed backward chart by composing twenty independent maps."""
    home = work / "backward"
    if not home.exists():
        with tempfile.TemporaryDirectory() as tmp:
            table = Path(tmp) / "base"
            with table.open("xb") as stream:
                row = tick("B")
                stream.write(row)
                for _ in range(COUNT):
                    with tempfile.TemporaryDirectory() as tmp2:
                        last, _ = propose(rt.engine, Path(tmp2), plan.unpack(row), UNIT, 1000)
                    row = plan.pack(last)
                    stream.write(row)
            need(sha(table) == BASE, "changed first-order proposals")
            transfer.prepare(rt, home, "1000", "B", table, span=UNIT, stride=25)
    t = transfer.Transfer(home, audit=True, runtime=rt)
    need((t.count, t.span, t.stride, t.design, t.side) == (COUNT, UNIT, 25, "1000", "B")
         and sha(home / "base.bin") == BASE, "wrong backward plan")
    for j in range(COUNT):
        t.job(j)
        print(f"Response {j+1} of {COUNT}", flush=True)
    data = t.merge()
    need(data["samples"] == 401 and data["output"]["pins.bin"] == BENT,
         "different fitted endpoints")
    print("Matched the backward inputs at all 21 boundaries", flush=True)
    table = [t.pin(j) for j in range(COUNT+1)]
    samples = []
    digest = hashlib.sha256()
    for i, group in enumerate(t.groups(digest)):
        # Each local response acts on the actual prescribed starting pin for that piece.
        initial = affine.start(inputs.decode(table[i].chart))
        for j, local in enumerate(group, start=1):
            values = affine.values(affine.step(local, initial))
            samples.append((inputs.magnitude(values), i*UNIT+j*t.stride))
    peak, where = max(samples)
    need(digest.hexdigest() == data["response"] and len(samples) == 400,
         "unexpected sample maps")
    print(f"Backward chart norm at boundaries {data['peak_norm']:.9f}, "
          f"largest mapped sample {peak / 2**96:.9f} at quarter {where}")
    return table


def replay(rt, work, table, from_scratch=False):
    """The forward check uses computed endpoints. Backward endpoints are prescribed."""
    out = work / "proofs"
    if from_scratch:
        need(not out.exists(), "proofs already exist, use a fresh directory")
    a = proof.series(rt, out, "1000", "F", 0, forward(), COUNT*UNIT, UNIT)

    def visit(i, j):
        s = Span("1000", "B", i*UNIT, j*UNIT)
        if j == i+1:
            batch.leaf(rt, out, s, table[i], target=table[j])
        else:
            cut = (i+j)//2
            batch.join(rt, out, visit(i, cut), visit(cut, j))
        return s

    b = visit(0, COUNT)
    need((a, b) == (F, B), "unexpected length")
    batch.join(rt, out, a, b)
    return batch.audit(rt, out, ROOT)


def pieces():
    """Enumerate the two exact binary join trees, then the two-sided root."""
    def visit(side, i, j):
        s = Span("1000", side, i*UNIT, j*UNIT)
        if i+1 == j:
            yield s, []
            return
        k = (i+j)//2
        yield from visit(side, i, k)
        yield from visit(side, k, j)
        yield s, [Span("1000", side, i*UNIT, k*UNIT), Span("1000", side, k*UNIT, j*UNIT)]

    for side in "FB":
        yield from visit(side, 0, COUNT)
    yield ROOT, [F, B]


def sha256(x):
    return hashlib.sha256(x).hexdigest()


def verify():
    """Inspect saved data only. Recompiling the numerical tests requires replay()."""
    data = get(RECORD / "records.json")
    rows = data["tree"]
    need(len(rows) == 4*COUNT-1, "wrong number of proofs")
    first = forward()
    cpu = dict(first=0, second=0, lean=0, join=0)
    nbytes = 0
    discrepancies = []
    need(set(data["maps"]) == {"first", "second"} and
         all(0 < x < math.inf for x in data["maps"].values()), "map timings")

    def digest(d):
        need(type(d) is str and len(d) == 64 and
             all(c in "0123456789abcdef" for c in d), "bad digest")

    for span, children in pieces():
        row = rows[span.tag]
        digest(row["source"])
        digest(row["report"])
        need(row["children"] == [x.tag for x in children], "unexpected tree")
        keys = ["join"] if children else ["first", "second", "lean"]
        need(set(row["seconds"]) == set(keys), "wrong costs")
        for key in keys:
            v = row["seconds"][key]
            need(type(v) in (float, int) and 0 < v < math.inf, "invalid CPU seconds")
            cpu[key] += v
        need(type(row["olean"]) is int and row["olean"] > 0, "module size")
        nbytes += row["olean"]
        pins = row["pins"]
        if span == ROOT:
            need(pins is None, "two-sided root")
            continue
        need(len(pins) == 2, "wrong endpoints")
        for p in pins:
            digest(p)
        if children:
            x, y = [rows[c.tag]["pins"] for c in children]
            need(x[1] == y[0] and pins == [x[0], y[1]], "nonmatching join")
        else:
            for field in ("computed", "state_frame", "chart"):
                digest(row[field])
            need((pins[1] == row["computed"]) == (span.side == "F"), "wrong endpoint mode")
            if span.side == "B":
                z = row["gap"]
                need(type(z) is int and 0 < z <= 2**52, "prescribed chart discrepancy")
                discrepancies.append(z)
    need(rows[F.tag]["pins"][0] == first.digest(), "different epoch proposal")
    code = (RECORD / "Result.lean.in").read_bytes()
    need(code == generate.root(F, B).encode() and
         sha256(code) == rows[ROOT.tag]["source"], "different theorem")
    log = RECORD / "assumptions.txt"
    need(sha(log) == rows[ROOT.tag]["report"], "different axiom report")
    batch.check_report(log, ROOT, UNIT)
    print("Stored two-sided proof through 10,000 quarters per direction, 40 decisions, 39 joins.")
    print("CPU seconds", {k: round(v, 6) for k, v in cpu.items()})
    print(f"Public proof objects in the test run used {nbytes:,} bytes")
    leaves = cpu["first"]+cpu["second"]+cpu["lean"]
    print(f"Largest proposed chart difference {max(discrepancies):,} units of 2^-96")
    print("Projected CPU hours before joins, first-order checkpoints, retries and audit.")
    print("Years each way     Proof jobs    Separate map generation    Compiled decisions")
    for years in (10**7, 10**8, 10**9, 10**10):
        jobs = 8*years//UNIT
        cost = leaves*jobs/(2*COUNT*3600)
        maps = sum(data["maps"].values())*jobs/(COUNT*3600)
        print(f"{years:>14,}  {cost:>13,.0f}  {maps:>25,.0f}  {jobs:>21,}")
    print("Only the first 2,500 years each way were checked with the tight billion-year bounds.")
    print("These figures assume the same rate per step. Map generation excludes the serial fit.")
    return rows


def match(work, rows):
    """Check the replay against all original sources, proposals and boundary digests."""
    out = work / "proofs"
    for s, children in pieces():
        r = get(out / s.tag / "record.json")
        z = rows[s.tag]
        need(z["pins"] == r["pins"] and z["source"] == r["source"]["Proof.lean"],
             "different endpoints or source at "+s.tag)
        if not children:
            need(r["proposals"]["hash"] == {"proposal.txt": z["state_frame"], "extra": z["chart"]}
                 and r["proposals"]["computed"] == z["computed"], "proposal differs at "+s.tag)
        batch.check_report(out / s.tag / "report.log", s, UNIT)
    print("Matched all 40 pairs of proposals, all endpoints, sources and dependencies.")


def compare(rt, pins, rows):
    """Regenerate every backward proposal and measure its difference from the supplied chart."""
    for i, (x, y) in enumerate(zip(pins, pins[1:])):
        span = Span("1000", "B", i*UNIT, (i+1)*UNIT)
        with tempfile.TemporaryDirectory() as tmp:
            actual, values, _, _ = batch.run_leaf(rt, Path(tmp), span, x, 28, 13, False)
        row = rows[span.tag]
        need(actual.tick == y.tick and actual.digest() == row["computed"] and
             values == {"proposal.txt": row["state_frame"], "extra": row["chart"]},
             "different polynomial proposal")
        d = max(abs(a-b) for a, b in zip(inputs.decode(actual.chart), inputs.decode(y.chart),
                                         strict=True))
        need(d == row["gap"], "different chart discrepancy")
        print(f"Boundary {i+1}  largest discrepancy {d:,} grid units", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="scratch folder for the fit and proofs")
    parser.add_argument("--runtime", type=Path, help="built quadratic runtime")
    parser.add_argument("--compare", action="store_true", help="remeasure backward discrepancies")
    parser.add_argument("--replay", action="store_true", help="also run 40 compiled decisions")
    parser.add_argument("--fresh", action="store_true", help="refuse any saved proof directory")
    opt = parser.parse_args()
    rows = verify()
    if opt.runtime is None and opt.out is None and not opt.replay and not opt.fresh and not opt.compare:
        return
    need(opt.runtime and opt.out, "supply both --runtime and --out")
    need(not opt.fresh or opt.replay, "--fresh requires --replay")
    rt = Runtime(opt.runtime, audit=True)
    work = opt.out.resolve()
    need(not work.is_relative_to(rt.engine.kam), "use scratch outside KAM")
    if opt.fresh:
        need(not (work / "proofs").exists(), "choose fresh proof directory")
    work.mkdir(parents=True, exist_ok=True)
    pins = fit(rt, work)
    for i, (x, y) in enumerate(zip(pins, pins[1:])):
        span = Span("1000", "B", i*UNIT, (i+1)*UNIT)
        need(rows[span.tag]["pins"] == [x.digest(), y.digest()], "different prescribed join")
    if opt.compare:
        compare(rt, pins, rows)
    if opt.replay:
        print("Replay", replay(rt, work, pins, opt.fresh))
        match(work, rows)


if __name__ == "__main__":
    main()
