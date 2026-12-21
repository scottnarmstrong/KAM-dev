"""Time two methods ending in precisely the same path proposition."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import render
from engine import Engine, get, put, sha, need, stamp, timed


def propose(e, work, start, n, length, retry=False):
    need(e.emit is not None, "build with C support")
    with (work / "proposal.txt").open("wb") as stream:
        r, timing = timed([e.emit, str(n), str(int(length != 10)), str(int(retry))],
                          cwd=work, env=e.env, input=" ".join(map(str, start)) + "\n",
                          text=True, stdout=stream, stderr=-1)
    need(r.returncode == 0, "C proposal failed")
    out = list(map(int, r.stderr.split()))
    need(len(out) == 156, "missing proposal endpoint")
    return out, timing


def case(e, record, n, first):
    x = record["start"]
    length = record["length"]
    k = record["year"] * 4
    side = record["side"]
    saved = dict(plan=length, start_year=record["year"], side=side,
                 first=first, ticks=n, sources={}, timing={})
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        y, t = propose(e, folder, x, n, length)
        saved["timing"]["emit"] = t
        saved["target"] = stamp(y)
        witness = folder / "proposal.txt"
        saved["bytes"] = witness.stat().st_size
        saved["witness"] = sha(witness)
        claim = None
        for method in (["direct", "c"] if first == "direct" else ["c", "direct"]):
            with tempfile.TemporaryDirectory(dir=folder) as temp:
                work = Path(temp)
                if method == "c":
                    os.link(witness, work / witness.name)
                tag, code = render.leaf(length, side, k, k+n, x, y, method)
                src = work / Path(*tag.split(".")).with_suffix(".lean")
                src.parent.mkdir(exist_ok=True)
                this = code.split("theorem valid : ")[1].split(" :=")[0]
                if claim is None:
                    claim = this
                need(claim == this, "different conclusion")
                src.write_text(code)
                log, t = e.compile(work, tag, {}, True)
                render.check(log, tag, [tag])
                saved["sources"][method] = sha(src)
                saved["timing"][method] = t
                need(saved.get("report", log) == log, "different assumptions")
                saved["report"] = log
        saved["claim"] = claim
        return saved


def summarize(rows):
    results = {}
    for plan in [*sorted(set(r["plan"] for r in rows)), "all"]:
        subset = [r for r in rows if plan == "all" or r["plan"] == plan]
        ticks = sum(r["ticks"] for r in subset)
        def total(name):
            return sum(r["timing"][name]["cpu"] for r in subset)
        a, b = total("direct"), total("c") + total("emit")
        results[str(plan)] = dict(cpu_direct=a, cpu_with_generator=b, ticks=ticks, factor=a/b,
                                   saved=1-b/a, bytes=sum(r["bytes"] for r in subset))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--engine", type=Path, required=True)
    parser.add_argument("--cases", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--steps", type=int, default=8)
    parser.add_argument("--rounds", type=int, default=1)
    a = parser.parse_args()
    need(1 <= a.steps <= 512 and a.rounds >= 1, "short test bounds")
    e = Engine(a.engine, audit=True)
    cases = get(a.cases)
    need(not a.out.exists(), "choose fresh result")
    samples = []
    for rep in range(a.rounds):
        for i, record in enumerate(cases):
            row = case(e, record, a.steps, "c" if (rep + i) % 2 else "direct")
            print(row["plan"], row["start_year"], row["timing"], flush=True)
            samples.append(row)
    summary = summarize(samples)
    print(summary)
    put(a.out, dict(engine=e.key, cases=sha(a.cases), program=sha(Path(__file__)),
                    external_generator=e.proposer,
                    renderer=sha(Path(render.__file__)), rounds=a.rounds,
                    measurements=samples, summary=summary))


if __name__ == "__main__":
    main()
