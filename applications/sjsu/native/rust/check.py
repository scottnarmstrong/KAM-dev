#!/usr/bin/env python3
"""Compare Rust and GMP on signed, saved inputs. No proof computation."""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import proposal
from engine import environment, get, need, put, sha, timed

BASE = HERE.parent
CASES = BASE / "bench/cases.json"
METHODS = ("gmp", "rust")


def sources():
    files = [*proposal.sources(True), "c/emit.c", "checkpoints/march.c", "rust/test.c",
             "rust/check.py", "bench/cases.json"]
    return {f: sha(BASE / f) for f in files}


def build(dest, with_rust):
    dest.mkdir()
    for name in ("emit", "march"):
        commands = proposal.commands(dest, name, with_rust)
        for cmd in commands:
            subprocess.run(cmd, check=True, cwd=BASE)
    if with_rust:
        # Keep the actual compiler and library flags. Link the test instead of march.
        link = commands[-1].copy()
        link[link.index("rust/bridge.c")] = "rust/test.c"
        link.remove(str(dest / "march.o"))
        link[link.index("-o") + 1] = str(dest / "test")
        subprocess.run(link, check=True, cwd=BASE)
        subprocess.run([dest / "test"], check=True)


def trial(dest, case, n, retry):
    data = (" ".join(map(str, case["start"])) + "\n").encode()
    args = [str(n), str(int(case["length"] != 10)), str(int(retry))]
    kwargs = dict(cwd=dest, env=environment(), capture_output=True, input=data, timeout=30, check=True)
    p, clock = timed([dest / "emit", *args], **kwargs)
    need(len(list(map(int, p.stderr.split()))) == 156, "bad endpoint")
    out = p.stdout
    i = 0
    for _ in range(n):
        a, b = out[i]-33, out[i+1]-33
        need(0 < b <= a <= 79 and b <= 47, "unexpected degree")
        i += 2 + 30*(18*a+24) + 20*(90*b+288)
    need(i == len(out), "wrong proposal size")
    return p, clock["cpu"]


def run(home, n, repeats):
    src = sources()
    for method in METHODS:
        build(home / method, method == "rust")
    rows = []
    for i, case in enumerate(get(CASES)):
        for retry in (False, True):
            ticks, loops = (4, 1) if retry else (n, repeats)
            attempts = []
            for j in range(loops):
                order = METHODS[::1 if (i+j) % 2 == 0 else -1]
                pair = {k: trial(home / k, case, ticks, retry) for k in order}
                ref = pair["gmp"][0]
                out = pair["rust"][0]
                need(out.stdout == ref.stdout and out.stderr == ref.stderr, "different proposals")
                digest = hashlib.sha256(out.stdout).hexdigest()
                endpoint = hashlib.sha256(out.stderr).hexdigest()
                if not j:
                    value = digest, endpoint
                    for k in METHODS:
                        cmd = [home / k / "march", *ref.args[1:]]
                        start = (" ".join(map(str, case["start"])) + "\n").encode()
                        end = subprocess.check_output(cmd, input=start, timeout=30)
                        need(end == ref.stderr, "different restart endpoint")
                need((digest, endpoint) == value, "nondeterministic output")
                attempts.append(dict(first=order[0], **{k: pair[k][1] for k in METHODS}))
            rows.append(dict(length=case["length"], year=case["year"], retry=retry, attempts=attempts,
                             witness=digest, endpoint=endpoint, size=len(out.stdout)))
    need(src == sources(), "changed sources")
    return dict(sources=src, steps=n, repeats=repeats, rows=rows)


def check(record):
    need(record["sources"] == sources(), "changed sources")
    n, loops = record["steps"], record["repeats"]
    need(1 <= n <= 256 and 1 <= loops <= 6, "only short trials")
    cases = get(CASES)
    rows = record["rows"]
    need(len(cases) == 8 and len(rows) == 2*len(cases), "number of cases")
    for t, row in enumerate(rows):
        i, retry = divmod(t, 2)
        case = cases[i]
        need(row["retry"] is bool(retry) and row["length"] == case["length"]
             and row["year"] == case["year"], "different case")
        for field in ("witness", "endpoint"):
            need(len(row[field]) == 64 and len(bytes.fromhex(row[field])) == 32, "bad digest")
        need(len(row["attempts"]) == (1 if retry else loops), "different count")
        need(0 < row["size"] <= (4 if retry else n)*135000, "unexpected length")
        for j, v in enumerate(row["attempts"]):
            need(v["first"] == METHODS[(i+j) % 2], "measurement order")
            need(all(0 < v[k] < float("inf") for k in METHODS), "bad timing")
    for length in (10, 100):
        subset = [r for r in rows if r["length"] == length and not r["retry"]]
        need(len(subset) == 4, "unbalanced groups")
        total = sum(r["size"] for r in subset)*loops
        a, b = [sum(v[k] for r in subset for v in r["attempts"]) for k in METHODS]
        print(f"{length} million-year settings, {len(subset)*n} distinct steps x {loops} passes, "
              f"{total} bytes. Proposal CPU s {a:.4f} to {b:.4f}, saving {1-b/a:.2%}.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, help="run a fresh trial and save the comparison here")
    p.add_argument("--steps", type=int, default=128, choices=[4, 16, 64, 128, 256])
    p.add_argument("--repeats", type=int, default=4, choices=[1, 2, 4, 6])
    opt = p.parse_args()
    if not opt.out:
        return check(get(HERE / "results.json"))
    need(not opt.out.exists(), "choose a new output file")
    with tempfile.TemporaryDirectory() as temp:
        data = run(Path(temp).resolve(), opt.steps, opt.repeats)
    check(data)
    put(opt.out, data)


if __name__ == "__main__":
    main()
