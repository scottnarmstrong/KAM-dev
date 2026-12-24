#!/usr/bin/env python3
"""Run one correction pass of native/checkpoints/shooting.py on any number of whole nodes.

The generated Slurm arrays need one queue slot per task. Sites that allow few jobs and
whole nodes need the opposite: a few large jobs, each with many processes. Here every node
runs `work`, which takes the next unclaimed batch until none is left or its time is up. Jobs
can start late, stop early or overlap. The batches are the ones of shooting.py, computed and
checked by its own code, so its merge accepts them.

  work    compute batches of the pass on --jobs processors, for each --out in turn
  report  join gaps and the distance between the pilot's states and the corrected ones, by tenth
"""
from __future__ import annotations

import argparse
import os
import sys
import threading
import time
from pathlib import Path


def setup(native):
    sys.path.insert(0, str(native/"checkpoints"))
    import shooting
    from tools import Tools
    return shooting, Tools


class Queue:
    """Claims are files. A claim older than `stale` seconds without a result can be retaken."""

    def __init__(self, step, rank, ranks, stale):
        self.step, self.stale = step, stale
        self.claims = step.home/f"claims-{step.i}"
        self.claims.mkdir(exist_ok=True)
        done = self.done()
        first = rank*step.tasks//ranks
        self.todo = [s for k in range(step.tasks)
                     if (s := (first+k) % step.tasks) not in done]
        self.todo.reverse()
        self.lock = threading.Lock()

    def done(self):
        if not self.step.path.exists():
            return set()
        return {int(e.name[6:]) for e in os.scandir(self.step.path) if e.name.startswith("batch-")}

    def claim(self, slot):
        f = self.claims/str(slot)
        try:
            os.close(os.open(f, os.O_CREAT | os.O_EXCL | os.O_WRONLY))
            return True
        except FileExistsError:
            pass
        try:
            if time.time()-f.stat().st_mtime < self.stale:
                return False
        except FileNotFoundError:
            return False
        os.utime(f)
        return True

    def next(self):
        while True:
            with self.lock:
                if not self.todo:
                    return None
                slot = self.todo.pop()
            if not (self.step.path/f"batch-{slot:06d}").exists() and self.claim(slot):
                return slot


def work(step, a, deadline):
    if step.ready():
        print(step.home.name, "table already available", flush=True)
        return
    step.verify_inputs()
    queue = Queue(step, a.rank, a.ranks, 60*a.stale)
    print(f"{step.home.name} pass {step.i}: {len(queue.todo)} of {step.tasks} batches left",
          flush=True)
    times, errors, lock = [], [], threading.Lock()

    def loop():
        slowest = 0.0
        while not errors and time.time()+1.3*slowest < deadline:
            slot = queue.next()
            if slot is None:
                return
            t = time.time()
            try:
                step.piece(slot, True)
            except Exception as exc:  # report the batch, let the others finish
                with lock:
                    errors.append(f"batch {slot}: {exc!r}")
                return
            slowest = max(slowest, time.time()-t)
            with lock:
                times.append(time.time()-t)

    t = time.time()
    pool = [threading.Thread(target=loop) for _ in range(a.jobs)]
    for p in pool:
        p.start()
    for p in pool:
        p.join()
    n = len(times)
    if n:
        print(f"{step.home.name} pass {step.i} on {os.uname().nodename}: {n} batches in "
              f"{time.time()-t:.0f} s, {sum(times)/n/step.group:.2f} s per piece", flush=True)
    if errors:
        raise SystemExit("\n".join(errors))


def report(step):
    from tools import ROW, gaps, limits, unpack
    worst, last = [[0]*10 for _ in range(2)], None
    for k, (x, y) in enumerate(step.records()):
        if last is not None:
            for w, g in zip(worst, gaps(last, x)):
                w[10*k//step.count] = max(w[10*k//step.count], g)
        last = y
    for name, w, lim in zip(("state", "frame"), worst, limits(step.length)):
        print(f"{step.home.name} pass {step.i}, largest {name} gap at a join over its limit, by tenth:",
              " ".join(f"{v/lim:.1e}" for v in w), flush=True)
    old, new = step.home/"rough/starts.bin", step.path/"result/starts.bin"
    if not new.exists():
        print("no corrected table for this pass")
        return
    peak = [[0]*10 for _ in range(2)]
    with old.open("rb") as f, new.open("rb") as g:
        for k in range(step.count):
            x, y = unpack(f.read(ROW)), unpack(g.read(ROW))
            d = [abs(u-v) for u, v in zip(x[:12], y[:12])]
            t = 10*k//step.count
            peak[0][t] = max(peak[0][t], *d[:6])
            peak[1][t] = max(peak[1][t], *d[6:])
    for name, p in zip(("position, AU", "velocity, AU/yr"), peak):
        print(f"{step.home.name} pass {step.i}, corrected minus pilot, {name}, by tenth:",
              " ".join(f"{v/2**160:.2e}" for v in p))


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    p.add_argument("action", choices=["work", "report"])
    p.add_argument("--native", type=Path, required=True)
    p.add_argument("--tools", type=Path, required=True)
    p.add_argument("--out", type=Path, action="append", required=True)
    p.add_argument("--pass", dest="iteration", type=int, required=True)
    p.add_argument("--group", type=int, required=True, help="pieces per batch, fixed across passes")
    p.add_argument("--jobs", type=int, default=os.cpu_count())
    p.add_argument("--rank", type=int, default=0, help="spreads the starting points")
    p.add_argument("--ranks", type=int, default=1)
    p.add_argument("--minutes", type=float, default=1e9, help="take no batch that would end later")
    p.add_argument("--stale", type=float, default=60, help="minutes until a claim can be retaken")
    a = p.parse_args()
    deadline = time.time()+60*a.minutes
    shooting, Tools = setup(a.native.resolve())
    tools = Tools(a.tools)
    for out in a.out:
        step = shooting.Pass(out, tools, a.iteration, a.group)
        if a.action == "work":
            work(step, a, deadline)
        else:
            report(step)


if __name__ == "__main__":
    main()
