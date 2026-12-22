#!/usr/bin/env python3
"""Check arbitrary tree shapes, transfer arithmetic and an optional proof through a Slurm stub."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
from types import SimpleNamespace

sys.path.insert(0, str(Path(__file__).resolve().parent))
import parallel
import plan
import affine
import cluster
import inputs
from generate import DESIGNS, union
from runtime import need


def rejected(fn, message=""):
    try:
        fn()
    except ValueError as exc:
        need(message in str(exc), "unexpected error " + str(exc)[:280])
        return
    raise AssertionError("invalid input accepted")


def branches():
    for k in range(1, 39):
        t = cluster.Tree("1000", k, 4, 2)
        reached = {t.interval(s, j, j+1).tag for s in "FB" for j in range(k)}
        for stage in range(3, len(t.jobs)):
            added = set()
            for job in reversed(range(t.jobs[stage])):
                a, b = t.parents(stage, job)
                need(a.tag in reached and b.tag in reached, "missing or repeated input")
                reached.remove(a.tag)
                reached.remove(b.tag)
                added.add(union(a, b).tag)
            reached.update(added)
        need(reached == {t.root.tag}, "tree misses an interval")
    for design, (_, _, _, _, stop) in DESIGNS.items():
        t = cluster.Tree(design, stop//10000, 10000, 500)
        spec = t.describe()
        need(spec["native_decisions"] == 2*stop//500 and t.jobs[-1] == 1, "wrong horizon")
        need(sum(t.jobs[3:]) == 2*t.count-1, "wrong number of merges")
        rejected(lambda: cluster.Tree(design, t.count+1, 10000, 500))
        demo = SimpleNamespace(tree=t, home=Path("/example ' $HOME"), key="a"*64)
        cmd = parallel.script(demo, 4096, 32)
        subprocess.run(["bash", "-n"], input=cmd, text=True, check=True)
        for line in cmd.splitlines():
            if line.startswith("srun"):
                argv = shlex.split(line)
                need(argv[argv.index("--out")+1] == str(demo.home), "worker path")
    rejected(lambda: cluster.Tree("1000", 3, 10, 4))
    rejected(lambda: cluster.Tree("10", 2, 6, 2))
    print("PASS odd joins, four horizons and eight designs and shell syntax")


def arithmetic():
    start = affine.identity()
    m = affine.identity()
    for i, row in enumerate(m):
        row[i] *= -2
        row[(i+1)%12] = affine.ONE
        row[12+i] = (i+1)*affine.ONE
    need(affine.step(start, m) == affine.step(m, start) == m, "composition identity")
    # For A=2I, Q=-5I, least squares at the epoch and one sample gives Z0=2I.
    a = affine.identity()
    for i, row in enumerate(a):
        row[i] *= 2
        row[12+i] = -5*affine.ONE
    z, used = affine.fit([[a]])
    need(used == 2 and z == [[2*affine.ONE*int(j == i) for j in range(78)]
                            for i in range(12)], "initial tensor")
    n, used = affine.fit([[a, m], [a]], 2)
    q, total = affine.fit([[m], [a]])
    need(used == total == 3 and n == q, "strided fit or forced last sample")
    need(affine.values(affine.start(list(range(936)))) == list(range(936)), "grid")
    rejected(lambda: affine.decode(bytes(affine.ROW-1)))
    rejected(lambda: affine.fit([]))
    print("PASS affine composition, grid and fraction-free fit")


# Each task runs locally in sequence. Do not execute an installed srun.
STUB = r"""
srun() {
    local tasks=0
    while [[ "$1" == --* ]]; do
        if [[ "$1" == --ntasks=* ]]; then tasks=${1#*=}; fi
        shift
    done
    (( tasks > 0 && tasks <= 4 )) || return 12
    local rank
    for ((rank=tasks-1; rank>=0; rank--)); do
        SLURM_STEP_NUM_TASKS="$tasks" SLURM_PROCID="$rank" "$@" || return 13
    done
}
"""


def simulate(command, valid=True):
    env = dict(os.environ, SLURM_JOB_ID="stub")
    p = subprocess.run(["bash", "-s"], input=STUB+command+"\n", text=True,
                       capture_output=True, env=env)
    need((p.returncode == 0) == valid, p.stderr[-680:])
    return p.stdout


def prescribed(runtime, home):
    """Use one fixed and one fitted direction. No proof jobs needed for negative tests."""
    f, b = [home / side / "base.bin" for side in "FB"]
    source = home / "input.pin"
    target = home / "mixed"
    original = inputs.example("F")
    source.write_bytes(original.data())
    cluster.prepare(target, runtime, "1000", f, b, 2, 2, 1, 1, forward_pin=source)
    c = cluster.Cluster(target)
    source.unlink()
    need(c.initial("F") == original and c.initial("B") is None, "wrong directions")
    copied = target / "F/initial.pin"
    data = copied.read_bytes()
    changed = inputs.Pin(original.tick, inputs.encode([0]*936))
    copied.write_bytes(changed.data())
    rejected(lambda: c.job(1, 0), "changed initial pin")
    copied.write_bytes(data)
    for i in range(c.tree.jobs[0]):
        c.job(0, i)
    fixed, fitted = [c.job(1, i) for i in range(2)]
    need(fixed["samples"] == 0 and fixed["fixed"] == original.digest() and
         c.sides["F"].pin(0) == original, "prescribed chart was replaced")
    need(fitted["samples"] == 7 and fitted["fixed"] is None, "backward fit changed")
    need(c.job(1, 0) == fixed, "could not resume fixed chart")
    # Change the chart without changing the state or the first variation.
    pins = target / "F/chart/pins.bin"
    old = pins.read_bytes()
    pins.write_bytes(changed.data()+old[len(data):])
    rejected(lambda: c.receipt("F"), "changed row")
    pins.write_bytes(old)
    need(c.receipt("F", audit=True) == fixed, "wrong receipt")
    print("PASS one supplied and one fitted chart, copied input, changed pins and restart")


def pin_inputs():
    """Reject invalid inputs before scheduling any workers."""
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        f = inputs.example("F")
        original = folder / "initial.pin"
        (folder / "base.bin").write_bytes(f.tick)
        (folder / "base.idx").write_bytes(plan.digest(f.tick))

        def accept(design="1000"):
            return cluster.read_initial(original, folder, design)

        original.write_bytes(f.data())
        need(accept() == f, "changed pin")
        original.write_bytes(f.data()[:-1])
        rejected(accept, "size")
        original.write_bytes(inputs.example("B").data())
        rejected(accept, "state or frame")
        row = f.frame()
        row[-1] += 1
        original.write_bytes(inputs.Pin(plan.pack(row), f.chart).data())
        rejected(accept, "state or frame")
        # A symmetric pair above the diagonal counts twice in the row norm.
        chart = [0]*inputs.ENTRIES
        chart[1] = 2**94
        original.write_bytes(inputs.Pin(f.tick, inputs.encode(chart)).data())
        accept()
        chart[1] += 1
        original.write_bytes(inputs.Pin(f.tick, inputs.encode(chart)).data())
        rejected(accept, "chart too large")
        accept("1000staged")
        accept("broad")
        print("PASS epoch, signs, exact frame, chart size and off-diagonal weights")


def live(runtime, home):
    tree = parallel.demo(runtime, home)
    c = cluster.Cluster(home)
    source = parallel.script(c, 2, per_node=2)
    simulate(source.replace(c.key, "0"*64), False)
    first = parallel.script(c, 2, first=0, last=0, start=1, stop=5)
    simulate(first)
    rejected(lambda: c.job(1, 0), "missing transfer")
    rejected(lambda: c.job(1, 1), "missing transfer")
    p = c.sides["B"].target(0) / "maps"
    raw = p.read_bytes()
    p.write_bytes(raw[:-1])
    rejected(lambda: c.job(0, 1), "invalid transfer")
    p.write_bytes(raw)
    simulate(parallel.script(c, 2, last=1))
    for side in "FB":
        task = c.sides[side]
        report = task.receipt(audit=True)
        need(report["samples"] == 7 and report["peak_norm"] <= .5, "invalid fit")
        rejected(lambda: task.merge(sample_every=2), "different chart")
        need(task.pin(0).tick == inputs.example(side).tick, "wrong epoch")
    pins = home / "F/chart/pins.bin"
    raw = pins.read_bytes()
    pins.write_bytes(bytes([raw[0] ^ 1])+raw[1:])
    rejected(lambda: c.job(2, 0), "changed row")
    pins.write_bytes(raw)
    print("PASS missing jobs, changed maps, conflicting fits and damaged pins", flush=True)
    prescribed(runtime, home)
    stats = simulate(source)
    need(tree.root.tag in stats and '"leaves": 6' in stats, "missing final audit")
    result = c.audit(regenerate=True)
    need(result["proof"]["leaves"] == 6 and result["proof"]["joins"] == 5, "proof tree")
    need(c.job(2, 2) and c.job(5, 0) == tree.root.tag, "resumption")
    print("PASS local Slurm stub, six native decisions, five joins and regeneration", result)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--runtime", type=Path)
    opt = p.parse_args()
    branches()
    arithmetic()
    pin_inputs()
    if opt.runtime:
        with tempfile.TemporaryDirectory() as tmp:
            live(opt.runtime, Path(tmp) / "run ' $() example")
