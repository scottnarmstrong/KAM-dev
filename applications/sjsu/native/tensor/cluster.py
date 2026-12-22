"""Stages of a quadratic SJSU calculation. Each stage can run on independent workers."""
from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import tempfile

import batch
import generate
import inputs
import plan
import proof
from generate import Span
from runtime import HERE, Runtime, need, get, put, sha, stamp
import transfer


def sources():
    extra = ("cluster.py", "parallel.py", "proof.py", "batch.py", "../jobs.py",
             "../reports.py", "../render.py", "../allocation/run.py")
    return {**transfer.code(), **{f: sha(HERE / f) for f in extra}}


@dataclass(frozen=True)
class Tree:
    design: str
    count: int
    span: int
    unit: int

    def __post_init__(self):
        need(self.design in generate.DESIGNS, "unknown design")
        need(self.count > 0 and self.unit > 0 and self.span > 0 and
             self.span % self.unit == 0 and 10000 % self.span == 0, "piece lengths")
        need(self.end <= generate.DESIGNS[self.design][-1], "exceeds design horizon")

    @property
    def end(self):
        return self.count*self.span

    @property
    def jobs(self):
        # Transfers, two chart passes, proof pieces, successive pairs, two-sided conclusion.
        counts = [2*self.count, 2, 2*self.count]
        size = self.count
        while size > 1:
            counts.append(2*(size//2))
            size = (size+1)//2
        return [*counts, 1]

    def check(self, stage, index):
        need(0 <= stage < len(self.jobs) and 0 <= index < self.jobs[stage], "unknown job")

    def interval(self, side, i, j):
        need(0 <= i < j <= self.count, "block range")
        return Span(self.design, side, i*self.span, j*self.span)

    def parents(self, stage, index):
        self.check(stage, index)
        need(stage >= 3, "no join at this stage")
        if stage == len(self.jobs)-1:
            return [self.interval(s, 0, self.count) for s in "FB"]
        width = 2**(stage-3)
        first = (index//2)*2*width
        mid = first+width
        side = "FB"[index%2]
        return [self.interval(side, first, mid),
                self.interval(side, mid, min(self.count, mid+width))]

    @property
    def root(self):
        return Span(self.design, "both", 0, self.end)

    def describe(self):
        n = 2*self.end//self.unit
        return dict(years_each_way=self.end/4, design=self.design, pieces_each_way=self.count,
                    quarters_per_piece=self.span, quarters_per_decision=self.unit,
                    native_decisions=n, joins=n-1, jobs=self.jobs, final=self.root.tag)


def read_initial(path, table, design):
    """Match the whole signed epoch row, including the 144 first variations."""
    need(path.stat().st_size == transfer.PIN, "wrong initial pin size")
    pin = inputs.Pin.read(path)
    need(pin.tick == transfer.indexed(table, "base", plan.ROW, 0),
         "initial state or frame mismatch")
    # Use integer grid units, including half-integer caps in the tight designs.
    frame, bend = (5, 1)
    if design == "broad":
        frame, bend = (12, 6)
    elif design.endswith("staged"):
        frame, bend = (6, 2)
    y = pin.frame()[12:]
    need(max(sum(map(abs, y[k:k+12])) for k in range(0, 144, 12)) <= frame*2**95,
         "initial frame too large")
    need(inputs.magnitude(inputs.decode(pin.chart)) <= bend*2**95, "initial chart too large")
    return pin


def prepare(home, runtime, design, forward, backward, span, unit, stride, every,
            terms=28, order=13, retry=False, *, forward_pin=None, backward_pin=None):
    rt = Runtime(runtime, audit=True)
    home = home.resolve()
    need(not home.exists() and not home.is_relative_to(rt.engine.kam),
         "choose a fresh scratch directory outside KAM")
    need(every > 0 and forward.stat().st_size == backward.stat().st_size, "tables or spacing")
    home.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=home.parent) as tmp:
        dst = Path(tmp) / "prepared"
        dst.mkdir()
        table = {}
        for side, path in zip("FB", (forward, backward), strict=True):
            table[side] = transfer.prepare(rt, dst / side, design, side, path, span=span,
                                           stride=stride, terms=terms, order=order, retry=retry)
        tree = Tree(design, table["F"]["count"], span, unit)
        spec = dict(design=design, count=tree.count, span=span, unit=unit, every=every,
                    runtime=str(rt.home), engine=rt.key, driver=sources(),
                    sides={s: stamp(table[s]) for s in "FB"})
        spec["initial"] = {}
        for side, source in zip("FB", (forward_pin, backward_pin), strict=True):
            if source is not None:
                pin = read_initial(source, dst / side, design)
                (dst / side / "initial.pin").write_bytes(pin.data())
                spec["initial"][side] = pin.digest()
        put(dst / "cluster.json", spec)
        dst.rename(home)
    return tree


class Cluster:
    def __init__(self, path, *, audit=False):
        self.home = path.resolve()
        s = self.spec = get(self.home / "cluster.json")
        self.key = stamp(s)
        self.tree = Tree(s["design"], s["count"], s["span"], s["unit"])
        self.runtime = Runtime(Path(s["runtime"]), audit=audit)
        self.root = self.home / "proofs"
        need(self.runtime.key == s["engine"] and s["driver"] == sources(), "changed build or driver")
        need(set(s["initial"]) <= set("FB"), "invalid initial pin side")
        self.sides = {}
        for side in "FB":
            part = transfer.Transfer(self.home / side, runtime=self.runtime, audit=audit)
            need(part.key == s["sides"][side] and
                 (part.design, part.count, part.span, part.side) ==
                 (s["design"], s["count"], s["span"], side), "wrong input plan")
            self.sides[side] = part
            if audit:
                self.initial(side)

    def initial(self, side):
        if side not in self.spec["initial"]:
            return None
        folder = self.sides[side].home
        pin = read_initial(folder / "initial.pin", folder, self.tree.design)
        need(pin.digest() == self.spec["initial"][side], "changed initial pin")
        return pin

    def receipt(self, side, *, audit=False):
        part = self.sides[side]
        report = part.receipt(audit=audit)
        key = self.spec["initial"].get(side)
        need(report["sample_every"] == self.spec["every"] and report["fixed"] == key,
             "different chart selection")
        if key is not None:
            need(report["samples"] == 0 and part.pin(0).digest() == key, "wrong prescribed chart")
            if audit:
                self.initial(side)
        return report

    def interval(self, side, index, create):
        s = self.tree.interval(side, index, index+1)
        data = self.sides[side]
        x, y = data.pin(index), data.pin(index+1)
        if create:
            self.receipt(side)
            opts = {k: data.spec[k] for k in ("terms", "order", "retry")}
            proof.series(self.runtime, self.root, s.design, s.side, s.start, x, s.end,
                         self.tree.unit, target=y, **opts)
        r = batch.verify(self.runtime, self.root, s)
        need(r["unit"] == self.tree.unit and r["pins"] == [x.digest(), y.digest()],
             "wrong prescribed endpoints")
        return s.tag

    def job(self, stage, index):
        self.tree.check(stage, index)
        side = "FB"[index%2]
        t = self.sides[side]
        if stage == 0:
            return t.job(index//2)
        if stage == 1:
            t.merge(self.spec["every"], initial=self.initial(side))
            return self.receipt(side)
        if stage == 2:
            return self.interval(side, index//2, True)
        a, b = self.tree.parents(stage, index)
        record = batch.join(self.runtime, self.root, a, b)
        need(record["unit"] == self.tree.unit, "different leaf size")
        return generate.union(a, b).tag

    def audit(self, regenerate=False):
        costs = batch.audit(self.runtime, self.root, self.tree.root, regenerate)
        need(costs["leaves"] == 2*self.tree.end//self.tree.unit, "wrong decision count")
        fit = {}
        for side in self.sides:
            r = self.receipt(side, audit=True)
            fit[side] = r["cpu"]
            for i in range(self.tree.count):
                self.interval(side, i, False)
        return dict(tree=self.tree.describe(), proof=costs, maps=fit, initial=self.spec["initial"])
