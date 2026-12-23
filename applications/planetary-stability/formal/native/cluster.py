"""Generate, check and join 1/128-year blocks, one local worker per invocation."""
from __future__ import annotations

import itertools
import json
import os
import re
import resource
import shutil
import tempfile
from pathlib import Path

from blocks import (LIMIT, STRIDE, need, dump, sha, toolchain,
                    compile_module, check_log)

# The per-plan module returned by grid.segment supplies name, inputs,
# checkpoint, proposals, leaf and join for that plan.


class Grid:
    """Every leaf lies in one saved checkpoint interval. Carry singletons."""
    def __init__(self, lo, hi, unit, fanout):
        need(all(type(v) is int for v in (lo, hi, unit, fanout)), "grid must be integral")
        need(0 <= lo < hi <= LIMIT, "outside the million-year test")
        need(0 < unit <= 128 and 128 % unit == 0, "unit must divide 128 (an anniversary)")
        need(fanout >= 2, "fanout below two")
        self.lo, self.hi, self.unit, self.fanout = lo, hi, unit, fanout
        self.offset = lo // unit
        self.levels = [((hi-1)//unit + 1) - self.offset]
        while self.levels[-1] > 1:
            self.levels.append((self.levels[-1] + fanout - 1) // fanout)

    def cut(self, i):
        return max(self.lo, min((i + self.offset) * self.unit, self.hi))

    def part(self, level, idx):
        need(0 <= level < len(self.levels) and 0 <= idx < self.levels[level], "index outside level")
        scale = self.fanout**level
        return self.cut(idx*scale), self.cut((idx+1)*scale)

    def children(self, level, idx):
        if not level:
            return []
        return [self.part(level-1, i) for i in
                range(idx*self.fanout, min((idx+1)*self.fanout, self.levels[level-1]))]

    def leaves(self, lo, hi):
        return [name(self.cut(i), self.cut(i+1)) for i in
                range(lo//self.unit-self.offset, (hi-1)//self.unit-self.offset+1)]

    def describe(self):
        return dict(start=self.lo, stop=self.hi, ticks=self.hi-self.lo,
                    years=(self.hi-self.lo)/128, unit=self.unit, fanout=self.fanout,
                    jobs=self.levels, anchored=self.lo == 0)


class Work:
    def __init__(self, home, scratch, comprehensive=False, trim=True):
        self.trim = trim
        self.home = home.resolve()
        self.scratch = scratch
        self.plan = json.loads((home / "plan.json").read_text())
        self.signature = sha(home / "plan.json")
        desc = self.plan["grid"]
        self.grid = Grid(*(desc[k] for k in ("start", "stop", "unit", "fanout")))
        need(self.grid.describe() == desc, "plan has changed")
        self.lean, version = toolchain()
        proof = inputs(self.lean, version, comprehensive)
        for key in proof:
            need(proof[key] == self.plan["engine"][key], "changed input " + key)
        if comprehensive:
            for index in range(self.grid.lo//STRIDE, (self.grid.hi-1)//STRIDE+1):
                self.checkpoint(index*STRIDE)

    def checkpoint(self, lo):
        need(sha(checkpoint(lo)) == self.plan["checkpoints"][str(lo//STRIDE)],
             "checkpoint changed")

    def path(self, span):
        lo, hi = span
        return self.home / f"part{lo//STRIDE:03d}" / name(lo, hi)

    def store(self, tmp, span, mod, n, code, children, leaves):
        native = not children
        arts = {name(*s): self.path(s) / (name(*s)+".olean") for s in children}
        log, stats = compile_module(self.lean, tmp, mod, code, arts, native)
        targets = ["valid"]
        check_log(log, [mod+"."+k for k in targets], leaves, native)
        stats["worker_peak_KiB"] = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        stats["scratch_bytes"] = sum(f.stat().st_size for f in tmp.iterdir() if f.is_file())
        keep = [mod+ext for ext in (".lean", ".olean", ".log")]
        keep += ["left.txt", "right.txt"]
        manifest = dict(plan=self.signature, name=mod, steps=n,
                        artifacts={file: sha(tmp / file) for file in keep},
                        stats=stats, children=list(arts))
        if native:
            hint = tmp / "proposal.txt"
            manifest.update(proposal=sha(hint), bytes=hint.stat().st_size, trimmed=self.trim)
        dest = self.path(span)
        dest.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(prefix=".staging-", dir=dest.parent) as stage:
            stage = Path(stage)
            box = stage / "record"
            box.mkdir()
            for file in keep:
                shutil.copyfile(tmp / file, box / file)
            dump(box / "record.json", manifest)
            box.rename(dest)
        print(mod, n, json.dumps(stats), flush=True)

    def verify(self, span, children=None):
        lo, hi = span
        mod = name(lo,hi)
        folder = self.path(span)
        r = json.loads((folder / "record.json").read_text())
        need(r["plan"] == self.signature and r["name"] == mod, "wrong proof identity " + mod)
        n = r["steps"]
        need(type(n) is int and hi-lo <= n <= 2*(hi-lo), "impossible step count")
        expected = [mod+ext for ext in (".lean", ".olean", ".log")]
        expected += ["left.txt", "right.txt"]
        need({f: sha(folder / f) for f in expected} == r["artifacts"], "damaged proof " + mod)
        if children is not None:
            need([name(*s) for s in children] == r["children"], "wrong children " + mod)
        leaves = self.grid.leaves(lo, hi)
        targets = ["valid"]
        if r["children"]:
            src = join(r["children"], lo, hi, n)
        else:
            need(type(r["trimmed"]) is bool and type(r["bytes"]) is int and r["bytes"] > 0,
                 "missing producer options")
            need(leaves == [mod] and re.fullmatch("[0-9a-f]{64}", r["proposal"]), "invalid leaf")
            src = leaf(lo, hi, n)
        need(src.encode() == (folder / (mod + ".lean")).read_bytes(), "changed source " + mod)
        check_log((folder / (mod + ".log")).read_text(), [mod+"."+k for k in targets],
                  leaves, not r["children"])
        return r

    def connection(self, span, children):
        first, last = self.path(children[0]), self.path(children[-1])
        for a,b in itertools.pairwise(children):
            need(a[1] == b[0] and (self.path(a) / "right.txt").read_bytes() ==
                 (self.path(b) / "left.txt").read_bytes(), "mismatched endpoints " + str(a[1]))
        if span is None:
            return {}
        return {"left.txt": (first / "left.txt").read_bytes(),
                "right.txt": (last / "right.txt").read_bytes()}

    def replay(self, batch):
        start, stop = batch[0][0], batch[-1][1]
        self.checkpoint(start)
        with tempfile.TemporaryDirectory(dir=self.scratch) as out:
            base = Path(out)
            with proposals(start, stop, base / "producer.log", self.trim) as feed:
                for lo,hi in batch:
                    need(lo == feed.at, "nonconsecutive batch")
                    with tempfile.TemporaryDirectory(dir=base) as tmp:
                        tmp = Path(tmp)
                        left,right,n = feed.take(hi, tmp / "proposal.txt")
                        (tmp / "left.txt").write_bytes(left)
                        (tmp / "right.txt").write_bytes(right)
                        mod = name(lo, hi)
                        self.store(tmp, (lo,hi), mod, n, leaf(lo,hi,n), [], [mod])

    def assemble(self, span, children):
        n = sum(self.verify(c)["steps"] for c in children)
        ends = self.connection(span, children)
        with tempfile.TemporaryDirectory(dir=self.scratch) as tmp:
            tmp = Path(tmp)
            for item, content in ends.items():
                (tmp / item).write_bytes(content)
            lo,hi = span
            mod = name(lo,hi)
            code = join([name(*s) for s in children], lo, hi, n)
            self.store(tmp, span, mod, n, code, children, self.grid.leaves(lo, hi))

    def run(self, level, first, count):
        g = self.grid
        need(0 <= level < len(g.levels), "bad level")
        need(0 <= first < g.levels[level] and count > 0, "bad work request")
        batch = []
        for i in range(first, min(first+count, g.levels[level])):
            span = g.part(level, i)
            kids = g.children(level, i)
            if self.path(span).exists():
                self.verify(span, kids if len(kids) != 1 else None)
                continue
            if level:
                need(len(kids) > 1, "carried child missing")
                self.assemble(span, kids)
            else:
                if batch and (batch[-1][1] != span[0] or span[0] % STRIDE == 0):
                    self.replay(batch)
                    batch = []
                batch.append(span)
        if batch:
            self.replay(batch)
