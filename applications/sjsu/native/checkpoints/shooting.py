#!/usr/bin/env python3
"""Multiple shooting for proposed checkpoint tables. Only the Lean replay can prove a bound."""
from __future__ import annotations

import argparse
import hashlib
import shutil
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tools import HERE, BLOCK, ROW, Tools, gaps, get, limits, need, pack, put, sha, stamp, unpack


def corrected(x, y, local, start, scale):
    """Update all columns using the same dyadic one-block derivative.

    Use one right shift per entry. Ignore the dependence of the variation
    on changes in the state. Subsequent passes measure the actual mismatch.
    """
    out = y.copy()
    delta = [a-b for a, b in zip(start, x, strict=True)]
    for i in range(12):
        row = local[12+12*i:24+12*i]
        out[i] += sum(a*b for a, b in zip(row, delta[:12], strict=True)) >> (96-scale)
        for j in range(12):
            total = sum(row[k]*delta[12+12*k+j] for k in range(12))
            out[12+12*i+j] += total >> (96-scale)
    return out


def digest(b):
    return hashlib.sha256(b).hexdigest()


def publish(staging, path):
    if not path.exists():
        try:
            staging.rename(path)
            return
        except OSError:
            if not path.exists():
                raise
    need(sorted(f.name for f in path.iterdir()) == sorted(f.name for f in staging.iterdir()),
         "different output files")
    for f in staging.iterdir():
        need(sha(f) == sha(path/f.name), "conflicting output " + str(f))


class Pass:
    def __init__(self, root, tools, iteration, group, full=False):
        self.home = root.resolve()
        self.tools = tools
        self.i = iteration
        self.group = group
        self.full = full
        spec = get(root/"settings.json")
        self.fit = get(root/"rough/fit.json")
        need(self.fit["settings"] == sha(root/"settings.json") and spec["tools"] == tools.key,
             "proposal setup changed")
        self.epoch = (root/"rough/epoch.bin").read_bytes()
        need(digest(self.epoch) == self.fit["initial"] and len(self.epoch) == ROW, "changed epoch")
        self.count = spec["count"]
        self.steps = 4*spec["span"]
        self.length = spec["length"]
        self.scale = spec["scale"]
        need(self.count > 0 and group > 0 and iteration >= 0 and
             self.length in (10, 100, 1000, 10000) and 0 < self.steps <= BLOCK and
             BLOCK % self.steps == 0 and self.steps*self.count <= self.length*4000000
             and 0 <= self.scale <= 60, "bad shooting dimensions")
        self.tasks = (self.count+group-1)//group
        self.dest = self.home/"proposed"
        self.path = self.home/f"pass-{iteration}"
        self.inputs = self.home/("rough" if not iteration else f"pass-{iteration-1}/result")
        self.source = self.inputs/"starts.bin"
        self.key = stamp(dict(setup=self.fit["settings"], inputs=self.fit["starts"],
                              initial=self.fit["initial"], group=group, full=full,
                              code=sha(HERE/"shooting.py"), helper=sha(HERE/"tools.py"),
                              worker=sha(HERE/"worker.sh")))

    def verify_inputs(self):
        if self.i:
            previous = get(self.inputs/"comparison.json")
            need(previous["key"] == self.key and previous["iteration"]+1 == self.i and
                 not previous["ready"], "changed shooting plan")
            expected = previous["next"]
        else:
            expected = self.fit["starts"]
        need(self.source.stat().st_size == self.count*ROW and sha(self.source) == expected,
             "wrong table of starts")
        if self.i:
            with self.source.open("rb") as f:
                need(f.read(ROW) == self.epoch, "wrong initial checkpoint")

    def interval(self, slot):
        need(0 <= slot < self.tasks, "wrong shooting index")
        i = slot*self.group
        return i, min(self.count, i+self.group)

    def piece(self, slot, create):
        a, b = self.interval(slot)
        with self.source.open("rb") as src:
            src.seek(ROW*a)
            raw = src.read(ROW*(b-a))
        need(len(raw) == ROW*(b-a), "truncated input")
        spec = dict(key=self.key, pass_number=self.i, first=a, end=b, source=digest(raw))
        folder = self.path/f"batch-{slot:06d}"
        if create and not folder.exists():
            self.path.mkdir(exist_ok=True)
            with tempfile.TemporaryDirectory(dir=self.path) as td:
                stage = Path(td)/"computed"
                stage.mkdir()
                with (stage/"ends.bin").open("xb") as f:
                    for k in range(b-a):
                        x = unpack(raw[k*ROW:(k+1)*ROW])
                        y = self.tools.advance(x, self.steps, self.length, self.full)
                        f.write(pack(y))
                put(stage/"record.json", dict(**spec, ends=sha(stage/"ends.bin")))
                publish(stage, folder)
        ends = (folder/"ends.bin").read_bytes()
        need(len(ends) == len(raw) and get(folder/"record.json") == dict(**spec, ends=digest(ends)),
             "changed batch " + str(folder))
        return raw, ends

    def records(self):
        for slot in range(self.tasks):
            raw, ends = self.piece(slot, False)
            for k in range(0, len(raw), ROW):
                yield unpack(raw[k:k+ROW]), unpack(ends[k:k+ROW])

    def ready(self):
        if not self.dest.exists():
            return False
        rec = get(self.dest/"comparison.json")
        need(rec["key"] == self.key and rec["ready"] and rec["iteration"] > 0 and
             rec["bad_joins"] == 0 and rec["pieces"] == self.count and
             rec["span_ticks"] == self.steps, "changed run")
        return True

    def final(self):
        need(self.ready(), "more correction passes required")
        d = get(self.dest/"comparison.json")
        f = self.dest/"table.bin"
        need(f.stat().st_size == (self.count+1)*ROW and sha(f) == d["table"], "bad final table")
        with f.open("rb") as src:
            need(src.read(ROW) == self.epoch, "wrong final epoch")
        return d

    def job(self, slot):
        self.interval(slot)
        if self.ready():
            return "Proposal table already available"
        self.piece(slot, True)
        return f"Computed batch {slot} of pass {self.i}"

    def correct(self, target):
        first = Pass(self.home, self.tools, 0, self.group, self.full)
        first.verify_inputs()
        proposed = unpack(self.epoch)
        with target.open("xb") as new:
            rows = zip(self.records(), first.records(), strict=True)
            for k, ((x, y), (_, derivative)) in enumerate(rows):
                try:
                    new.write(pack(proposed))
                except OverflowError as exc:
                    raise ValueError(f"correction out of range at piece {k}, "
                                     "revisit pilot and derivative accuracy") from exc
                if k+1 < self.count:
                    proposed = corrected(x, y, derivative, proposed, self.scale)
        need(target.stat().st_size == self.count*ROW, "incomplete correction")

    def merge(self):
        if self.ready():
            return self.final()
        self.verify_inputs()
        start = sha(self.source)
        previous = None
        worst = [0, 0]
        worst_at = [None, None]
        bad = 0
        first_bad = None
        for k, (x, y) in enumerate(self.records()):
            if previous is not None:
                gap = gaps(previous, x)
                bounds = limits(self.length) if k*self.steps % BLOCK == 0 else [0, 0]
                if any(v > bound for v, bound in zip(gap, bounds)):
                    if not bad:
                        first_bad = k
                    bad += 1
                for j, g in enumerate(gap):
                    if worst_at[j] is None or g > worst[j]:
                        worst_at[j], worst[j] = k, g
            previous = y
        need(previous is not None, "empty pass")
        info = dict(key=self.key, iteration=self.i, pieces=self.count, start=start,
                    bad_joins=bad, first_bad_join=first_bad,
                    largest_state_gap=worst[0], largest_frame_gap=worst[1],
                    worst_state_join=worst_at[0], worst_frame_join=worst_at[1],
                    ready=self.i > 0 and bad == 0, span_ticks=self.steps)
        with tempfile.TemporaryDirectory(dir=self.path) as td:
            stage = Path(td)/"result"
            stage.mkdir()
            if info["ready"]:
                # Preserve the measured starts. No further linear correction is needed.
                table = stage/"table.bin"
                shutil.copyfile(self.source, table)
                need(sha(table) == start, "start data changed")
                with table.open("ab") as f:
                    f.write(pack(previous))
                info["table"] = sha(table)
                target = self.dest
            else:
                next_file = stage/"starts.bin"
                self.correct(next_file)
                info["next"] = sha(next_file)
                target = self.path/"result"
            self.verify_inputs()
            put(stage/"comparison.json", info)
            publish(stage, target)
        return info


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=["job", "merge", "final"])
    p.add_argument("--tools", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--pass", dest="iteration", type=int, required=True)
    p.add_argument("--group", type=int, default=8, help="pieces per batch, fixed across passes")
    p.add_argument("--id", type=int)
    p.add_argument("--full-degree", action="store_true")
    p.add_argument("--expect", help="expected proposal plan hash, set by the scheduler")
    a = p.parse_args()
    step = Pass(a.out, Tools(a.tools), a.iteration, a.group, a.full_degree)
    need(a.expect is None or a.expect == step.key, "wrong proposal plan hash")
    need((a.action == "job") == (a.id is not None), "only a job needs an index")
    if a.action == "job":
        print(step.job(a.id))
    elif a.action == "merge":
        print(step.merge())
    else:
        print(step.final())
