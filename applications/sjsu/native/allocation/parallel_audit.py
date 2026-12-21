#!/usr/bin/env python3
"""Check disjoint subtrees of a completed plan, then match their roots at one final join."""
from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import json
import math
import os
from pathlib import Path
import shlex
import sys
import time

FILE = Path(__file__).resolve()
sys.path.insert(0, str(FILE.parent))
import run
import jobs
from engine import get, need, sha, stamp
from plan import Plan, SIDES


def source():
    return stamp({p.name: sha(p) for p in (FILE, run.FILE)})


def partition(shape, workers):
    """Use the highest level having enough independent subtrees to occupy the pool."""
    need(type(workers) is int and workers > 0, "positive worker count required")
    counts = shape.jobs
    tasks = min(workers, counts[0])
    level = max(i for i in range(shape.depth+1) if counts[i] >= tasks)
    return level, tasks


def records(width, fan):
    """Count actual proof files on one side. Promoted single children have no extra file."""
    total, span = width, 1
    while span < width:
        blocks, tail = divmod(width, span*fan)
        total += blocks+int(tail > span)
        span *= fan
    return total


@dataclass
class Stats:
    methods: dict = field(default_factory=dict)
    cpu: float = 0.
    carried: int = 0
    old: float = 0.

    def add(self, item):
        for method, n in item.methods.items():
            need(method in ("join", "c", "direct") and type(n) is int and n > 0, "bad method count")
            self.methods[method] = self.methods.get(method, 0)+n
        self.cpu += item.cpu
        self.carried += item.carried
        self.old += item.old

    def include(self, info):
        carried = info.get("carried_from") is not None
        self.add(Stats({info["method"]: 1}, info["cpu"], int(carried), info["cpu"] if carried else 0.))

    def check(self, leaves, count, reserve):
        joins = self.methods.get("join", 0)
        need(sum(self.methods.values()) == count and count-joins == leaves, "unexpected job counts")
        need(math.isfinite(self.cpu) and 0 <= self.old <= self.cpu and
             type(self.carried) is int and 0 <= self.carried <= leaves and
             (reserve or not self.carried) and (self.carried or not self.old), "invalid accounting")

    def summary(self, plan):
        s = plan.shape
        self.check(s.count*2, 1+2*records(s.count, s.fan), s.reserve)
        result = dict(key=plan.key, present=sum(self.methods.values()), missing=0, first_missing=[],
                      cpu_seconds=round(self.cpu, 4), methods=self.methods, years_each_way=s.ticks/4,
                      compiled_decisions=s.count*2, conclusion=s.tag(s.part(s.depth+1, 0)))
        if s.reserve:
            result.update(carried_leaves=self.carried, carried_cpu_seconds=round(self.old, 4))
        return result


def inspect(plan, part, stats, *, frontier=None, cut=-1, regenerate=False):
    """Check all records below part or use the checked subtree digests at the frontier."""
    shape = plan.shape
    if part.side and part.level <= cut:
        slot = 2*(part.left//shape.fan**cut)+SIDES.index(part.side)
        need(shape.part(cut, slot) == part and slot in frontier, "missing or repeated subtree")
        return frontier.pop(slot)
    path = plan.folder(part)/"record.json"
    initial = sha(path)
    info = jobs.verify(plan, part, regenerate=regenerate)
    for child in shape.children(part):
        token = inspect(plan, child, stats, frontier=frontier, cut=cut, regenerate=regenerate)
        need(token == info["dependencies"][shape.tag(child)], "different child record")
    need(initial == sha(path), "job changed during inspection")
    stats.include(info)
    return initial


def publish(path, data):
    raw = json.dumps(dict(payload=data, digest=stamp(data)), sort_keys=True, indent=2)
    with path.open("x", encoding="ascii") as f:
        f.write(raw+"\n")


def load(path):
    item = get(path)
    need(item["digest"] == stamp(item["payload"]), "changed report")
    return item["payload"]


def root(plan):
    return plan.shape.part(plan.shape.depth+1, 0)


def context(plan, workers, regenerate):
    level, tasks = partition(plan.shape, workers)
    return dict(plan=plan.key, source=source(), level=level, tasks=tasks, regenerate=regenerate,
                root=sha(plan.folder(root(plan))/"record.json"))


def begin(plan, dest, workers, regenerate, finish):
    need(not dest.exists(), "use a fresh directory for each audit")
    need(not dest.is_relative_to(plan.engine.kam) and not dest.is_relative_to(plan.engine.home)
         and not dest.is_relative_to(plan.home/"proofs"), "keep reports outside the proof tree")
    if finish:
        jobs.run(plan, plan.shape.depth+1, 0)
    header = context(plan, workers, regenerate)
    header["session"] = os.urandom(16).hex()
    dest.mkdir(parents=True, exist_ok=False)
    publish(dest/"start.json", header)


def pinned(plan, dest, workers, regenerate):
    info = load(dest/"start.json")
    need(info == dict(context(plan, workers, regenerate), session=info["session"]),
         "changed audit, root or plan")
    return info


def assignment(shape, info, rank):
    tasks, level = info["tasks"], info["level"]
    need(type(rank) is int and 0 <= rank < tasks, "rank out of range")
    return range(rank, shape.jobs[level], tasks)


def shard(plan, dest, workers, regenerate, rank):
    start = time.monotonic()
    info = pinned(plan, dest, workers, regenerate)
    s = plan.shape
    stats, table = Stats(), {}
    for slot in assignment(s, info, rank):
        tree = s.part(info["level"], slot)
        table[str(slot)] = inspect(plan, tree, stats, regenerate=regenerate)
    need(info == pinned(plan, dest, workers, regenerate), "changed header")
    publish(dest/f"rank-{rank}.json", dict(header=stamp(info), rank=rank, roots=table,
            stats=vars(stats), seconds=time.monotonic()-start))


def combine(plan, dest, workers, regenerate):
    info = pinned(plan, dest, workers, regenerate)
    s, level = plan.shape, info["level"]
    total, frontier = Stats(), {}
    for rank in range(info["tasks"]):
        data = load(dest/f"rank-{rank}.json")
        need(data["header"] == stamp(info) and data["rank"] == rank, "wrong or stale rank")
        slots = assignment(s, info, rank)
        need(set(data["roots"]) == set(map(str, slots)), "unexpected subtree set")
        count = leaves = 0
        for slot in slots:
            part = s.part(level, slot)
            leaves += part.right-part.left
            count += records(part.right-part.left, s.fan)
            frontier[slot] = data["roots"][str(slot)]
        portion = Stats(**data["stats"])
        portion.check(leaves, count, s.reserve)
        total.add(portion)
    token = inspect(plan, root(plan), total, frontier=frontier, cut=level)
    need(not frontier and token == info["root"], "unmatched audit roots")
    summary = total.summary(plan)
    need(info == pinned(Plan(plan.home, audit=True), dest, workers, regenerate),
         "inputs changed during audit")
    publish(dest/"complete.json", dict(header=stamp(info), summary=summary))
    return summary
# Slurm commands
def script(plan, dest, workers, per_node=None, mode="check", regenerate=False, audit_workers=None):
    """Emit Slurm steps. Use ordinary run.py for all but the last proof stage."""
    need(mode in ("check", "finish", "build"), "wrong action")
    need(per_node is None or per_node > 0, "positive tasks per node")
    need(not dest.exists(), "use a fresh directory for each audit")
    if mode == "build":
        text = run.script(plan, workers, per_node=per_node, last=plan.shape.depth)
    else:
        text = ("#!/bin/bash\nset -euo pipefail\nexport LEAN_NUM_THREADS=1\n"
                ': "${SLURM_JOB_ID:?use an existing allocation}"\n')
    if audit_workers is not None:
        need(0 < audit_workers <= workers, "invalid audit pool limit")
        workers = audit_workers
    level, tasks = partition(plan.shape, workers)
    code = source()
    lines = [text.rstrip(), f"# Audit {plan.shape.jobs[level]} subtrees using {tasks} ranks."]
    for action, n in [("begin", 1), ("rank", tasks), ("combine", 1)]:
        cmd = ["srun", f"--ntasks={n}", "--cpus-per-task=1", "--wait=0", "--kill-on-bad-exit=0"]
        if per_node:
            limit = min(per_node, n)
            cmd += [f"--nodes={(n+limit-1)//limit}", f"--ntasks-per-node={limit}"]
        cmd += ["python3", "-I", str(FILE), action, "--out", str(plan.home),
                "--reports", str(dest.resolve()), "--workers", str(workers),
                "--key", plan.key, "--source", code]
        if action == "begin" and mode != "check":
            cmd.append("--finish")
        if regenerate:
            cmd.append("--regenerate")
        lines.append(shlex.join(cmd))
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest="action", required=True)
    for action in ("script", "begin", "rank", "combine"):
        p = subs.add_parser(action)
        p.add_argument("--out", type=Path, required=True, help="prepared proof directory")
        p.add_argument("--reports", type=Path, required=True, help="fresh shared audit directory")
        p.add_argument("--workers", type=int, required=True)
        p.add_argument("--regenerate", action="store_true", help="repeat external proposals")
        if action == "script":
            p.add_argument("--mode", choices=("check", "finish", "build"), default="check")
            p.add_argument("--per-node", type=int)
            p.add_argument("--audit-workers", type=int, help="cap concurrent filesystem reads")
        else:
            p.add_argument("--key", required=True)
            p.add_argument("--source", required=True)
        if action == "begin":
            p.add_argument("--finish", action="store_true")
    args = parser.parse_args()
    plan = Plan(args.out, audit=args.action in ("begin", "script"))
    dest = args.reports.resolve()
    if args.action == "script":
        print(script(plan, dest, args.workers, args.per_node, args.mode, args.regenerate,
                     args.audit_workers))
        return
    need(plan.key == args.key and source() == args.source, "different launcher or plan")
    if args.action == "rank":
        _, tasks = partition(plan.shape, args.workers)
        shard(plan, dest, args.workers, args.regenerate, run.rank_number(tasks, os.environ))
    else:
        run.rank_number(1, os.environ)
        if args.action == "begin":
            begin(plan, dest, args.workers, args.regenerate, args.finish)
        else:
            print(json.dumps(combine(plan, dest, args.workers, args.regenerate), sort_keys=True))


if __name__ == "__main__":
    main()
