#!/usr/bin/env python3
"""Exercise the audit on synthetic text, without Lean or orbit generation."""
from __future__ import annotations

import argparse
from pathlib import Path
import resource
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import render
import reports
from engine import need
from plan import Shape


def rejected(f):
    try:
        f()
    except ValueError:
        return
    raise AssertionError("altered report accepted")


def small(f):
    for n in (10, 100, 1000, 10000):
        for size in (1, 2, 3, 5, 17):
            shape = Shape(n, size, unit=4, fan=3)
            for level in range(1, len(shape.jobs)):
                for slot in range(shape.jobs[level]):
                    part = shape.part(level, slot)
                    if part.level != level:
                        continue
                    tag = shape.tag(part)
                    claims = ("valid",) if part.side else ("checked", "physical")
                    names = [render.root_of(m) for m in reversed(shape.leaves(part))]
                    row = ",\n ".join(["propext", *names, "Quot.sound", "Classical.choice"])
                    s = "".join(f"'{tag}.{c}' depends on axioms: [{row}]\n" for c in claims)
                    f.write_text(s)
                    render.check(s, tag, shape.leaves(part), claims)
                    reports.check(f, tag, claims, shape, part)
    for t in (s[:-2], s[:100], s+"unexpected\n", s+s, s+"warning: stale\n",
              s.replace("propext", "Classical.choice"), s.replace("Quot.sound,\n ", ""),
              s.replace(".physical", ".checked"), s.replace(names[0], names[1], 1),
              s.replace(names[2]+",\n ", ""), s.replace("SB0To4", "SF0To4"),
              s.replace("SF0To4", "SF00To4"), s.replace("SF0To4", "SF0To5"),
              s.replace("SF0To4", "SF1To5"), s.replace("SF0To4", "SF68To72"),
              s.replace("SF0To4", "SF0To4_", 1), s.replace("ax_1_1", "ax_1_2", 1),
              s.replace("propext", "x"*reports.MAX_LINE), s.replace("propext", "extra")):
        need(t != s, "ineffective mutation")
        f.write_text(t)
        rejected(lambda: reports.check(f, tag, claims, shape, part))
    print("PASS one- and two-sided joins, tails, ordering, changed claims and malformed dependencies")


def large(f):
    # Representative report shape only. Never create an orbit proof, plan or job.
    shape = Shape(100, 40000)
    root = shape.part(shape.depth+1, 0)
    tag, _, claims = render.conclusions(100, shape.ticks)
    with f.open("w") as stream:
        for c in claims:
            stream.write(f"'{tag}.{c}' depends on axioms: [propext,\n Classical.choice,\n Quot.sound")
            for side in "BF":
                for j in range(shape.count):
                    m = render.label(side, j*shape.unit, (j+1)*shape.unit)
                    stream.write(",\n " + render.root_of(m))
            stream.write("]\n")
    reports.check(f, tag, claims, shape, root)
    print("PASS synthetic log only,", len(claims), "claims of", 2*shape.count,
          "compiler names each,", f.stat().st_size, "bytes, process maxrss",
          resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, "(KiB on Linux)")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--large", action="store_true", help="also create a temporary text file of about 55 MB")
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "fixture.txt"
        small(path)
        if a.large:
            large(path)
