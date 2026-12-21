#!/usr/bin/env python3
"""Check all four cases, failure examples and ideal rescaling with exact arithmetic."""
from fractions import Fraction as Q
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import budget
import stages


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def main():
    for key, limit in zip(budget.CASES, (840503878, 843197079, 929660110, 959962830), strict=True):
        p = budget.settings(key)
        res = budget.compute(**p)
        check(all(res["tests"].values()), "failed case "+key)
        check(math.ceil(10**9*res["used"]) == limit, "growth "+key)
        check(type(res["used"]) is Q and all(type(z) is Q for z in res["cost"].values()),
              "inexact calculation")
        for field in ("radius", "peak", "bend", "second", "join"):
            changed = p | {field: p[field]*(10000 if field == "join" else 100)}
            check(not all(budget.compute(**changed)["tests"].values()), field+" unchecked")
        try:
            budget.compute(**(p | {"second": 1.0}))
        except ValueError:
            pass
        else:
            raise ValueError("float accepted")
    p = budget.settings("1000")
    for field, value, limit in (("second", Q(1, 10**9), 1471459052),
                                ("first", Q(1, 10**20), 1275809434)):
        test = budget.compute(**(p | {field: value}))
        check(not test["tests"]["growth"] and math.ceil(10**9*test["used"]) == limit, field)
    # Both examples meet the product threshold. The second fails the bend constraint.
    cases = [(Q(47, 100), True), (Q(3, 5), False)]
    for h, passes in cases:
        lo, hi, sq, ok = budget.scaling(frame=Q(49, 20), inverse=9200000000, bend=h, target=p)
        check((lo, hi, sq, ok) == (Q(23, 25), Q(50, 49), Q(1, 2)/h, passes), "scale")
    print("PASS four scalar comparisons, failed tolerances and rescaling")
    peaks = (925207361, 928665102, 980344333, 980358050)
    for key, peak in zip(stages.SCHEDULES, peaks, strict=True):
        years, nodes, limits = stages.settings(key)
        records = stages.check(years, nodes, limits)
        check(all(all(z["tests"].values()) for z in records), key)
        check(math.ceil(10**9*max(z["used"] for z in records)) == peak, "staged growth")
        single = stages.check(years, (nodes[0], nodes[-1]), limits)[0]
        check(not single["tests"]["growth"], "using the final radius throughout")
        check((stages.linear_floor(years, limits) > 1) == (key == "10000staged"), "linear")
        for t, path in [(years-1, nodes), (years, nodes[:1]), (years, nodes[::-1]),
                        (years, (nodes[0], nodes[0], nodes[-1])), (years, (0., nodes[-1]))]:
            try:
                stages.check(t, path, limits)
            except ValueError:
                continue
            raise ValueError("invalid schedule accepted")
    print("PASS four staged comparisons, including ten billion years")


if __name__ == "__main__":
    main()
