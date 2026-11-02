#!/usr/bin/env python3
"""V2-PACKED-GROUP (untrusted tooling, read-only): the same-period grouping A/B (`group_ab.sh`) by round.

Usage: group_ab_sum.py LOGDIR_ROUND1 [LOGDIR_ROUND2 ...] > OUT.json
For each round: the three grouped modules `LG00PG.FC.G<k>` and their 24 singles `LG00P.FC.T<i>` (CPU = user + sys,
wall, the largest sampled charge, all exit 0 without a memory kill), the CPU saved and the saving per module
removed (21 per round). Rounds once, at the end.
"""
import json
import statistics as st
import sys

GROUPS = {2: range(16, 24), 10: range(80, 88), 18: range(144, 152)}


def cost(d, m):
    kv = {}
    for line in open("%s/%s.cost" % (d, m)):
        p = line.split()
        if len(p) == 2:
            kv[p[0]] = p[1]
    return dict(cpu=float(kv["user_s"]) + float(kv["sys_s"]), wall=float(kv["wall_s"]),
                peak=int(kv["cgroup_sampled_peak_bytes"]), ok=kv["exit"] == "0" and kv["oom_kill"] == "0")


def main():
    rounds = []
    for d in sys.argv[1:]:
        g = {k: cost(d, "LG00PG.FC.G%d" % k) for k in GROUPS}
        s = {i: cost(d, "LG00P.FC.T%d" % i) for ids in GROUPS.values() for i in ids}
        r = dict(grouped_cpu=sum(x["cpu"] for x in g.values()), singles_cpu=sum(x["cpu"] for x in s.values()),
                 grouped_peak=max(x["peak"] for x in g.values()), singles_peak=max(x["peak"] for x in s.values()),
                 all_ok=all(x["ok"] for x in list(g.values()) + list(s.values())),
                 per_group={k: dict(grouped=g[k]["cpu"], singles=sum(s[i]["cpu"] for i in GROUPS[k]))
                            for k in GROUPS})
        r["saved_cpu"] = r["singles_cpu"] - r["grouped_cpu"]
        r["saved_per_module_removed"] = r["saved_cpu"] / 21
        r["ratio"] = r["grouped_cpu"] / r["singles_cpu"]
        rounds.append(r)
    out = dict(rounds=rounds, median_ratio=st.median(r["ratio"] for r in rounds),
               median_saved_per_module_removed=st.median(r["saved_per_module_removed"] for r in rounds))

    def rnd(x):
        if isinstance(x, float):
            return round(x, 3)
        if isinstance(x, dict):
            return {k: rnd(v) for k, v in x.items()}
        if isinstance(x, list):
            return [rnd(v) for v in x]
        return x
    print(json.dumps(rnd(out), indent=1))


if __name__ == "__main__":
    main()
