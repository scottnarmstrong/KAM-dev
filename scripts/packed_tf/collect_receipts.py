#!/usr/bin/env python3
"""HD-LAYER: every receipt (`*.cost`, `*.out` from run_probe.sh) of a log directory as CSV rows.
Usage: python3 -I collect_receipts.py LOGDIR OUT.csv [TAG]. Apache-2.0."""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import run_plan as RP  # noqa: E402

log, out = sys.argv[1], sys.argv[2]
tag = sys.argv[3] if len(sys.argv) > 3 else os.path.basename(os.path.normpath(log))
rows = []
for f in sorted(os.listdir(log)):
    if f.endswith(".cost"):
        c = RP.parse(log, f[:-5])
        if c is None or c["user_s"] is None:
            continue
        rows.append("%s,%s,%d,%s,%s,%s,%s,%s,%d,%d\n" % (tag, f[:-5], int(c["ok"]), c["wall_s"], c["user_s"], c["sys_s"],
                                                       c["kernel_s"], int(c["cgroup_sampled_peak_bytes"] or 0),
                                                       int(c["oom_kill"] or 0), int(c["exit"] or 0)))
new = not os.path.exists(out)
with open(out, "a") as fh:
    if new:
        fh.write("set,name,ok,wall_s,user_s,sys_s,kernel_s,peak_bytes,oom_kill,exit\n")
    fh.writelines(rows)
print(len(rows), "rows")
