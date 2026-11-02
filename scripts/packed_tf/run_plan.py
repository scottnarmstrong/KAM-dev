#!/usr/bin/env python3
"""HD-LAYER: run the probes of a plan (`tf_slice.py`'s OUT/plan.json) one at a time through `run_probe.sh`, and
summarise the receipts (untrusted tooling).

  python3 -I run_plan.py run PLAN_DIR LOG_DIR [--cap=4G] [--only=PREFIX,...] [--stop-at=HH:MM]  (UTC; skips done)
  python3 -I run_plan.py sum PLAN_DIR LOG_DIR [--json=OUT] [--csv=OUT]

A probe is done when LOG_DIR/<name>.cost exists. `sum` reports, per kind and in total: probes, passes (exit 0, no
error), wall, CPU (user + sys), kernel time (the profiler's `type checking took`), the largest cgroup charge, OOM
kills. Apache-2.0.
"""
import json
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))


def opt(name, default):
    return next((x.split("=", 1)[1] for x in sys.argv if x.startswith("--%s=" % name)), default)


def parse(log, name):
    c = {}
    cost = os.path.join(log, name + ".cost")
    if not os.path.exists(cost):
        return None
    txt = open(cost).read()
    for k in ("wall_s", "user_s", "sys_s", "maxrss_kb", "exit", "cgroup_sampled_peak_bytes", "oom_kill"):
        m = re.findall(r"^%s (\S+)" % k, txt, re.M)
        c[k] = float(m[-1]) if m else None
    out = open(os.path.join(log, name + ".out")).read() if os.path.exists(os.path.join(log, name + ".out")) else ""
    tc = re.findall(r"type checking took ([0-9.]+)(m?s)", out)
    c["kernel_s"] = (float(tc[-1][0]) / (1000 if tc[-1][1] == "ms" else 1)) if tc else None
    c["errors"] = len(re.findall(r"error", out))
    c["signal"] = "terminated by signal" in txt
    # a run counts only if it exited 0, printed no error, was not OOM-killed and was not killed by a signal
    # (`/usr/bin/time` reports `exit 0` when the OOM killer takes the Lean process itself)
    c["ok"] = (c["exit"] == 0 and c["errors"] == 0 and not c["signal"] and (c["oom_kill"] or 0) == 0
               and c["kernel_s"] is not None)
    return c


def main():
    mode, pdir, log = sys.argv[1], sys.argv[2], sys.argv[3]
    plan = json.load(open(os.path.join(pdir, "plan.json")))["plan"]
    if mode == "run":
        only = [x for x in opt("only", "").split(",") if x]
        stop = opt("stop-at", "")
        os.makedirs(log, exist_ok=True)
        for p in plan:
            if only and not any(p["name"].startswith(o) for o in only):
                continue
            if os.path.exists(os.path.join(log, p["name"] + ".cost")):
                continue
            if stop and time.strftime("%H:%M", time.gmtime()) >= stop:
                print("stop time reached", flush=True)
                break
            subprocess.run([os.path.join(HERE, "run_probe.sh"), opt("cap", "4G"), os.path.join(pdir, p["name"] + ".lean"),
                            log])
            c = parse(log, p["name"])
            print("%s %s cpu %.1f kernel %s peak %.2f GB" % (p["name"], "ok" if c["ok"] else "FAIL",
                  c["user_s"] + c["sys_s"], c["kernel_s"], (c["cgroup_sampled_peak_bytes"] or 0) / 1e9), flush=True)
        return
    rows, kinds = [], {}
    for p in plan:
        c = parse(log, p["name"])
        if c is None:
            continue
        rows.append(dict(p, **c))
        k = kinds.setdefault(p["kind"], dict(n=0, ok=0, wall=0.0, cpu=0.0, kernel=0.0, peak=0.0, oom=0, heavy=0,
                                             pairs=0))
        k["n"] += 1
        k["ok"] += c["ok"]
        k["wall"] += c["wall_s"] or 0
        k["cpu"] += (c["user_s"] or 0) + (c["sys_s"] or 0)
        k["kernel"] += c["kernel_s"] or 0
        k["peak"] = max(k["peak"], (c["cgroup_sampled_peak_bytes"] or 0) / 1e9)
        k["oom"] += int(c["oom_kill"] or 0)
        k["heavy"] += p.get("heavy", 0)
        k["pairs"] += p.get("pairs", 0)
    tot = dict(n=sum(k["n"] for k in kinds.values()), ok=sum(k["ok"] for k in kinds.values()),
               cpu=sum(k["cpu"] for k in kinds.values()), kernel=sum(k["kernel"] for k in kinds.values()),
               wall=sum(k["wall"] for k in kinds.values()), peak=max([k["peak"] for k in kinds.values()] + [0]),
               planned=len(plan))
    print("%-8s %5s %5s %9s %9s %9s %7s %6s %6s" % ("kind", "n", "ok", "wall_s", "cpu_s", "kernel_s", "peakGB",
                                                    "heavy", "pairs"))
    for kd, k in sorted(kinds.items()):
        print("%-8s %5d %5d %9.1f %9.1f %9.1f %7.2f %6d %6d" % (kd, k["n"], k["ok"], k["wall"], k["cpu"], k["kernel"],
                                                               k["peak"], k["heavy"], k["pairs"]))
    print("total    %5d %5d %9.1f %9.1f %9.1f %7.2f   (planned %d)" % (tot["n"], tot["ok"], tot["wall"], tot["cpu"],
                                                                     tot["kernel"], tot["peak"], tot["planned"]))
    if opt("json", ""):
        json.dump(dict(kinds=kinds, total=tot, rows=rows), open(opt("json", ""), "w"), indent=1)
    if opt("csv", ""):
        with open(opt("csv", ""), "w") as fh:
            fh.write("name,kind,nodes,pairs,outputs,ok,wall_s,user_s,sys_s,kernel_s,peak_bytes,oom_kill\n")
            for r in rows:
                fh.write("%s,%s,%s,%s,%s,%d,%s,%s,%s,%s,%s,%s\n" % (
                    r["name"], r["kind"], r.get("nodes", ""), r.get("pairs", ""), len(r.get("outputs", [])),
                    int(r["ok"]), r["wall_s"], r["user_s"], r["sys_s"], r["kernel_s"],
                    int(r["cgroup_sampled_peak_bytes"] or 0), int(r["oom_kill"] or 0)))


if __name__ == "__main__":
    main()
