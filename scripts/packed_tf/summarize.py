#!/usr/bin/env python3
"""HD-LAYER: the measured slice, all receipts together (untrusted tooling).

  python3 -I summarize.py PLAN_DIR LOG_DIR RETRY_LOG [FASTB_LOG] [--split=SPLIT_LOG] [--csv=OUT] [--json=OUT]

Per probe of the plan: its receipt in LOG_DIR (the generated form, `Block.lean`); for a probe the 4 GiB cap OOM-killed
there, the receipt of its balanced-table form (`<name>B`, `Fast.lean`) in RETRY_LOG, which decides the same Boolean
(`tfCoefOkB_eq` …). Reports per kind: probes, passes (first form / balanced form), CPU, kernel, peak, OOM kills, and
the totals of the slice as run (each probe counted once: its passing run). FASTB_LOG: the balanced-table copies of
a sample (`make_fast.py`), compared with the same probes' generated form. Apache-2.0.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import run_plan as RP  # noqa: E402


def opt(name, default):
    return next((x.split("=", 1)[1] for x in sys.argv if x.startswith("--%s=" % name)), default)


def main():
    pdir, log, retry = sys.argv[1], sys.argv[2], sys.argv[3]
    fastb = sys.argv[4] if len(sys.argv) > 4 and not sys.argv[4].startswith("--") else None
    plan = json.load(open(os.path.join(pdir, "plan.json")))["plan"]
    kinds, rows = {}, []
    for p in plan:
        c = RP.parse(log, p["name"])
        if c is None or c["user_s"] is None:
            continue
        b = RP.parse(retry, p["name"] + "B") if (c["oom_kill"] or 0) > 0 else None
        if b is not None and b["user_s"] is None:
            b = None
        split = None
        if b is not None and not b["ok"] and opt("split", ""):
            # the balanced form split into one probe per conjunct (split_any.py): counts if every part passes
            sd = opt("split", "")
            parts = sorted(f[:-5] for f in os.listdir(sd) if f.startswith(p["name"] + "B_s") and f.endswith(".cost"))
            pr = [RP.parse(sd, q) for q in parts]
            if pr and all(x is not None and x["ok"] for x in pr):
                split = dict(ok=True, user_s=sum(x["user_s"] for x in pr), sys_s=sum(x["sys_s"] for x in pr),
                             kernel_s=sum(x["kernel_s"] for x in pr), oom_kill=0,
                             cgroup_sampled_peak_bytes=max(x["cgroup_sampled_peak_bytes"] or 0 for x in pr))
        used = split if split is not None else (b if (b is not None and b["ok"]) else c)
        k = kinds.setdefault(p["kind"], dict(n=0, ok_first=0, ok_fast=0, fail=0, oom_first=0, cpu=0.0, kernel=0.0,
                                             peak_first=0.0, peak_used=0.0, cpu_wasted=0.0, pairs=0, outputs=0))
        k["n"] += 1
        k["ok_first"] += c["ok"]
        k["oom_first"] += int((c["oom_kill"] or 0) > 0)
        k["ok_fast"] += int((b is not None and b["ok"]) or split is not None)
        k["fail"] += int(not used["ok"])
        k["cpu"] += used["user_s"] + used["sys_s"]
        k["kernel"] += used["kernel_s"] or 0
        k["peak_first"] = max(k["peak_first"], (c["cgroup_sampled_peak_bytes"] or 0) / 1e9)
        k["peak_used"] = max(k["peak_used"], (used["cgroup_sampled_peak_bytes"] or 0) / 1e9)
        if used is not c:
            k["cpu_wasted"] += c["user_s"] + c["sys_s"]
        if split is not None:
            k["cpu_wasted"] += b["user_s"] + b["sys_s"]
        k["pairs"] += p.get("pairs", 0)
        k["outputs"] += len(p.get("outputs", []))
        rows.append(dict(name=p["name"], kind=p["kind"], nodes=p.get("nodes", 0), pairs=p.get("pairs", 0),
                         outputs=len(p.get("outputs", [])),
                         form="split" if split is not None else ("B" if used is not c else "generated"),
                         ok=used["ok"], cpu=used["user_s"] + used["sys_s"], kernel=used["kernel_s"],
                         peak=used["cgroup_sampled_peak_bytes"], first_oom=int((c["oom_kill"] or 0) > 0)))
    tot = {key: sum(k[key] for k in kinds.values()) for key in ("n", "ok_first", "ok_fast", "fail", "oom_first", "cpu",
                                                                 "kernel", "cpu_wasted", "pairs", "outputs")}
    tot["planned"] = len(plan)
    print("%-7s %4s %6s %6s %5s %5s %9s %9s %8s %8s %6s" % ("kind", "n", "okGen", "okB", "fail", "OOM", "cpu_s",
                                                           "kernel_s", "peakGen", "peakUsed", "pairs"))
    for kd, k in sorted(kinds.items()):
        print("%-7s %4d %6d %6d %5d %5d %9.1f %9.1f %8.2f %8.2f %6d" % (
            kd, k["n"], k["ok_first"], k["ok_fast"], k["fail"], k["oom_first"], k["cpu"], k["kernel"],
            k["peak_first"], k["peak_used"], k["pairs"]))
    print("total   %4d %6d %6d %5d %5d %9.1f %9.1f   (planned %d; CPU of OOM-killed first runs %.1f s)" % (
        tot["n"], tot["ok_first"], tot["ok_fast"], tot["fail"], tot["oom_first"], tot["cpu"], tot["kernel"],
        tot["planned"], tot["cpu_wasted"]))
    comp = []
    if fastb:
        for p in plan:
            g = RP.parse(log, p["name"])
            f = RP.parse(fastb, p["name"] + "B")
            if g is None or f is None or g["user_s"] is None or f["user_s"] is None:
                continue
            comp.append(dict(name=p["name"], gen_cpu=g["user_s"] + g["sys_s"], gen_kernel=g["kernel_s"],
                             gen_peak=(g["cgroup_sampled_peak_bytes"] or 0) / 1e9, gen_ok=g["ok"],
                             fast_cpu=f["user_s"] + f["sys_s"], fast_kernel=f["kernel_s"],
                             fast_peak=(f["cgroup_sampled_peak_bytes"] or 0) / 1e9, fast_ok=f["ok"]))
        if comp:
            print("\ngenerated form vs balanced table, same probes (%d):" % len(comp))
            print("  generated: cpu %.1f s, kernel %.1f s, max peak %.2f GB, %d ok" % (
                sum(c["gen_cpu"] for c in comp), sum(c["gen_kernel"] or 0 for c in comp),
                max(c["gen_peak"] for c in comp), sum(c["gen_ok"] for c in comp)))
            print("  balanced:  cpu %.1f s, kernel %.1f s, max peak %.2f GB, %d ok" % (
                sum(c["fast_cpu"] for c in comp), sum(c["fast_kernel"] or 0 for c in comp),
                max(c["fast_peak"] for c in comp), sum(c["fast_ok"] for c in comp)))
    if opt("json", ""):
        json.dump(dict(kinds=kinds, total=tot, rows=rows, fast_vs_generated=comp), open(opt("json", ""), "w"), indent=1)
    if opt("csv", ""):
        with open(opt("csv", ""), "w") as fh:
            fh.write("name,kind,nodes,pairs,outputs,form,ok,cpu_s,kernel_s,peak_bytes,first_run_oom\n")
            for r in rows:
                fh.write("%(name)s,%(kind)s,%(nodes)s,%(pairs)s,%(outputs)s,%(form)s,%(ok)d,%(cpu).2f,%(kernel)s,"
                         "%(peak)s,%(first_oom)d\n" % dict(r, ok=int(r["ok"]), peak=int(r["peak"] or 0)))


if __name__ == "__main__":
    main()
