#!/usr/bin/env python3
"""HD-LAYER-PIECES: the measured costs of a production build (`build_prod.sh` receipts OUT/log/*.cost) and the
per-cell estimate of the order-2 identity program from them (untrusted tooling; the estimate is labelled so).

Per module kind (book, data, coef, rad, lin, shift, wit, assembly): count, CPU (user + sys), wall, the largest
sampled cgroup peak, OOM kills. The coefficient probes are fitted as CPU = c0 + c_conj * conjuncts + c_pair * pairs
(least squares over the modules). The order-2 estimate prices the program's blocks (counts from
`tf_order2.py`'s summary) with these unit costs and the measured per-block costs of `order2_probe.py`'s probes
(ramp, tail: their CPU above the `base` probe).
Usage: python3 -I prod_costs.py OUT [--order2=SUMMARY.json --samples=S.pkl] [--o2log=DIR/NAME] [--json=OUT.json]. Apache-2.0.
"""
import glob
import json
import os
import re
import sys

REF = r"(?:\w+_\d+|\(candNode jbk \w+ \w+ : JNode LGF\))"
PAIR = re.compile(r"\(" + REF + r", " + REF + r"\)")


def opt(name, default):
    return next((x.split("=", 1)[1] for x in sys.argv if x.startswith("--%s=" % name)), default)


def cost(path):
    d = {}
    for line in open(path):
        p = line.split()
        if len(p) >= 2 and p[0] in ("wall_s", "user_s", "sys_s", "maxrss_kb", "cgroup_sampled_peak_bytes",
                                     "oom_kill", "exit", "peak_anon_bytes", "watchdog_kill"):
            try:
                d[p[0]] = float(p[1])
            except ValueError:
                pass
    return d


def kind(mod):
    tail = mod.split(".")
    if tail[-1] == "Book":
        return "book"
    if tail[-1] == "Cell":
        return "assembly"
    if tail[-2] == "D":
        return "data"
    t = tail[-1]
    for k in ("coef", "rad", "lin", "shift", "wit"):
        if t.startswith(k):
            return k
    return "other"


def lstsq(rows, ys):
    """Least squares for y = a0 + a1 x1 + a2 x2 (normal equations, 3x3)."""
    n = 3
    A = [[0.0] * n for _ in range(n)]
    b = [0.0] * n
    for r, y in zip(rows, ys):
        v = [1.0] + r
        for i in range(n):
            b[i] += v[i] * y
            for j in range(n):
                A[i][j] += v[i] * v[j]
    for i in range(n):                                 # Gaussian elimination
        piv = max(range(i, n), key=lambda r: abs(A[r][i]))
        A[i], A[piv], b[i], b[piv] = A[piv], A[i], b[piv], b[i]
        for r in range(i + 1, n):
            f = A[r][i] / A[i][i]
            for c in range(i, n):
                A[r][c] -= f * A[i][c]
            b[r] -= f * b[i]
    x = [0.0] * n
    for i in reversed(range(n)):
        x[i] = (b[i] - sum(A[i][c] * x[c] for c in range(i + 1, n))) / A[i][i]
    return x


def main():
    out = sys.argv[1]
    mods = [m.strip() for m in open(os.path.join(out, "modules.txt")) if m.strip()]
    per = {}
    coef_rows, coef_y = [], []
    lin_conj = lin_cpu = 0.0
    for m in mods:
        p = os.path.join(out, "log", m + ".cost")
        if not os.path.exists(p):
            continue
        c = cost(p)
        k = kind(m)
        e = per.setdefault(k, dict(n=0, cpu=0.0, wall=0.0, peak=0.0, oom=0, fail=0))
        cpu = c.get("user_s", 0) + c.get("sys_s", 0)
        e["n"] += 1
        e["cpu"] += cpu
        e["wall"] += c.get("wall_s", 0)
        e["peak"] = max(e["peak"], max(c.get("cgroup_sampled_peak_bytes", 0), c.get("peak_anon_bytes", 0)) / 2 ** 30)
        e["oom"] += int(c.get("oom_kill", 0) > 0 or c.get("watchdog_kill", 0) > 0)
        e["fail"] += int(c.get("exit", 0) != 0)
        src = open(os.path.join(out, "src", *m.split(".")) + ".lean").read()
        if k == "coef":
            conj = src.count("theorem c_")
            pairs = len(PAIR.findall(src))
            coef_rows.append([float(conj), float(pairs)])
            coef_y.append(cpu)
            e.setdefault("conj", 0)
            e.setdefault("pairs", 0)
            e["conj"] += conj
            e["pairs"] += pairs
        if k == "lin":
            lin_conj += src.count("theorem ")
            lin_cpu += cpu
    res = dict(kinds=per, total_cpu_s=sum(e["cpu"] for e in per.values()),
               total_wall_s=sum(e["wall"] for e in per.values()), modules=sum(e["n"] for e in per.values()))
    if len(coef_rows) >= 3:
        a = lstsq(coef_rows, coef_y)
        res["coef_fit"] = dict(c0=a[0], per_conj=a[1], per_pair=a[2])
    if lin_conj:
        res["lin_per_conj_cpu"] = lin_cpu / lin_conj
    # the order-2 estimate
    if opt("order2", ""):
        o2 = json.load(open(opt("order2", "")))
        cnt = o2["counts"]
        M = o2["M"]
        f = res["coef_fit"]
        mul = cnt["mul"]
        pairs_max = 455                                  # pairs of a degree-3 product in 6 variables (upper bound)
        group = 18
        kinds = {}
        if opt("samples", ""):
            import pickle
            kinds = pickle.load(open(opt("samples", ""), "rb"))["kinds"]
        ncoef = kinds.get("coef", mul * M)
        coef_cpu = ncoef / group * f["c0"] + ncoef * f["per_conj"] + mul * pairs_max * f["per_pair"]
        # scales (dU, rescales, rounded constants), sums and affine blocks, one conjunct per coefficient
        lin_n = cnt["dU"] + cnt["rescale"] + kinds.get("add", 0) + kinds.get("aff", 0) + kinds.get("scale", 0)
        lin_cpu_est = lin_n * res.get("lin_per_conj_cpu", 0)
        o2probe = {}
        if opt("o2log", ""):
            for t in ("base", "ramp", "tail"):
                c = cost(opt("o2log", "") + "_%s.cost" % t)
                tc = re.findall(r"type checking took ([0-9.]+)(m?s)", open(opt("o2log", "") + "_%s.out" % t).read())
                ks = (float(tc[-1][0]) / (1000 if tc[-1][1] == "ms" else 1)) if tc else 0.0
                o2probe[t] = dict(cpu=c.get("user_s", 0) + c.get("sys_s", 0), kernel_s=ks,
                                  peak_gb=max(c.get("cgroup_sampled_peak_bytes", 0), c.get("peak_anon_bytes", 0)) / 2 ** 30)
        # a grouped block costs about its probe's type checking (the literals' load included: an upper bound)
        ramp_cpu = cnt["ramp"] * o2probe.get("ramp", {}).get("kernel_s", 0)
        tail_cpu = cnt["tail"] * o2probe.get("tail", {}).get("kernel_s", 0)
        pin_cpu = cnt["pin"] * o2probe.get("tail", {}).get("kernel_s", 0)   # a pin ~ the tail block's candPinOk
        rad_cpu = mul * per.get("rad", {}).get("cpu", 0) / max(1, per.get("rad", {}).get("n", 1)) / 2
        est = dict(coef_cpu_h=coef_cpu / 3600, lin_cpu_h=lin_cpu_est / 3600, ramp_cpu_h=ramp_cpu / 3600,
                   tail_cpu_h=tail_cpu / 3600, pin_cpu_h=pin_cpu / 3600, rad_cpu_h=rad_cpu / 3600)
        est["total_cpu_h"] = sum(est.values())
        est["blocks"] = dict(coef=ncoef, lin=lin_n, ramp=cnt["ramp"], tail=cnt["tail"], pin=cnt["pin"], products=mul)
        est["assumptions"] = ("estimated: products x %d coefficients in groups of %d, <= %d pairs each, priced by the "
                              "production fit; scales/sums at the production's per-conjunct linear cost; ramp, tail, "
                              "pin at the full-size order-2 probes' type-checking time (upper bound: the literals' load included)" % (M, group, pairs_max))
        res["order2_estimate"] = est
        res["order2_probes"] = o2probe
    js = json.dumps(res, indent=1)
    print(js)
    if opt("json", ""):
        open(opt("json", ""), "w").write(js)


if __name__ == "__main__":
    main()
