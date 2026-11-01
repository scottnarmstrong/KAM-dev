#!/usr/bin/env python3
"""HD-LAYER: extrapolate the measured slice to one cell and to the cover (untrusted tooling; every output is an
*estimate* built on the measured receipts).

  python3 -I extrapolate.py PLAN_DIR LOG_DIR CENSUS.json [--json=OUT] [--scenario=NAME:M:PRODUCTS:PAIRS ...]

Model. A product-coefficient probe costs CPU = c0 + cn * (nodes held) + cp * (pair products) (least squares over the
measured `coef` probes; kernel time likewise). The other blocks (sums, affine, scalings, candidates, remainders,
witnesses, bound) are counted per output coefficient of a model and charged at their measured average per
coefficient. A cell at order N has `total_mul` two-angle jet products and `total_pairs` monomial pairs
(`applications/hd11964/validation/product-census.json`, the phase-1 census); each product has M outputs; the
slice's grouping ratios (nodes per probe, outputs per probe) are kept. Apache-2.0.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import run_plan as RP  # noqa: E402


def lstsq(rows, ys):
    """Least squares for 3 unknowns by the normal equations (no numpy needed)."""
    n = len(rows[0])
    A = [[sum(r[i] * r[j] for r in rows) for j in range(n)] for i in range(n)]
    b = [sum(r[i] * y for r, y in zip(rows, ys)) for i in range(n)]
    for i in range(n):                                  # Gauss-Jordan
        p = max(range(i, n), key=lambda k: abs(A[k][i]))
        A[i], A[p], b[i], b[p] = A[p], A[i], b[p], b[i]
        for k in range(n):
            if k != i and A[i][i]:
                f = A[k][i] / A[i][i]
                A[k] = [a - f * c for a, c in zip(A[k], A[i])]
                b[k] -= f * b[i]
    return [b[i] / A[i][i] for i in range(n)]


def main():
    pdir, log, census = sys.argv[1], sys.argv[2], sys.argv[3]
    P = json.load(open(os.path.join(pdir, "plan.json")))
    plan, summ = P["plan"], P["summary"]
    cen = json.load(open(census))
    M = summ["M"]
    coef = []
    other = {}
    for p in plan:
        c = RP.parse(log, p["name"])
        if c is None or not c["ok"]:
            continue
        cpu = c["user_s"] + c["sys_s"]
        if p["kind"] == "coef":
            coef.append((p["nodes"], p["pairs"], len(p["outputs"]), cpu, c["kernel_s"] or 0,
                         (c["cgroup_sampled_peak_bytes"] or 0) / 1e9))
        else:
            o = other.setdefault(p["kind"], dict(n=0, cpu=0.0, kernel=0.0))
            o["n"] += 1
            o["cpu"] += cpu
            o["kernel"] += c["kernel_s"] or 0
    rows = [(1.0, n, q) for n, q, _, _, _, _ in coef]
    fc = lstsq(rows, [x[3] for x in coef])
    fk = lstsq(rows, [x[4] for x in coef])
    pairs = sum(x[1] for x in coef)
    outs = sum(x[2] for x in coef)
    nodes = sum(x[0] for x in coef)
    cpu = sum(x[3] for x in coef)
    ker = sum(x[4] for x in coef)
    res = dict(measured=dict(coef_probes=len(coef), pairs=pairs, outputs=outs, nodes=nodes, cpu_s=cpu, kernel_s=ker,
                             peak_gb=max([x[5] for x in coef] + [0]),
                             per_pair_cpu=cpu / max(pairs, 1), per_pair_kernel=ker / max(pairs, 1),
                             fit_cpu=dict(c0=fc[0], per_node=fc[1], per_pair=fc[2]),
                             fit_kernel=dict(c0=fk[0], per_node=fk[1], per_pair=fk[2]), other=other))
    # the slice's non-product blocks, per output coefficient of the models they act on
    nmodels_lin = sum(1 for p in plan if p["kind"] == "lin" for _ in range(p.get("ops", 0))) / max(M, 1)
    lin_cpu = other.get("lin", {}).get("cpu", 0.0)
    lin_ker = other.get("lin", {}).get("kernel", 0.0)
    nprod_slice = len({p["prod"] for p in plan if p["kind"] in ("coef", "coef0")})
    fixed_cpu = sum(o["cpu"] for k, o in other.items() if k not in ("lin", "attack"))
    fixed_ker = sum(o["kernel"] for k, o in other.items() if k not in ("lin", "attack"))
    est = {}
    # extra scenarios: --scenario=name:M:total_mul:total_pairs (e.g. the order-2 identity form, 88 dense products)
    for sc in [x.split("=", 1)[1] for x in sys.argv if x.startswith("--scenario=")]:
        nm, Mo, tm, tp = sc.split(":")
        cen[nm] = dict(M=int(Mo), total_mul=int(tm), total_pairs=int(tp))
    for order, c in sorted(cen.items()):
        Mo = c["M"]
        tp, tm = c["total_pairs"], c["total_mul"]
        # products: per-pair and per-node costs at the slice's nodes-per-pair ratio
        nodes_o = tp * nodes / max(pairs, 1)
        cpu_prod = fc[0] * (len(coef) * tp / max(pairs, 1)) + fc[1] * nodes_o + fc[2] * tp
        ker_prod = fk[0] * (len(coef) * tp / max(pairs, 1)) + fk[1] * nodes_o + fk[2] * tp
        # linear blocks and the per-product fixed blocks scale with the number of products and outputs
        scale_lin = (tm * Mo) / max(nprod_slice * M, 1)
        scale_fix = tm / max(nprod_slice, 1)
        cpu_cell = cpu_prod + lin_cpu * scale_lin + fixed_cpu * scale_fix
        ker_cell = ker_prod + lin_ker * scale_lin + fixed_ker * scale_fix
        est[order] = dict(M=Mo, total_pairs=tp, total_mul=tm, cell_cpu_h=cpu_cell / 3600, cell_kernel_h=ker_cell / 3600,
                          cover_cpu_h=[50 * cpu_cell / 3600, 200 * cpu_cell / 3600],
                          cover_kernel_h=[50 * ker_cell / 3600, 200 * ker_cell / 3600],
                          processes_per_cell=len(coef) * tp / max(pairs, 1) + other.get("lin", {}).get("n", 0) *
                          scale_lin + sum(o["n"] for k, o in other.items() if k not in ("lin", "attack")) * scale_fix)
    res["estimated"] = est
    print(json.dumps(res, indent=1))
    out = next((x.split("=", 1)[1] for x in sys.argv if x.startswith("--json=")), "")
    if out:
        json.dump(res, open(out, "w"), indent=1)


if __name__ == "__main__":
    main()
