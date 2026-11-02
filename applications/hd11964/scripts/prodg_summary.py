#!/usr/bin/env python3
"""HD11964-PROD-G: summary of the high-precision F - G ranges against kamx-redmass's float figures (Apache-2.0).

Inputs: `prod2_hp.py --obs` outputs obs-cK.json.gz (one per cell of the fitted plan, K = 0..49; the `obs` block:
per planet the ranges FmL, GmL, FmG with lo/hi at 2^-OUTB, l1, rem, c0) and `cover2_obs.py`'s per-cell records
(OUT.jsonl, float64: the same quantities, and eta).  Per cell and planet it reports the deviation of the high-precision
bounds from the float ones (relative to the float width; also with the float remainder estimate in place of the
producer's, which isolates the exact parts l1 and c0), and the margins of `cover2_obs.summary` with the
high-precision ranges and the float eta:

    margin = d_obs / max_p (eta_p T + width(F_p - G_p)),   d_obs = 2e-3 - eps,  eps = 2.73e-4,

globally (eta and the range taken over all cells, as `cover2_obs.summary`'s margin_bound) and per cell.
Usage: python3 -I prodg_summary.py --dir=DIR --float=obs-k0.2-d2e-3.jsonl [--out=F.json]
"""
import glob
import gzip
import json
import os
import sys
from fractions import Fraction

T_UNITS = 6741.897250789139          # cover2.T_UNITS (1e3 yr)
D_REG, EPS = 2e-3, 2.73e-4


def opt(name, default):
    return next((x.split("=", 1)[1] for x in sys.argv if x.startswith("--%s=" % name)), default)


def main():
    d = opt("dir", ".")
    flt = {}
    for line in open(opt("float", "")):
        r = json.loads(line)
        flt[r["id"]] = r
    rows = []
    for f in sorted(glob.glob(os.path.join(d, "obs-c*.json.gz")), key=lambda p: int(p.split("-c")[-1][:-8])):
        with gzip.open(f, "rt") as fh:
            res = json.load(fh)
        K = res["cell"]["index"]
        ob = res["obs"]
        rec = dict(cell=K, grid=res["grid"], planets={})
        for p in ("c", "b"):
            hp, fp = ob["planets"][p], flt[K]["planets"][p]
            ent = dict(eta_float=fp["eta"])
            for key in ("FmL", "GmL", "FmG"):
                h, g = hp[key], fp[key]
                sc = Fraction(1, 2 ** int(h["scale"].split("^-")[1]))
                lo, hi = Fraction(h["lo"]) * sc, Fraction(h["hi"]) * sc
                w = g["bound"][1] - g["bound"][0]
                sp = h["l1"] - abs(h["c0"]) + g["rem"]          # the exact parts with the float remainder
                same = max(abs(h["c0"] - sp - g["bound"][0]), abs(h["c0"] + sp - g["bound"][1])) / w
                ent[key] = dict(lo=float(lo), hi=float(hi), lo_exact=[h["lo"], h["scale"]], dev_rel_same_rem=same,
                                hi_exact=[h["hi"], h["scale"]], width=float(hi - lo),
                                float_lo=g["bound"][0], float_hi=g["bound"][1],
                                dev_rel=max(abs(float(lo) - g["bound"][0]), abs(float(hi) - g["bound"][1])) / w,
                                l1=h["l1"], rem=h["rem"], c0=h["c0"], float_l1=g["l1"], float_rem=g["rem"],
                                float_c0=g["c0"])
            ent["checks"] = hp["checks"]
            rec["planets"][p] = ent
        rows.append(rec)
    d_obs = D_REG - EPS
    S = {}
    for p in ("c", "b"):
        P = [r["planets"][p] for r in rows]
        S[p] = dict(eta=max(x["eta_float"] for x in P),
                    **{key: dict(lo=min(x[key]["lo"] for x in P), hi=max(x[key]["hi"] for x in P),
                                 dev_rel_max=max(x[key]["dev_rel"] for x in P),
                                 dev_rel_same_rem_max=max(x[key]["dev_rel_same_rem"] for x in P),
                                 worst_dev_cell=max(rows, key=lambda r: r["planets"][p][key]["dev_rel"])["cell"])
                       for key in ("FmL", "GmL", "FmG")},
                    chart_action_err_max=max(x["checks"]["chart_action_err"] for x in P),
                    closed_form_err_max=max(x["checks"]["closed_form_err"] for x in P))
        for key in ("FmL", "GmL", "FmG"):
            S[p][key]["width"] = S[p][key]["hi"] - S[p][key]["lo"]
    margin_obs = d_obs / max(S[p]["eta"] * T_UNITS + S[p]["FmG"]["width"] for p in S)
    margin_base = D_REG / max(S[p]["eta"] * T_UNITS + S[p]["FmL"]["width"] for p in S)
    local = []
    for r in rows:
        m = d_obs / max(r["planets"][p]["eta_float"] * T_UNITS + r["planets"][p]["FmG"]["width"] for p in ("c", "b"))
        local.append((m, r["cell"]))
    res = dict(cells=len(rows), d_obs=d_obs, eps=EPS, region_d=D_REG, T_units=T_UNITS, planets=S,
               margin_bound_obs=margin_obs, margin_bound_base=margin_base,
               margin_local_obs_min=min(local), per_cell=rows)
    print(json.dumps({k: v for k, v in res.items() if k != "per_cell"}, indent=1))
    out = opt("out", "")
    if out:
        with open(out, "w") as fh:
            json.dump(res, fh, indent=1)


if __name__ == "__main__":
    main()
