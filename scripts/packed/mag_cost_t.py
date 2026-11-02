#!/usr/bin/env python3
"""MAG option 2: the measured cost of one torus by the packed route on truncated memos, against the gate's route.

A theorem's cost is the cost of the modules in its import closure inside the scratch packages (`MagP.*` in the
gate's package, `MagT.*` in option 2's; core and Mathlib modules are not followed: they are built once for every
route). For each module the last `built` row of the run ledgers counts (columns of `run_packed.py`: module, user s,
sys s, wall, max RSS kB, cgroup peak bytes, exit, kind, kernel s, cap). The gate's modules with no `built` row
(receipts overwritten by a reuse check, as in `mag_cost.py`) are estimated: an advice book at the measured mean of
the advice books, any other module at 5 CPU-s; they are counted and listed.

Prints, for the gate's theorem `MagP.PK.Main` and for option 2's `MagT.PK.Main`: the modules and CPU per stage,
the largest charged peak, and every module of the closure built under a cap above 4 GB or with a charged peak above
4 GB (the 8 GB exceptions).
Usage: python3 -I scripts/packed/mag_cost_t.py --gate LEDGER... --opt2 LEDGER... [--pkg1 DIR] [--pkg2 DIR]
       [--json OUT]
"""
import json
import os
import re
import sys

STAGES = [
    ("MAG's data: advice books", r"^MagP\.Data\.Adv"),
    ("MAG's data: embedding, witnesses, certificate", r"^MagP\.Data\."),
    ("MAG's landed checks", r"^MagP\.PK\.Landed"),
    ("jet literal, bridge, route witness", r"^MagP\.(Jet|JetBridge|WitnessP)$"),
    ("Low chain (gate, data box)", r"^MagP\.Jet\.Low\."),
    ("Low chain on the small box", r"^MagT\.Jet\.LowT\."),
    ("Full chain", r"^MagP\.Jet\.Full\."),
    ("packed data, fronts (gate)", r"^MagP\.PK\.(Data|Format|Front)"),
    ("packed data, fronts (option 2)", r"^MagT\.PK\.(Data|Front)"),
    ("Gram (gate: entries)", r"^MagP\.PK\.Gram\.E"),
    ("Gram (gate: core, defect)", r"^MagP\.PK\.Gram"),
    ("Gram on the small box", r"^MagT\.PK\.Gram"),
    ("torsion (gate)", r"^MagP\.PK\.TorsJ"),
    ("torsion on the small box", r"^MagT\.PK\.TorsJ"),
    ("frames (gate)", r"^MagP\.PK\.FramesJ"),
    ("frames on the small box", r"^MagT\.PK\.FramesJ"),
    ("invariance, energy (gate)", r"^MagP\.PK\.(InvJ|EnJ)"),
    ("invariance, energy (option 2)", r"^MagT\.PK\.(InvJ|EnJ)"),
    ("assembly and statement", r"^Mag[PT]\.PK\.(Asm|Main)"),
]
SMALL_EST = 5.0


def ledger_rows(paths):
    rows = {}
    for p in paths:
        for line in open(p):
            f = line.rstrip("\n").split("\t")
            if len(f) >= 10 and f[7] == "built" and f[6] == "0":
                # the sampler can miss the charge of a short process (`?`): counted as 0, listed apart
                rows[f[0]] = dict(cpu=float(f[1]) + float(f[2]), peak=int(f[5]) if f[5].isdigit() else 0,
                                  cap=f[9], ledger=p, nopeak=not f[5].isdigit())
    return rows


def closure(top, roots):
    def path(m):
        r = m.split(".")[0]
        return os.path.join(roots[r], *m.split(".")) + ".lean" if r in roots else None
    seen, todo = set(), [top]
    while todo:
        m = todo.pop()
        if m in seen or path(m) is None:
            continue
        seen.add(m)
        todo += re.findall(r"^(?:public )?import ([\w.]+)", open(path(m), encoding="utf-8").read(), re.M)
    return seen


def cost(top, roots, rows, adv_mean):
    mods = closure(top, roots)
    est, per = [], {}
    for m in mods:
        if m in rows:
            per[m] = rows[m]
        else:
            per[m] = dict(cpu=adv_mean if m.startswith("MagP.Data.Adv") else SMALL_EST, peak=0, cap="-", ledger="")
            est.append(m)
    out, seen = [], set()
    for name, rx in STAGES:
        ms = sorted(m for m in mods if re.match(rx, m) and m not in seen)
        seen |= set(ms)
        if ms:
            out.append(dict(stage=name, modules=len(ms), cpu_s=round(sum(per[m]["cpu"] for m in ms), 1),
                            peak_gb=round(max(per[m]["peak"] for m in ms) / 1e9, 2),
                            est=sum(1 for m in ms if m in est)))
    rest = sorted(mods - seen)
    if rest:
        out.append(dict(stage="other", modules=len(rest), cpu_s=round(sum(per[m]["cpu"] for m in rest), 1),
                        peak_gb=round(max(per[m]["peak"] for m in rest) / 1e9, 2), est=0, names=rest[:5]))
    big = sorted(m for m in mods if per[m]["cap"] not in ("4G", "-") or per[m]["peak"] > 4 * 2 ** 30)
    nopeak = sorted(m for m in mods if per[m].get("nopeak"))
    return dict(top=top, modules=len(mods), cpu_s=round(sum(per[m]["cpu"] for m in mods), 1), no_peak=nopeak,
                peak_gb=round(max(per[m]["peak"] for m in mods) / 1e9, 2), stages=out, estimated=sorted(est),
                over_4G=[dict(module=m, cap=per[m]["cap"], peak_gb=round(per[m]["peak"] / 1e9, 2)) for m in big])


def show(r):
    print("== %s: %d modules, %.0f CPU-s (%.2f CPU-h), largest charged peak %.2f GB" % (
        r["top"], r["modules"], r["cpu_s"], r["cpu_s"] / 3600, r["peak_gb"]))
    print("%-48s %6s %9s %7s %4s" % ("stage", "mods", "CPU-s", "peakGB", "est"))
    for s in r["stages"]:
        print("%-48s %6d %9.1f %7.2f %4d" % (s["stage"], s["modules"], s["cpu_s"], s["peak_gb"], s["est"]))
    print("estimated (no built row): %d %s" % (len(r["estimated"]), r["estimated"]))
    print("charged peak not sampled (short processes): %d" % len(r["no_peak"]))
    print("built above the 4 GB cap or charged above 4 GiB: %d %s" % (
        len(r["over_4G"]), [(x["module"], x["cap"], x["peak_gb"]) for x in r["over_4G"]]))


def main():
    argv = sys.argv[1:]

    def opt(k, d=None):
        return argv[argv.index(k) + 1] if k in argv else d

    def group(k):
        if k not in argv:
            return []
        i, out = argv.index(k) + 1, []
        while i < len(argv) and not argv[i].startswith("--"):
            out.append(argv[i])
            i += 1
        return out
    pkg1, pkg2 = opt("--pkg1", ".lake/mag-packed/pkg"), opt("--pkg2", ".lake/mag-packed/pkg2")
    gate, opt2 = ledger_rows(group("--gate")), ledger_rows(group("--opt2"))
    adv = [r["cpu"] for m, r in gate.items() if m.startswith("MagP.Data.Adv")]
    adv_mean = sum(adv) / len(adv)
    rows = dict(gate)
    rows.update({m: r for m, r in opt2.items() if m.startswith("MagT.")})
    g = cost("MagP.PK.Main", {"MagP": pkg1}, gate, adv_mean)
    t = cost("MagT.PK.Main", {"MagP": pkg1, "MagT": pkg2}, rows, adv_mean)
    print("advice-book estimate: %.1f CPU-s (mean of %d measured)" % (adv_mean, len(adv)))
    show(g)
    show(t)
    shared = closure("MagP.PK.Main", {"MagP": pkg1}) & closure("MagT.PK.Main", {"MagP": pkg1, "MagT": pkg2})
    print("gate modules shared by both closures: %d" % len(shared))
    if opt("--json"):
        json.dump(dict(gate=g, opt2=t, shared=len(shared), adv_mean=adv_mean), open(opt("--json"), "w"), indent=1)


if __name__ == "__main__":
    main()
