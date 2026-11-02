#!/usr/bin/env python3
"""MAG-PACKED-GATE: the measured cost of the MAG packed route by stage, from the run harness's ledgers
(`run_packed.py` / `mag_run.py`: module, user s, sys s, wall, max RSS kB, cgroup peak bytes, exit, kind, ...).

The last row of each module counts (a re-run replaces an earlier failure). Stages, by module name:
  data (MAG's certificate: advice books / other data), jet literal and bridge, witness, chain ledgers, chain blocks,
  chain data and assembly, the packed stages (Gram, torsion, frames, invariance, energy), MAG's landed checks, the
  assembly (`Asm.*`, `Main`).
With `--pkg DIR`, only the modules the package now has count (a regenerated tree leaves old names in older
ledgers). Failed attempts (a module's receipt `LOGDIR/<module>.log.time` in a run whose ledger has no `built` row
for it: OOM kills, elaboration errors) are summed separately, as development overhead, not route cost.
Usage: python3 -I scripts/packed/mag_cost.py LEDGER.tsv... [--pkg DIR] [--json OUT]
"""
import glob
import json
import os
import re
import sys

STAGES = [
    ("data: advice books", r"^MagP\.Data\.Adv"),
    ("data: other (embedding, witnesses, certificate)", r"^MagP\.Data\."),
    ("jet literal and bridge", r"^MagP\.(Jet|JetBridge)$"),
    ("route witness (packed claims)", r"^MagP\.WitnessP$"),
    ("Low chain: ledger", r"^MagP\.Jet\.Low\.Led\d+$"),
    ("Low chain: blocks", r"^MagP\.Jet\.Low\.B\d+$"),
    ("Low chain: book, data, chain", r"^MagP\.Jet\.Low\."),
    ("Full chain: ledger", r"^MagP\.Jet\.Full\.Led\d+$"),
    ("Full chain: blocks", r"^MagP\.Jet\.Full\.B\d+$"),
    ("Full chain: book, data, chain", r"^MagP\.Jet\.Full\."),
    ("packed data (memos, books, fronts)", r"^MagP\.PK\.(Data|Format|Front)"),
    ("packed Gram", r"^MagP\.PK\.Gram"),
    ("packed torsion on the jet", r"^MagP\.PK\.TorsJ"),
    ("packed frames", r"^MagP\.PK\.FramesJ"),
    ("packed invariance", r"^MagP\.PK\.InvJ"),
    ("packed energy", r"^MagP\.PK\.EnJ"),
    ("landed checks (both routes)", r"^MagP\.PK\.Landed"),
    ("assembly and statement", r"^MagP\.PK\.(Asm|Main)"),
]


def main():
    argv = sys.argv[1:]
    out_json = argv[argv.index("--json") + 1] if "--json" in argv else None
    pkg = argv[argv.index("--pkg") + 1] if "--pkg" in argv else None
    paths = [a for a in argv if not a.startswith("--") and a not in (out_json, pkg)]
    rows, fails = {}, []
    for p in paths:
        built = set()
        for line in open(p):
            f = line.rstrip("\n").split("\t")
            if len(f) >= 8 and f[7] == "built":
                built.add(f[0])
                rows[f[0]] = dict(cpu=float(f[1]) + float(f[2]), wall=f[3], rss=int(f[4]), peak=int(f[5]),
                                  exit=int(f[6]))
        for t in glob.glob(os.path.join(os.path.dirname(p), "*.log.time")):
            m = os.path.basename(t)[:-len(".log.time")]
            if m not in built:
                txt = open(t).read()
                cpu = sum(float(x) for x in re.findall(r"(?:User|System) time \(seconds\): ([0-9.]+)", txt))
                fails.append(dict(module=m, run=os.path.basename(os.path.dirname(p)), cpu_s=cpu,
                                  oom="oom_kill 0" not in txt))
    if pkg:
        have = {os.path.relpath(f, pkg)[:-5].replace(os.sep, ".")
                for f in glob.glob(os.path.join(pkg, "MagP", "**", "*.lean"), recursive=True)}
        have |= {os.path.relpath(f, pkg)[:-5].replace(os.sep, ".") for f in glob.glob(os.path.join(pkg, "MagP",
                                                                                               "*.lean"))}
        missing = sorted(have - set(rows))
        rows = {m: r for m, r in rows.items() if m in have}
        if missing:
            print("modules of the package with no built row: %d (%s)" % (len(missing), missing[:5]))
    out, seen = [], set()
    for name, rx in STAGES:
        ms = [m for m in rows if re.match(rx, m) and m not in seen]
        seen |= set(ms)
        if not ms:
            continue
        cpu = sum(rows[m]["cpu"] for m in ms)
        peak = max(rows[m]["peak"] for m in ms)
        top = max(ms, key=lambda m: rows[m]["cpu"])
        out.append(dict(stage=name, modules=len(ms), cpu_s=round(cpu, 1), peak_gb=round(peak / 1e9, 2),
                        failed=sum(1 for m in ms if rows[m]["exit"] != 0), slowest=top,
                        slowest_cpu_s=round(rows[top]["cpu"], 1)))
    rest = [m for m in rows if m not in seen]
    if rest:
        out.append(dict(stage="other", modules=len(rest), cpu_s=round(sum(rows[m]["cpu"] for m in rest), 1),
                        peak_gb=round(max(rows[m]["peak"] for m in rest) / 1e9, 2), failed=0, slowest=rest[0],
                        slowest_cpu_s=0))
    tot = sum(r["cpu_s"] for r in out)
    route = sum(r["cpu_s"] for r in out if not r["stage"].startswith("data") and "landed" not in r["stage"])
    print("%-48s %6s %9s %7s %6s  %s" % ("stage", "mods", "CPU-s", "peakGB", "fail", "slowest"))
    for r in out:
        print("%-48s %6d %9.1f %7.2f %6d  %s (%.1f s)" % (r["stage"], r["modules"], r["cpu_s"], r["peak_gb"],
                                                        r["failed"], r["slowest"], r["slowest_cpu_s"]))
    print("total %.1f CPU-s (%.2f CPU-h); the packed route without MAG's data and the landed checks: %.1f CPU-s "
          "(%.2f CPU-h)" % (tot, tot / 3600, route, route / 3600))
    fcpu = sum(f["cpu_s"] for f in fails)
    print("failed attempts (overhead, not route cost): %d receipts, %d OOM-killed, %.1f CPU-s (%.2f CPU-h)" % (
        len(fails), sum(f["oom"] for f in fails), fcpu, fcpu / 3600))
    if out_json:
        json.dump(dict(stages=out, total_cpu_s=tot, route_cpu_s=route, modules=len(rows),
                       failed_attempts=dict(receipts=len(fails), oom=sum(f["oom"] for f in fails), cpu_s=fcpu)),
                  open(out_json, "w"), indent=1)


if __name__ == "__main__":
    main()
