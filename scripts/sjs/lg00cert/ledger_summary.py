#!/usr/bin/env python3
"""LG00-CERT: summary of a shard-run ledger (run_shards.py): CPU time and peak memory by directory, the heaviest
modules, and every module above 6.2 GB.  Usage: python3 -I ledger_summary.py LEDGER.tsv"""
import sys, collections


def main():
    rows = []
    for l in open(sys.argv[1]):
        f = l.rstrip("\n").split("\t")
        if len(f) < 7:
            continue
        try:
            rows.append((f[0], float(f[1]), float(f[2]), int(f[4]) * 1024, f[6]))
        except ValueError:
            rows.append((f[0], 0.0, 0.0, 0, f[6]))
    by = collections.defaultdict(lambda: [0, 0.0, 0.0, 0])
    for m, u, s, r, e in rows:
        d = m.split(".")[2] if m.count(".") >= 3 else m
        b = by[d]
        b[0] += 1
        b[1] += u
        b[2] += s
        b[3] = max(b[3], r)
    tu = sum(r[1] for r in rows)
    ts = sum(r[2] for r in rows)
    print("modules %d (failed %d); CPU %.2f h (user %.2f h, system %.2f h); peak RSS %.2f GB" % (
        len(rows), sum(1 for r in rows if r[4] != "0"), (tu + ts) / 3600, tu / 3600, ts / 3600,
        max((r[3] for r in rows), default=0) / 1e9))
    print("%-10s %6s %9s %9s %8s" % ("dir", "mods", "user h", "sys h", "max GB"))
    for d, (n, u, s, r) in sorted(by.items(), key=lambda x: -x[1][1]):
        print("%-10s %6d %9.2f %9.2f %8.2f" % (d, n, u / 3600, s / 3600, r / 1e9))
    print("heaviest (user s):")
    for m, u, s, r, e in sorted(rows, key=lambda x: -x[1])[:8]:
        print("  %-40s %8.1f s %6.2f GB exit %s" % (m, u, r / 1e9, e))
    over = [r for r in rows if r[3] > 6.2e9]
    print("above 6.2 GB: %d %s" % (len(over), [r[0] for r in over]))


if __name__ == "__main__":
    main()
