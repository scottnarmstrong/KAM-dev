#!/usr/bin/env python3
"""Propose individual column scales from inverse row maxima in watch.py reports."""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import axes
from axes import need, sha


def merge(paths, digest, method, through=None):
    """Combine the per-column maxima. Separated intervals are allowed unless requested."""
    windows, use = [], set()
    sources = None
    rows = [(0., 0)]*12
    b = 0.
    key = "C" if method == "direct" else "G"
    for path in paths:
        data = json.loads(path.read_text(encoding="ascii"))
        a, z = data["start"], data["stop"]
        need(data["axes"] == digest and data["side"] in ("F", "B") and
             re.fullmatch("[0-9a-f]{64}", data["snapshots"]), "different axes or invalid pilot")
        need(isinstance(a, int) and isinstance(z, int) and 0 <= a < z <= 10**10
             and data["vertices"] == 4*(z-a)+1, "bad window")
        if sources is None:
            sources = data["build"]["sources"]
        need(data["build"]["sources"] == sources, "inconsistent monitor sources")
        use.add((data["side"], data["snapshots"], sources["watch.cpp"]))
        windows.append((a, z))
        need(data["mode"] in ("both", method), "missing requested inverse rows")
        measurements = data["rows"][method]
        need(len(measurements) == 12, "wrong row count")
        for r in measurements+[data["peaks"]["B"], data["peaks"][key]]:
            need(0 < r["value"] < math.inf and isinstance(r["quarter"], int)
                 and 4*a <= r["quarter"] <= 4*z, "invalid peak")
        need(max(r["value"] for r in measurements) == data["peaks"][key]["value"], "wrong max")
        for i, r in enumerate(measurements):
            if r["value"] > rows[i][0] or (r["value"] == rows[i][0] and r["quarter"] < rows[i][1]):
                rows[i] = (r["value"], r["quarter"])
        b = max(b, data["peaks"]["B"]["value"])
    need(len(use) == 1, "missing or mixed reports")
    side, source, code = use.pop()
    windows.sort()
    need(all(a[1] <= z[0] for a, z in zip(windows, windows[1:])), "overlap")
    span = sum(z-a for a, z in windows)
    contiguous = windows[0][0] == 0 and windows[-1][1] == span
    if through is not None:
        need(contiguous and windows[-1][1] == through, "missing or extra intervals")
    return dict(axes=digest, side=side, snapshots=source, monitor=code, method=method,
                intervals=len(windows), years_scanned=span, contiguous_from_epoch=contiguous,
                B=b, C=max(t[0] for t in rows), rows=[dict(value=x, quarter=q) for x, q in rows])


def rebalance(path, reports, method, cap, floor=0, through=None):
    """Before rounding use s[j] = max(floor, U[j])/cap, U[j] = peak row j of Y^-1."""
    need(cap > 0 and floor >= 0, "invalid inverse target")
    basis, digest = axes.load(path)
    stats = merge(reports, digest, method, through)
    factors = [Fraction(max(floor, r["value"]))/cap for r in stats["rows"]]
    scaled = [round(x*factors[i % 12]) for i, x in enumerate(basis)]
    proposal = "".join(" ".join(map(str, scaled[j:j+12]))+"\n" for j in range(0, 144, 12))
    raw = proposal.encode("ascii")
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp)/"candidate.txt"
        f.write_bytes(raw)
        axes.load(f)
    stats.update(cap=cap, floor=floor, factors=list(map(float, factors)),
                 proposal=hashlib.sha256(raw).hexdigest())
    need(sha(path) == digest, "changed basis")
    return stats, raw


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--axes", type=Path, required=True)
    parser.add_argument("--reports", type=Path, required=True, help="directory of job JSON files")
    parser.add_argument("--method", choices=("direct", "form"), default="direct")
    parser.add_argument("--cap", type=int, required=True)
    parser.add_argument("--floor", type=int, default=0)
    parser.add_argument("--through", type=int, help="require full coverage from zero to this year")
    parser.add_argument("--out", type=Path, required=True)
    a = parser.parse_args()
    reports = sorted(a.reports.glob("*.json"))
    report, basis = rebalance(a.axes, reports, a.method, a.cap, a.floor, a.through)
    with a.out.open("xb") as f:
        f.write(basis)
    print("New rounded proposal only. Repeat the diagnostics on it.", file=sys.stderr)
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
