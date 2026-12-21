#!/usr/bin/env python3
"""Check the source and dependency fingerprints for the correlated region, without running Lean."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys

FOLDER = Path(__file__).resolve().parent
NATIVE = FOLDER.parent
sys.path[:0] = [str(FOLDER), str(NATIVE/"recorded"), str(NATIVE)]
import reconstruct
import replay
from engine import need, sha


def record():
    path = NATIVE/"recorded/receipt.json"
    app = NATIVE.parent/"validated"
    base = json.loads(path.read_text(encoding="utf-8"))
    need(base["blocks_each_way"] == 400, "expected the full million-year record")
    files = reconstruct.sources(app, 400)
    deps = reconstruct.dependencies(app, files)
    need(deps == base["dependencies"], "different project dependencies")
    decisions = reconstruct.verify(base, files)
    name, src = replay.source(400)
    need((FOLDER/"Region1000000.lean.in").read_bytes() == src.encode("utf-8"), "different proof")
    align = "SJSUNative/Alignment.lean"
    extra = {align: (NATIVE/align).read_text(encoding="utf-8"), reconstruct.lean(name): src}
    extra_deps = reconstruct.dependencies(app, {**files, **extra})
    claims = ["physical", "exampleOrbit", "volume"]
    names = [name+"."+tag for tag in claims]
    assumptions = [*decisions, replay.EXTRA]
    # Lean prints the dependencies of Through1000000 before the alignment check.
    lines = ["propext", "Classical.choice", "Quot.sound", *sorted(decisions), replay.EXTRA]
    body = ",\n ".join(lines)
    report = "".join(f"'{label}' depends on axioms: [{body}]\n" for label in names)
    replay.reports(report, name, claims, set(base["standard_axioms"]) | set(assumptions))
    return dict(orbit_receipt_sha256=sha(path), extra_sources=reconstruct.fingerprints(extra),
                extra_dependencies={k: v for k, v in extra_deps.items() if k not in deps},
                years_each_way=1000000, decisions_per_claim=len(assumptions),
                extra_decision=replay.EXTRA, claims=names,
                print_axioms_sha256=hashlib.sha256(report.encode("utf-8")).hexdigest()), report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", action="store_true", help="print the reconstructed Lean report")
    args = parser.parse_args()
    expected = json.loads((FOLDER/"receipt.json").read_text(encoding="utf-8"))
    current, report = record()
    need(current == expected, "different source, assumption or report")
    if args.report:
        sys.stdout.write(report)
    else:
        print("Matched the sources and 801 compiler decisions for each of three conclusions.")
        print("No Lean proof was executed. Use replay.py to check the region on a fresh proof.")


if __name__ == "__main__":
    main()
