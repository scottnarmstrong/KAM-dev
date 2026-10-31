#!/usr/bin/env python3
"""Bounded comparison of existing A/B DESIGN formulas on the same numerical package.

Reports which design route to try next, not a certificate or a Lean acceptance.
Uses classical constants only: no lattice scan or application replay. Each
route runs sequentially in a separate process with its own resource receipt.
"""
import argparse
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from bounded_run import run_command

ROUTES = ("baseline-a-v1", "a-classical", "b-classical")


def evaluate(package, residual, prefix, route):
    from v2_adapter import _load
    t2 = _load()
    D = t2.package(package) if isinstance(package, str) else dict(package)
    t2.check_data(D)
    if D["n"] != 2 or D["tau"] != 1 or D["kappa"] != 1:
        raise ValueError("this comparison supports n=2, tau=kappa=1 only")
    if residual <= 0:
        raise ValueError("residual must be positive")
    if not 1 <= prefix <= 3:
        raise ValueError("prefix must be in 1..3 for this inexpensive comparison")
    if route not in ROUTES:
        raise ValueError(f"unknown route: {route}")
    if route == "baseline-a-v1":
        data, options, k, constants = D, {}, 0, "v1"
    else:
        data = t2.with_caps(D, F(1, 20))
        k, constants = prefix, "classical"
        options = dict(L1=True, keep_delta=True, avg_full_bite=True, free_budgets=True)
        if route == "a-classical":
            options.update(omega_eta=True, caps_tilde=True,
                           torsion_cap=data["Tsup_cap"], torsion_real=data["Tsup_cap"])
        else:
            # Match the generic commutator bounds currently used by the checker.
            options.update(cTh=2 * D["M1"], cDTh=2 * D["M2"],
                           aniso=True, theta=F(1, 16))
    stages, tail = t2.c_stages(data, constants, max(k, 1))
    compute = t2.thresholdB if route == "b-classical" else t2.thresholdA
    kwargs = dict(iso=True, k=k, c_stage=stages, c_tail=tail)
    estimate, bite, binding = compute(data, options, **kwargs)
    at_residual = compute(data, options, at_e=residual, **kwargs)
    canonical = json.dumps(D, sort_keys=True, default=str)
    sources = {}
    for mod in (t2, t2.v1, t2.sd):
        path = Path(mod.__file__)
        sources[path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
    for path in (Path(__file__), HERE / "v2_adapter.py"):
        sources[path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
    return dict(route=route, evidence="untrusted-design-formulas", form="isoenergetic",
                package_sha256=hashlib.sha256(canonical.encode()).hexdigest(), sources=sources,
                prefix=k, residual=str(residual), log10_threshold_estimate=estimate,
                log10_margin_estimate=estimate - t2.lg(residual), initial_bite=str(bite),
                design_predicate_passed=at_residual["ok"], failures=at_residual["fails"],
                binding_near_threshold=binding,
                displacement_estimate=str(at_residual["ball"]),
                frequency_shift_estimate=str(at_residual["nu"]))


def select_next(attempts):
    """Prefer estimated margin among completed, passing design evaluations."""
    identities = {(a["result"].get("package_sha256"),
                   json.dumps(a["result"].get("sources"), sort_keys=True))
                  for a in attempts if a.get("result")}
    if len(identities) > 1:
        return None
    passing = [a["result"] for a in attempts if a["execution"]["status"] == "completed"
               and a.get("result", {}).get("design_predicate_passed")]
    return max(passing, key=lambda r: r["log10_margin_estimate"])["route"] if passing else None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--package", choices=("R1", "H50"), default="R1")
    source.add_argument("--input", type=Path, help="numerical package JSON; use rational strings for exact scalars")
    parser.add_argument("--residual", required=True, type=F, help="positive claimed residual; not certified here")
    parser.add_argument("--prefix", type=int, choices=range(1, 4), default=2)
    parser.add_argument("--timeout", type=float, default=30, help="wall seconds per route")
    parser.add_argument("--memory-mib", type=int, default=512)
    parser.add_argument("--json", type=Path)
    parser.add_argument("--worker", choices=ROUTES, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.residual <= 0:
        parser.error("residual must be positive")
    try:
        if args.worker:
            data = args.package
            if args.input:
                raw = json.loads(args.input.read_text(encoding="utf-8"))
                data = {k: tuple(float(x) for x in v) if k == "omega_star" else F(str(v))
                        for k, v in raw.items()}
                for k in ("n", "tau", "kappa"):
                    if data[k].denominator != 1:
                        raise ValueError(f"{k} must be an integer")
                    data[k] = int(data[k])
            print(json.dumps(evaluate(data, args.residual, args.prefix, args.worker)))
            return 0
        attempts = []
        for route in ROUTES:
            command = [sys.executable, "-B", "-I", str(Path(__file__).resolve()),
                       "--residual", str(args.residual), "--prefix", str(args.prefix), "--worker", route]
            command += ["--input", str(args.input.resolve())] if args.input else ["--package", args.package]
            execution = run_command(command, timeout=args.timeout, memory_mib=args.memory_mib)
            attempt = dict(route=route, execution=execution)
            if execution["status"] == "completed":
                attempt["result"] = json.loads(execution["stdout"])
            attempts.append(attempt)
        baseline = attempts[0].get("result", {})
        comparable = len({(a["result"]["package_sha256"], json.dumps(a["result"]["sources"], sort_keys=True))
                          for a in attempts if a.get("result")}) <= 1
        report = dict(schema_version=1, evidence="untrusted-design-formulas", certified=False,
                      comparable_inputs=comparable,
                      next_route_to_try=select_next(attempts),
                      baseline_design_passed=baseline.get("design_predicate_passed", False),
                      attempts=attempts,
                      limitations=["No witness emission or Lean replay; preserve existing certified witnesses.",
                                   "Design thresholds need not be attainable through the landed isoenergetic engine.",
                                   "Reported cost is Python evaluation cost, not certificate replay cost.",
                                   "Weighted-l1, hybrid, frequency-specific routes are not compared here."])
        payload = json.dumps(report, indent=2) + "\n"
        if args.json:
            args.json.write_text(payload, encoding="utf-8")
        else:
            print(payload, end="")
        return 0 if comparable and all(a["execution"]["status"] == "completed" for a in attempts) else 1
    except (ValueError, OSError, KeyError, TypeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    raise SystemExit(main())
