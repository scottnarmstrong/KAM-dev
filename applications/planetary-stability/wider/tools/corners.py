#!/usr/bin/env python3
"""A short finite-perturbation test in the direction selected from saved frames.

Reuse the project's floating-point Jacobi solver at two resolutions.
There are three trajectories per resolution. No interval arithmetic.
"""

import argparse
import ctypes as C
import json
from pathlib import Path
import subprocess
import tempfile

import numpy as np
from elements import BENCHMARK, describe_corner, diagnostics, margin, model
from pilot import DIGEST, checkpoints, digest

STOP = 1000
SCOUT = "d2191456644305405954f9eb56019b8b949f50ee53c8c93c6ac459cac6540bf8"


def compile_solver(source, directory):
    if digest(source) != SCOUT:
        raise ValueError("unexpected scout source")
    so = directory / "probe.so"
    subprocess.run(
        ["g++", "-O3", "-std=c++17", "-ffp-contract=off", "-fPIC", "-shared", source, "-o", so],
        check=True,
    )
    evolve = C.CDLL(str(so)).evolve
    evolve.argtypes = [
        C.c_int,
        C.c_int,
        C.c_void_p,
        C.c_void_p,
        C.c_double,
        C.c_int,
        C.c_int,
        C.c_int,
        C.c_void_p,
    ]
    evolve.restype = C.c_int
    return evolve


def integrate(solver, mass, initial, resolution):
    """Output at every integer year. Mutable state storage is private to this call."""
    m = np.ascontiguousarray(mass, dtype=np.float64)
    state = np.array(initial, dtype=np.float64, order="C", copy=True)
    if state.shape != (54,) or m.shape != (10,):
        raise ValueError("SS9 requires ten masses and 54 components")
    result = np.empty((STOP + 1, 54))
    result[0] = state
    code = solver(
        9,
        0,
        m.ctypes.data,
        state.ctypes.data,
        1.0 / resolution,
        resolution,
        STOP,
        4,
        result[1:].ctypes.data,
    )
    if code or not np.isfinite(result).all():
        raise ArithmeticError("integration failed")
    return result


def summarize(states, mu, archive, row, expected):
    y = diagnostics(states, mu)
    room = margin(y)
    if not (room > 0).all():
        raise ArithmeticError("at least one sampled guard failed")
    z, plus, minus = y
    changes = np.stack([plus - z, minus - z])
    ratios = np.abs(changes) / room[0]
    endpoint = changes[:, -1, row]
    return dict(
        nominal_max_coordinate_error_at_end=float(abs(states[0, -1] - archive).max()),
        nominal_selected_value_at_end=float(z[-1, row]),
        finite_changes_at_end=endpoint.tolist(),
        ratios_to_signed_linear_change=(endpoint / [expected, -expected]).tolist(),
        even_part_over_prediction=float(abs(endpoint.sum()) / (2 * expected)),
        peak_fractions_of_nominal_margin={
            "size": float(ratios[..., :9].max()),
            "shape": float(ratios[..., 9:18].max()),
            "outer": float(ratios[..., 18].max()),
        },
        minimum_guard_margins_over_all_three={
            "size": float(room[..., :9].min()),
            "shape": float(room[..., 9:18].min()),
            "outer_au": float(room[..., 18].min()),
        },
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("app", type=Path)
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    if digest(args.archive) != DIGEST:
        raise ValueError("unexpected archive")
    mass, epoch = model(args.app)
    mu = mass[0] + mass[1:]
    rows, _ = checkpoints(args.archive, args.app / "formal")
    np.testing.assert_allclose(rows[0][0], epoch, rtol=0.0, atol=1e-14)
    signs, target = describe_corner(rows, mu, STOP)
    result = dict(
        status="Numerical stress test at integer dates, two opposite corners only.",
        method="Fourth-order Jacobi Wisdom-Holman splitting",
        archive_sha256=DIGEST,
        scout_sha256=SCOUT,
        target=target,
        starting_widths=dict(position_m=1000, velocity_m_per_s=0.001),
        order=["epoch", "plus", "minus"],
        samples_per_trajectory=STOP + 1,
        runs={},
    )
    with tempfile.TemporaryDirectory() as tmp:
        solver = compile_solver(args.app / "src/scout.cpp", Path(tmp))
        for ticks in (128, 256):
            states = np.stack(
                [integrate(solver, mass, epoch + s * signs * BENCHMARK, ticks) for s in (0, 1, -1)]
            )
            result["runs"][str(ticks)] = summarize(
                states, mu, rows[STOP][0], target["row"], target["linear_change"]
            )
    print(json.dumps(result, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
