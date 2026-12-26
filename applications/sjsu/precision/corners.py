#!/usr/bin/env python3
"""Sample two physically specified perturbations of the planar SJSU orbit.

Uses the conditioning integrator. Each row is a point experiment in binary64.
No part of this script enters the Lean arguments.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np

AU = 149_597_870_700
YEAR = 31_557_600
WIDTHS = np.array([1000.0] * 6 + [0.001 * YEAR] * 6) / AU
NAMES = ["Jupiter", "Saturn", "Uranus"]
AXIS = np.array([[5.19, 5.22], [9.49, 9.62], [19.07, 19.36]])
ECC = np.array([[0.025, 0.064], [0.005, 0.092], [0.001, 0.069]])


def episode(pilot, work, name, model, h, years, shift=None, tangent=False):
    kappa, c, q, w = model
    if shift is not None:
        q = q + shift[:6].reshape(3, 2)
        w = w + pilot.kepler_velocity(c, shift[6:].reshape(3, 2))
    basis = np.eye(12) if tangent else None
    prefix = pilot.run(
        str(work),
        name,
        2,
        864,
        h,
        years // 100,
        int(100 / h),
        kappa,
        c,
        q,
        w,
        basis,
        sample_every=0,
    )
    result = pilot.read_summary(prefix)
    dates, states, velocities = pilot.read_states(prefix, 2)
    if not (
        np.array_equal(dates, np.arange(0, years + 1, 100))
        and np.isfinite(states).all()
        and np.isfinite(velocities).all()
        and result["kepler_fail"] == 0
        and result["years"] == years
        and result["steps"] == years / h
        and result["scheme"] == 864
    ):
        raise ArithmeticError("pilot output mismatch")
    _, L, _ = pilot.mats(c, 2)
    v = L @ velocities[0]
    v0 = L @ model[3]
    intended = np.zeros(12) if shift is None else shift
    actual = np.r_[(states[0] - model[2]).ravel(), (v - v0).ravel()]
    deviation = float(np.max(np.abs(actual - intended) / WIDTHS))
    if deviation > 2e-6:
        raise ArithmeticError("unexpected physical starting displacement")
    p = result["planet"]
    margin_a = np.minimum(p[:, 0] - AXIS[:, 0], AXIS[:, 1] - p[:, 1])
    margin_e = np.minimum(p[:, 2] - ECC[:, 0], ECC[:, 1] - p[:, 3])
    record = dict(
        steps=int(result["steps"]),
        max_fraction_of_input_width_lost_to_rounding=deviation,
        planet_min_a_max_a_min_e_max_e_min_r=p.tolist(),
        min_distance_au_JS_JU_SU=result["pairs"].tolist(),
        all_sampled_axis_and_eccentricity_in_bands=bool(
            np.all(margin_a > 0) and np.all(margin_e > 0)
        ),
        smallest_axis_margin_au=float(margin_a.min()),
        smallest_eccentricity_margin=float(margin_e.min()),
        peak_relative_energy_error_every_100_years=result["dE"],
    )
    return record, states, result["Fend"]


def direction(q, F):
    """Maximize linearized heliocentric longitude change at the last date."""
    x, y = q.T
    covectors = np.stack([-y, x], axis=1) / (x**2 + y**2)[:, None]
    d = np.einsum("ij,ijk->ik", covectors, F[:6].reshape(3, 2, 12)) * WIDTHS
    row = int(np.argmax(np.abs(d).sum(axis=1)))
    signs = np.where(d[row] >= 0, 1, -1)
    return row, signs, np.degrees(d @ signs)


def compare(nominal, q):
    """Compare final angles and Euclidean heliocentric distances in AU."""
    a, b = nominal[-1], q[-1]
    angle = np.arctan2(a[:, 0] * b[:, 1] - a[:, 1] * b[:, 0], (a * b).sum(axis=1))
    return dict(
        endpoint_longitude_change_deg=np.degrees(angle).tolist(),
        endpoint_displacement_au=np.linalg.norm(b - a, axis=1).tolist(),
        max_displacement_au_every_100_years=np.linalg.norm(q - nominal, axis=2)
        .max(axis=0)
        .tolist(),
    )


def experiment(pilot, work, years):
    src = Path(pilot.SRC)
    flags = ["-O3", "-std=c++17", "-DDIM=2", "-ffp-contract=off"]
    exe = work / "sjsu_tangent2"
    compiler = os.environ.get("CXX", "g++")
    subprocess.run([compiler, *flags, "-o", str(exe), str(src)], check=True)
    version = subprocess.check_output([compiler, "--version"], text=True).splitlines()[0]
    os.environ["SJSU_NO_BLOCKS"] = "1"
    model = pilot.planar_center(dps=60)
    data = dict(
        status="Binary64 samples only. No interval bound, no proof for the box.",
        years_forward=years,
        integrator="ABA(8,6,4)",
        compiler=version,
        flags=flags,
        sha256={
            p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in (src, Path(pilot.__file__))
        },
        planet_order=NAMES,
        physical_half_width_m=1000,
        velocity_half_width_m_s=0.001,
        signs_in_order="Jx Jy Sx Sy Ux Uy, then velocities in the same order",
        step_years={},
    )
    coarse = {}
    discrepancy = {}
    for h in (0.5, 0.25):
        key = str(h)
        summary, center, F = episode(pilot, work, key, model, h, years, tangent=(h == 0.5))
        if h == 0.5:
            row, signs, angles = direction(center[-1], F)
            data["target"] = dict(
                planet=NAMES[row], signs=signs.tolist(), linear_longitude_change_deg=angles.tolist()
            )
        batch = {"center": summary}
        states = {"center": center}
        for name, factor in (("plus", 1), ("minus", -1)):
            rec, q, _ = episode(pilot, work, key + name, model, h, years, factor * signs * WIDTHS)
            rec.update(compare(center, q))
            batch[name] = rec
            states[name] = q
        data["step_years"][key] = batch
        if h == 0.5:
            coarse = states
        else:
            for name in states:
                diff = np.linalg.norm(states[name] - coarse[name], axis=2)
                discrepancy[name] = diff.max(axis=0).tolist()
    data["max_step_halving_distance_au_every_100_years"] = discrepancy
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--years", type=int, choices=[1000, 1_000_000], default=1000)
    args = parser.parse_args()
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "conditioning"))
    import pilot

    with tempfile.TemporaryDirectory() as work:
        result = experiment(pilot, Path(work), args.years)
    print(json.dumps(result, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
