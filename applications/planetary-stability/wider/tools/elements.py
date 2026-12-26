#!/usr/bin/env python3
"""Sample the proposed size, shape and outer-distance tests.

Diagnostic only. The reported linear excursions do not bound finite
changes. Each row has its own maximizing perturbation of all 54 inputs.
"""

import argparse
from fractions import Fraction
import json
from pathlib import Path
import numpy as np
from pilot import (
    AU,
    BODIES,
    DIGEST,
    REF,
    SOLAR_LO,
    SOLAR_HI,
    checkpoints,
    digest,
    read_fit,
    row_norm,
)

YEAR = 31557600.0
TOLERANCE = np.array([0.005] * 4 + [0.01] * 4 + [0.02])
CAP = np.array([0.270, 0.065, 0.060, 0.160, 0.090, 0.120, 0.095, 0.045, 0.280])
BODY = BODIES + BODIES + ["Neptune-Pluto"]
QUANTITY = ["size"] * 9 + ["shape"] * 9 + ["outer"]
BENCHMARK = np.repeat([1_000.0, 0.001 * YEAR], 27) / AU


def model(app):
    data = json.loads((app / "inputs/model.json").read_text())
    mass = np.array([float(Fraction(t)) for t in data["mu"]])
    epoch = np.array([float(Fraction(t)) for s in ("q", "v") for vec in data[s] for t in vec])
    return mass, epoch


def check_bounds():
    lower = REF * (1 - CAP) / (1 + TOLERANCE)
    upper = REF * (1 + CAP) / (1 - TOLERANCE)
    if not ((lower > SOLAR_LO + 0.001).all() and (upper < SOLAR_HI).all()):
        raise ArithmeticError("the proposed rectangular bounds are insufficient")


def diagnostics(x, mu):
    """Vectorized independent formula for reciprocal axis, e squared, outer distance."""
    q = x[..., :27].reshape(*x.shape[:-1], 9, 3)
    v = x[..., 27:].reshape(*x.shape[:-1], 9, 3)
    r = np.linalg.norm(q, axis=-1)
    alpha = 2 / r - np.sum(v * v, axis=-1) / mu
    evec = np.cross(v, np.cross(q, v)) / mu[:, None] - q / r[..., None]
    d = np.linalg.norm(q[..., 7, :] - q[..., 8, :], axis=-1, keepdims=True)
    return np.concatenate([alpha * REF - 1, np.sum(evec * evec, axis=-1), d], axis=-1)


def differentiate(x, D, mu):
    """Differentiate the same 19 quantities using the Gram determinant."""
    q, v = x[:27].reshape(9, 3), x[27:].reshape(9, 3)
    U, W = D[:27].reshape(9, 3, -1), D[27:].reshape(9, 3, -1)
    r = np.linalg.norm(q, axis=1)
    v2, s = (v * v).sum(axis=1), (q * v).sum(axis=1)
    alpha = 2 / r - v2 / mu
    h2 = r * r * v2 - s * s

    def dot(u, w):
        return np.einsum("ij,ijk->ik", u, w)

    da = -2 * dot(q, U) / r[:, None] ** 3 - 2 * dot(v, W) / mu[:, None]
    dh = 2 * (
        dot(q, U) * v2[:, None] + dot(v, W) * r[:, None] ** 2 - s[:, None] * (dot(q, W) + dot(v, U))
    )
    de = -(dh * alpha[:, None] + h2[:, None] * da) / mu[:, None]
    p = q[7] - q[8]
    d = np.linalg.norm(p)
    dd = p[None, :] @ (U[7] - U[8]) / d
    value = np.r_[alpha * REF - 1, 1 - alpha * h2 / mu, d]
    return value, np.vstack([da * REF[:, None], de, dd])


def margin(y):
    return np.concatenate(
        [TOLERANCE - np.abs(y[..., :9]), CAP**2 - y[..., 9:18], y[..., 18:] - 13], axis=-1
    )


def nominal(states, mu):
    y = diagnostics(states, mu)
    if not (margin(y) > 0).all():
        raise ValueError("nominal sample outside the guard")
    return dict(
        sample_count=len(y),
        peak_abs_size=np.abs(y[:, :9]).max(axis=0).tolist(),
        peak_eccentricity=np.sqrt(y[:, 9:18].max(axis=0)).tolist(),
        minimum_outer_au=float(y[:, 18].min()),
    )


def scan(rows, mu):
    times = list(sorted(rows))
    states = np.stack([rows[t][0] for t in times])
    out = nominal(states, mu)
    y, A = (np.stack(group) for group in zip(*(differentiate(*rows[t], mu) for t in times)))
    np.testing.assert_allclose(y, diagnostics(states, mu), atol=1e-13, rtol=0.0)
    out["years"] = [times[0], times[-1]]
    out["linear_peak_fraction_of_nominal_margin"] = {}
    for label, half in (
        ("one_metre_and_one_metre_per_year", np.ones(54) / AU),
        ("one_km_and_one_mm_per_second", BENCHMARK),
    ):
        relative = row_norm(A * half) / margin(y)
        estimates = {}
        for start, end in [(0, 9), (9, 18), (18, 19)]:
            region = relative[:, start:end]
            i, j = np.unravel_index(region.argmax(), region.shape)
            estimates[QUANTITY[start]] = dict(
                fraction=float(region[i, j]), body=BODY[start + j], year=times[i]
            )
        out["linear_peak_fraction_of_nominal_margin"][label] = estimates
    return out


def describe_corner(rows, mu, year=1000):
    """Choose one corner to maximize the largest normalized endpoint change."""
    x, D = rows[year]
    y, A = differentiate(x, D, mu)
    cost = row_norm(A * BENCHMARK) / margin(y)
    j = int(cost.argmax())
    signs = np.where(A[j] < 0, -1, 1)
    return signs, dict(
        year=year,
        observable=QUANTITY[j],
        body=BODY[j],
        row=j,
        fraction=float(cost[j]),
        value=float(y[j]),
        linear_change=float(A[j] @ (signs * BENCHMARK)),
        signs="".join("+" if s > 0 else "-" for s in signs),
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("app", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--fit", type=Path, help="optional pre-existing numerical survey")
    args = parser.parse_args()
    check_bounds()
    if digest(args.archive) != DIGEST:
        raise ValueError("unexpected archive")
    rows, error = checkpoints(args.archive, args.app / "formal")
    mass, epoch = model(args.app)
    mu = mass[0] + mass[1:]
    np.testing.assert_allclose(rows[0][0], epoch, rtol=0.0, atol=1e-14)
    out = dict(
        status="Floating-point samples and first derivatives only.",
        archive_sha256=DIGEST,
        join_error=error,
        bodies=BODIES,
        archive=scan(rows, mu),
        short_test=describe_corner(rows, mu)[1],
    )
    if args.fit:
        pilot, files = read_fit(args.fit)
        np.testing.assert_allclose(pilot[0][0], epoch, rtol=0.0, atol=1e-14)
        with np.load(args.fit / "path1000000.npz", allow_pickle=False) as raw:
            out["pilot_all_states"] = nominal(raw["state"], mu)
        out.update(pilot=scan(pilot, mu), pilot_files=files)
    print(json.dumps(out, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
