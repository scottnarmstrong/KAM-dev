#!/usr/bin/env python3
"""Numerical diagnostic on saved SS9 states and moving frames, no propagation.

Physical input norm is the component maximum in AU and AU/year. Outputs
are position component, radial distance, pair separation, and osculating
semimajor axis divided by its fixed reference. Every metric below is
first-order only and is evaluated only at the given dates.
"""

import argparse
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import tarfile
import numpy as np
from certificate import U, load, inverse

AU = 149597870700.0
S = np.array([1.0] * 27 + [32.0] * 27)
REF = np.array([0.387, 0.723, 1.0, 1.524, 5.203, 9.553, 19.220, 30.115, 39.485])
BODIES = "Mercury Venus Earth-Moon Mars Jupiter Saturn Uranus Neptune Pluto".split()
SOLAR_LO = np.array([0.27, 0.67, 0.93, 1.24, 4.6, 8.0, 17.0, 28.0, 27.0])
SOLAR_HI = np.array([0.51, 0.78, 1.08, 1.80, 5.9, 11.0, 22.0, 32.0, 52.0])
DIGEST = "a958fe6a09c2e3f9ecf38612040b24045d964c1612ce8798929262719a06e91e"


def digest(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def array(m):
    return np.array(m, dtype=float) / float(U)


def unpack(b, year):
    if (
        len(b) != 47968
        or b[:8] != b"SS901" + bytes(3)
        or int.from_bytes(b[8:16], "little") != 128 * year
    ):
        raise ValueError(f"not an SS9 checkpoint for year {year}")

    def ints(start, end, width):
        return [
            int.from_bytes(b[i : i + width], "little", signed=True)
            for i in range(start, end, width)
        ]

    x = np.array(ints(16, 1312, 24), float) * 2.0**-160 * S
    F = ints(1312, len(b), 16)
    return x, [F[i : i + 54] for i in range(0, len(F), 54)]


def physical(F, Z):
    return (S[:, None] * F) @ (Z / S[None, :])


def checkpoints(path, formal):
    first = load(formal, "First")
    p = array(inverse(first))
    t = array(load(formal, "Total"))
    cached = {}
    with tarfile.open(path, "r") as bundle:
        for side, lo, hi, Z in [("early", 0, 150000, p), ("later", 150000, 250000, t)]:
            for y in range(lo, hi + 1, 250):
                raw = bundle.extractfile(f"{side}/t{y}.bin").read()
                x, m = unpack(raw, y)
                if y == 0 and m != first:
                    raise ValueError("initial frame mismatch")
                if y == 150000:
                    expected = load(formal, "Last" if side == "early" else "Later")
                    if m != expected:
                        raise ValueError("frame mismatch at join")
                Y = physical(array(m), Z)
                if y in cached:
                    v, D = cached[y]
                    if not np.array_equal(x, v):
                        raise ValueError("join state mismatch")
                    join_error = float(row_norm(D - Y).max() / row_norm(D).max())
                    continue
                cached[y] = (x, Y)
    return cached, join_error


def read_fit(path):
    files = [path / f"{s}1000000.npz" for s in ("t", "path")]
    with np.load(files[0], allow_pickle=False) as t, np.load(files[1], allow_pickle=False) as z:
        F = t["F"]
        tm = t["tm"]
        i = np.searchsorted(z["time"], tm)
        if not np.array_equal(z["time"][i], tm):
            raise ValueError("pilot dates")
        X = z["state"][i]
    Z = np.linalg.inv(F[0])
    return {float(a): (x, physical(f, Z)) for a, x, f in zip(tm, X, F)}, [
        dict(file=f.name, sha256=digest(f)) for f in files
    ]


def row_norm(A):
    return np.abs(A).sum(axis=-1)


def observables(x, D, mu):
    q = x[:27].reshape(9, 3)
    v = x[27:].reshape(9, 3)
    u = D[:27].reshape(9, 3, 54)
    w = D[27:].reshape(9, 3, 54)
    r = np.linalg.norm(q, axis=1)
    radial = np.einsum("ij,ijk->ik", q, u) / r[:, None]
    pairs = []
    for i, j in itertools.combinations(range(9), 2):
        p = q[i] - q[j]
        pairs.append(p @ (u[i] - u[j]) / np.linalg.norm(p))
    alpha = 2 / r - np.sum(v * v, axis=1) / mu
    grad = -2 * radial / r[:, None] ** 2 - 2 * np.einsum("ij,ijk->ik", v, w) / mu[:, None]
    axis = -grad / (alpha**2 * REF)[:, None]
    return dict(position=D[:27], radial=radial, pair=np.array(pairs), axis=axis)


def score_slack(x, mu):
    q = x[:27].reshape(9, 3)
    v = x[27:].reshape(9, 3)
    r = np.linalg.norm(q, axis=1)
    axis = 1 / ((2 / r - np.sum(v * v, axis=1) / mu) * REF)
    solar = np.minimum(r - SOLAR_LO, SOLAR_HI - r)
    pair = []
    for i, j in itertools.combinations(range(9), 2):
        length = np.linalg.norm(q[i] - q[j])
        lo = 13.0 if (i, j) == (7, 8) else 0.14
        pair.append(min(length - lo, 86.0 - length))
    margins = dict(radial=solar, pair=np.array(pair), axis=0.03 - abs(axis - 1))
    if not all(np.min(g) > 0 for g in margins.values()):
        raise ValueError("outside sampled band")
    return margins


def deflate(x, D, mu):
    q = x[:27].reshape(9, 3)
    v = x[27:].reshape(9, 3)
    u = D[:27].reshape(9, 3, 54)
    w = D[27:].reshape(9, 3, 54)
    tau = np.einsum("ij,ijk->ik", v, u) / (v * v).sum(axis=1)[:, None]
    accel = -mu[:, None] * q / np.linalg.norm(q, axis=1)[:, None] ** 3
    return dict(
        transverse=(u - v[:, :, None] * tau[:, None, :]).reshape(27, 54),
        speed=(w - accel[:, :, None] * tau[:, None, :]).reshape(27, 54),
    )


def summary(rows, mu):
    R = {}
    peaks = {}
    margins = {}
    removed = {}
    for year, (x, D) in sorted(rows.items()):
        P = observables(x, D, mu)
        R[year] = {}
        for name, room in score_slack(x, mu).items():
            frac = row_norm(P[name]) / (room * AU)
            j = int(np.argmax(frac))
            if name not in margins or margins[name]["fraction"] < frac[j]:
                margins[name] = dict(
                    year=year, row=j, slack=float(room[j]), fraction=float(frac[j])
                )
        for name, mat in deflate(x, D, mu).items():
            removed[name] = max(removed.get(name, 0.0), float(row_norm(mat).max()))
        removed["raw_speed"] = max(removed.get("raw_speed", 0.0), float(row_norm(D[27:]).max()))
        for name, mat in P.items():
            gains = row_norm(mat)
            j = int(np.argmax(gains))
            val = float(gains[j])
            R[year][name] = val
            if name not in peaks or peaks[name]["gain"] < val:
                peaks[name] = dict(year=year, gain=val, row=j)
                if name in ("axis", "radial"):
                    peaks[name]["body"] = BODIES[j]
                if name == "position":
                    peaks[name]["body"] = BODIES[j // 3]
                if name == "pair":
                    peaks[name]["bodies"] = list(list(itertools.combinations(BODIES, 2))[j])
                peaks[name]["linear_response_to_one_metre_in_each_input"] = (
                    val / AU if name == "axis" else val
                )
    final = max(R)
    return dict(
        dates=len(rows),
        start_year=min(rows),
        end_year=final,
        peak=peaks,
        terminal=R[final],
        worst_fraction_of_local_margin=margins,
        phase_removed_peaks=removed,
        identity_error=float(row_norm(rows[0][1] - np.eye(54)).max()),
    )


def compare(rows, other, mu):
    years = sorted(set(rows).intersection(other))
    result = dict(shared_dates=len(years), through=years[-1], relative_discrepancy={})
    for name in ("position", "radial", "pair", "axis"):
        diffs = []
        for y in years:
            x, D = rows[y]
            v, E = other[y]
            p = observables(x, D, mu)[name]
            q = observables(v, E, mu)[name]
            diffs.append((float(row_norm(p - q).max() / row_norm(p).max()), y))
        result["relative_discrepancy"][name] = max(diffs)
    result["max_absolute_state_difference"] = float(
        max(abs(rows[y][0] - other[y][0]).max() for y in years)
    )
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("app", type=Path)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--fit", type=Path)
    args = parser.parse_args()
    formal = args.app / "formal"
    model = args.app / "inputs/model.json"
    if digest(args.archive) != DIGEST:
        raise ValueError("unexpected public checkpoint bundle")
    m = json.loads(model.read_text())
    u = np.array([float(Fraction(t)) for t in m["mu"]])
    epoch = np.array([float(Fraction(t)) for s in ("q", "v") for xyz in m[s] for t in xyz])
    mu = u[0] + u[1:]
    rows, err = checkpoints(args.archive, formal)
    if np.max(abs(epoch - rows[0][0])) > 1e-14:
        raise ValueError("epoch conversion")
    report = {
        "status": "First-order numerical estimates only. No enclosure or nonlinear bound.",
        "model_sha256": digest(model),
        "archive_sha256": DIGEST,
        "physical_input": "one metre per position component, one metre per Julian year per velocity component",
        "linear_response_units": "metres for position, radial and pair. Fraction of reference semimajor axis for axis.",
        "join_relative_row_norm_error": err,
        "archive": summary(rows, mu),
    }
    if args.fit:
        pilot, files = read_fit(args.fit)
        if np.max(abs(epoch - pilot[0][0])) > 1e-14:
            raise ValueError("pilot epoch conversion")
        report.update(
            pilot=summary(pilot, mu), pilot_files=files, comparison=compare(rows, pilot, mu)
        )
    print(json.dumps(report, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
