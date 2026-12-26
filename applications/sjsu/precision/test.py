#!/usr/bin/env python3
"""Small, offline checks. Does not launch any integrations or Lean jobs."""

from decimal import Decimal
import hashlib
import itertools
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import numpy as np

import check
import corners


HERE = Path(__file__).resolve().parent


class Precision(unittest.TestCase):
    def test_units(self):
        au = Decimal(corners.AU)
        yr = Decimal(corners.YEAR)
        self.assertEqual(au * Decimal("1e-7"), Decimal("14959.78707"))  # metres
        self.assertLess((Decimal("0.00297") * yr / au) * Decimal("1.002"), Decimal("6.28e-7"))
        self.assertEqual(au * Decimal("1e-21") * 10**9, Decimal("0.1495978707"))  # nm
        self.assertEqual(au * Decimal("1e-15") * 10**3, Decimal("0.1495978707"))  # mm
        self.assertEqual(au * Decimal("1e-31"), Decimal("1.495978707e-20"))  # m

    def test_physical_perturbations(self):
        q = np.array([[1.0, 0.3], [0.1, 2.0], [-4.0, -0.5]])
        F = np.arange(144).reshape(12, 12) - 48.5
        row, signs, angles = corners.direction(q, F)
        dq = np.array(list(itertools.product([-1, 1], repeat=12))) * corners.WIDTHS
        vectors = (dq @ F[:6].T).reshape(-1, 3, 2)
        longitude = np.imag((vectors[:, :, 0] + 1j * vectors[:, :, 1]) / (q[:, 0] + 1j * q[:, 1]))
        self.assertAlmostEqual(angles[row], np.degrees(longitude.max()), places=12)
        self.assertTrue(np.all(np.abs(signs) == 1))
        i = np.flatnonzero(np.all(dq == signs * corners.WIDTHS, axis=1))
        np.testing.assert_allclose(angles, np.degrees(longitude[i.item()]))

    def test_observations(self):
        data = json.loads((HERE / "corners.json").read_text())
        for file, digest in data["sha256"].items():
            code = HERE.parent / "conditioning" / file
            self.assertEqual(digest, hashlib.sha256(code.read_bytes()).hexdigest())
        self.assertEqual(data["years_forward"], 1_000_000)
        self.assertEqual(data["target"]["planet"], "Jupiter")
        biggest = max(
            max(row) for row in data["max_step_halving_distance_au_every_100_years"].values()
        )
        self.assertLess(biggest * corners.AU / 1000, 589)
        for h, batch in data["step_years"].items():
            self.assertEqual(set(batch), {"center", "plus", "minus"})
            for result in batch.values():
                self.assertEqual(result["steps"], 1_000_000 / float(h))
                self.assertTrue(result["all_sampled_axis_and_eccentricity_in_bands"])
                obs = np.array(result["planet_min_a_max_a_min_e_max_e_min_r"])
                for limits, subset in [(corners.AXIS, obs[:, :2]), (corners.ECC, obs[:, 2:4])]:
                    self.assertTrue(np.all(subset[:, 0] >= limits[:, 0]))
                    self.assertTrue(np.all(subset[:, 1] <= limits[:, 1]))
                self.assertGreater(min(result["min_distance_au_JS_JU_SU"]), 3.679)
            for name, expected in [
                ("plus", [0.701, 0.934, 0.712]),
                ("minus", [0.715, 1.013, 0.715]),
            ]:
                np.testing.assert_allclose(
                    batch[name]["endpoint_displacement_au"], expected, atol=0.0005
                )

    def test_application(self):
        for e, ticks in [(7, 40_000_000), (8, 400_000_000)]:
            proof = f"SJSUNative.Bound1000At{ticks}"
            _, conditional = check.result_source(e, proof, False)
            _, applied = check.result_source(e, proof, True)
            self.assertIn(f"(checked : Both (long Giga.billion) {ticks})", conditional)
            self.assertNotIn(proof, conditional)
            self.assertIn(f"import {proof}\n", applied)
            self.assertIn(f".wider {proof}.checked\n", applied)
            self.assertIn(f"physical : Region {ticks} (108/10^{24 + e})", applied)

    def test_wrong_root(self):
        with tempfile.TemporaryDirectory() as work:
            output = Path(work) / "output"
            p = subprocess.run(
                [
                    sys.executable,
                    "-IB",
                    str(HERE / "check.py"),
                    "--apply",
                    "8",
                    "--root",
                    str(HERE / "ShortPlan.lean"),
                    "--out",
                    str(output),
                ],
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(p.returncode, 0)
            self.assertIn("wrong final proof", p.stderr)
            self.assertFalse(output.exists())


if __name__ == "__main__":
    unittest.main()
