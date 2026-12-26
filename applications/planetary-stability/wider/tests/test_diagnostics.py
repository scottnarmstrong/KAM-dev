"""Independent numerical checks of the diagnostic scripts and saved summaries."""

from fractions import Fraction
import itertools
import json
from pathlib import Path
import sys
import unittest

import numpy as np

HERE = Path(__file__).resolve().parents[1]
APP = HERE.parent
sys.path.insert(0, str(HERE / "tools"))

from elements import BENCHMARK, check_bounds, diagnostics, differentiate, margin, model
from pilot import AU, REF, deflate, observables, physical, row_norm


def measures(x, mu):
    q = x[:27].reshape(9, 3)
    v = x[27:].reshape(9, 3)
    r = np.linalg.norm(q, axis=1)
    pairs = [np.linalg.norm(q[i] - q[j]) for i, j in itertools.combinations(range(9), 2)]
    a = 1 / (2 / r - np.sum(v * v, axis=1) / mu)
    return dict(position=x[:27], radial=r, pair=np.array(pairs), axis=a / REF)


class DifferentialTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        m, cls.epoch = model(APP)
        cls.mu = m[0] + m[1:]
        cls.identity = np.eye(54)

    def test_constants(self):
        check_bounds()
        np.testing.assert_allclose(BENCHMARK[:27] * AU, 1000)
        np.testing.assert_allclose(BENCHMARK[27:] * AU / 31557600, 0.001)
        self.assertTrue((margin(diagnostics(self.epoch, self.mu)) > 0).all())
        np.testing.assert_array_equal(physical(self.identity, self.identity), self.identity)

    def test_all_derivatives_at_epoch(self):
        y, A = differentiate(self.epoch, self.identity, self.mu)
        np.testing.assert_allclose(y, diagnostics(self.epoch, self.mu), atol=1e-14)
        grads = observables(self.epoch, self.identity, self.mu)
        eps = 2.0e-6
        for j, v in enumerate(self.identity):
            p, q = self.epoch + eps * v, self.epoch - eps * v
            central = (diagnostics(p, self.mu) - diagnostics(q, self.mu)) / (2 * eps)
            np.testing.assert_allclose(A[:, j], central, atol=1.0e-8, rtol=1.0e-7)
            lp, lq = measures(p, self.mu), measures(q, self.mu)
            for name in lp:
                np.testing.assert_allclose(
                    grads[name][:, j], (lp[name] - lq[name]) / (2 * eps), atol=1.0e-8, rtol=1.0e-7
                )

    def test_projection_and_corner(self):
        D = np.random.default_rng(42).standard_normal((54, 54))
        transverse = deflate(self.epoch, D, self.mu)["transverse"].reshape(9, 3, 54)
        vel = self.epoch[27:].reshape(9, 3)
        np.testing.assert_allclose(np.einsum("ij,ijk->ik", vel, transverse), 0, atol=1.0e-13)
        _, A = differentiate(self.epoch, D, self.mu)
        np.testing.assert_allclose(
            np.sum(A * np.sign(A) * BENCHMARK, axis=1), row_norm(A * BENCHMARK)
        )

    def test_terminal_gain(self):
        report = APP / "reports/external/exact/report-250000-sensitivity.json"
        center = json.loads(report.read_text())["center_derivative"]["position"]
        lo, hi = [float(Fraction(t)) for t in center["gain"]]
        archive = json.loads((HERE / "evidence/pilot.json").read_text())["archive"]
        self.assertLessEqual(lo, archive["terminal"]["position"])
        self.assertLessEqual(archive["terminal"]["position"], hi)
        self.assertLess(archive["identity_error"], 1.0e-12)
        self.assertEqual(archive["dates"], 1001)

    def test_two_resolutions(self):
        saved = json.loads((HERE / "evidence/corners.json").read_text())
        selected = json.loads((HERE / "evidence/elements.json").read_text())["short_test"]
        self.assertEqual(selected, saved["target"])
        self.assertEqual(len(selected["signs"]), 54)
        for label in ["128", "256"]:
            run = saved["runs"][label]
            self.assertTrue(
                all(v > 0 for v in run["minimum_guard_margins_over_all_three"].values())
            )
            np.testing.assert_allclose(run["ratios_to_signed_linear_change"], 1.0, atol=3.0e-5)


if __name__ == "__main__":
    unittest.main()
