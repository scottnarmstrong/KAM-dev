"""Cheap regressions for producer plumbing; no Lean or application replay."""
from fractions import Fraction as F
import importlib.util
from itertools import product
import json
import math
from pathlib import Path
import shutil
import sys
import tempfile
import types
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[3]
SCRIPTS = ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS / "certifier"))
sys.path.insert(0, str(SCRIPTS / "apost_sharp"))
import check_modconstb_v2 as cm
import smalldiv as sd
from bounded_run import run_command
from compare_routes import select_next


def adapter(path=None):
    spec = importlib.util.spec_from_file_location("adapter_under_test", path or SCRIPTS / "certifier/v2_adapter.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class MirrorComparisonTests(unittest.TestCase):
    def test_both_cap_conventions_match_exactly(self):
        D = cm.t2.package("R1")
        delta = (D["rho"] - D["rhoinf"]) / 6
        for iso, selfc, cap, first in product((False, True), repeat=4):
            for constants in ((F(1, 3), F(2, 3), F(1, 5)), (F(7, 10), F(11, 10), F(1, 2))):
                with self.subTest(iso=iso, selfcons=selfc, dk_cap=cap, stage0=first, constants=constants):
                    options = dict(selfcons=selfc, dk_cap=cap)
                    stage0 = dict(e_over_mu=F(7, 10)) if first else None
                    st = cm.t2.stageB(D, options, delta, D["rho"], *constants, iso, stage0=stage0)
                    p = cm.mkp(D, options, delta, D["rho"], *constants, iso, stage0, selfc)
                    self.assertEqual(cm.compare_stage(p, st), [])
                    p["sK"] = D["sK"] if cap else D["sK"] - D["mu"] / 2
                    self.assertTrue(cm.compare_stage(p, st), "mismatched caps must be detected")

    def test_tiny_condition_mutation_is_detected(self):
        D = cm.t2.package("R1")
        args = (D, {}, (D["rho"] - D["rhoinf"]) / 6, D["rho"], F(1, 3), F(2, 3), F(1, 5), False)
        p, st = cm.mkp(*args), cm.t2.stageB(*args)
        condition = list(st["cond"][0])
        condition[0] += F(1, 10**100)
        st["cond"][0] = tuple(condition)
        self.assertIn("conditions", cm.compare_stage(p, st))


class AdapterTests(unittest.TestCase):
    def test_default_and_cached_name_isolation(self):
        with patch.dict("os.environ", {}, clear=True):
            a = adapter()
        before = sys.path[:]
        with patch.dict(sys.modules, {name: types.ModuleType(name) for name in
                                     ("thresholds_v2", "thresholds", "smalldiv")}):
            module = a._load()
            self.assertEqual(Path(module.__file__).resolve(), SCRIPTS / "apost_sharp/thresholds_v2.py")
            self.assertEqual(module.package("R1")["n"], 2)
            self.assertIs(a._load(), module)
        self.assertEqual(sys.path, before)

    def test_relocated_default_in_fresh_process(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "scripts/certifier").mkdir(parents=True)
            shutil.copy(SCRIPTS / "certifier/v2_adapter.py", root / "scripts/certifier/v2_adapter.py")
            shutil.copytree(SCRIPTS / "apost_sharp", root / "scripts/apost_sharp",
                            ignore=shutil.ignore_patterns("__pycache__"))
            code = ("import os,sys; os.environ.pop('KAM_V2_DIR',None); sys.path.insert(0,sys.argv[1]); "
                    "import v2_adapter as a; print(a._load().__file__)")
            receipt = run_command([sys.executable, "-B", "-I", "-c", code, str(root / "scripts/certifier")])
            self.assertEqual(receipt["status"], "completed", receipt["stderr"])
            self.assertEqual(Path(receipt["stdout"].strip()), root / "scripts/apost_sharp/thresholds_v2.py")

    def test_override_and_failure_cleanup(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "thresholds_v2.py").write_text("from .helper import answer\n", encoding="utf-8")
            (root / "helper.py").write_text("answer = 42\n", encoding="utf-8")
            with patch.dict("os.environ", {"KAM_V2_DIR": temp}):
                a = adapter()
            self.assertEqual(a._load().answer, 42)
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "thresholds_v2.py").write_text(
                "import sys\nsys.path.insert(0, 'bad-import-path')\nraise RuntimeError('deliberate')\n",
                encoding="utf-8")
            a = adapter()
            a.V2_DIR = temp
            before, modules = sys.path[:], set(sys.modules)
            with self.assertRaisesRegex(RuntimeError, "deliberate"):
                a._load()
            self.assertEqual(sys.path, before)
            self.assertIsNone(a._mod)
            self.assertFalse([name for name in set(sys.modules) - modules if name.startswith("_kam_v2_")])
            a.V2_DIR = str(root / "missing")
            with self.assertRaisesRegex(FileNotFoundError, "KAM_V2_DIR"):
                a._load()


class SmallDivisorTests(unittest.TestCase):
    omega = (1, math.sqrt(2))

    def test_two_frequency_controls(self):
        self.assertAlmostEqual(sd.S_finite(self.omega, .05, 20), 10.459150739991943, places=12)
        self.assertAlmostEqual(sd.c_freq(self.omega, .01, 1, .05, N=20)[0], .0012095965151573034, places=14)
        self.assertAlmostEqual(sd.gamma_inf(self.omega, .05, .01, N=100)[0], .2049842749990156, places=13)

    def test_all_coordinates_must_be_used(self):
        for omega in ((1,), (1, math.sqrt(2), 1 + math.sqrt(2)), (1, math.sqrt(2), 8),
                      ((1, 2), (3, 4)), sd.np.array([1 + 1j, 2])):
            for call in (lambda: sd.S_finite(omega, .05, 20),
                         lambda: sd.c_freq(omega, .01, 2, .05, N=20),
                         lambda: sd.gamma_inf(omega, .05, .01, N=20)):
                with self.assertRaisesRegex(ValueError, "two real coordinates"):
                    call()
        with self.assertRaisesRegex(ValueError, "n=2 only"):
            sd.c_freq(self.omega, .01, 2, .05, n=3, N=20)

    def test_invalid_scalars_cutoffs_and_resonance(self):
        for value in (0, -1, math.nan, math.inf):
            for name in ("gamma", "tau", "delta"):
                args = dict(omega=self.omega, gamma=.01, tau=1, delta=.05, N=20)
                args[name] = value
                with self.subTest(name=name, value=value), self.assertRaises(ValueError):
                    sd.c_freq(**args)
        for N in (0, -1, 1.5, True):
            with self.assertRaisesRegex(ValueError, "positive integer"):
                sd.c_freq(self.omega, .01, 1, .05, N=N)
        for omega in ((1, math.nan), (math.inf, 1), (1, 1)):
            with self.assertRaises(ValueError):
                sd.S_finite(omega, .05, 20)

    def test_short_cutoff_bounds_discrete_tail(self):
        # Old ceil(maximum) misses the larger value at m=2 for peak=2.1.
        delta = 1 / (2 * math.pi * 2.1)
        bound, _ = sd.gamma_inf(self.omega, delta, .001, N=1)
        discrete = max(math.exp(-2 * math.pi * delta * m) * m / (2 * math.pi * .001)
                       for m in range(2, 100))
        self.assertGreaterEqual(bound, discrete)


class ResourceAndSelectionTests(unittest.TestCase):
    def test_route_comparison_cli(self):
        for residual, passed in (("1e-30", True), ("1e-3", False)):
            with self.subTest(residual=residual):
                execution = run_command([sys.executable, "-B", "-I", str(SCRIPTS / "certifier/compare_routes.py"),
                                         "--package", "R1", "--residual", residual, "--prefix", "1"])
                self.assertEqual(execution["status"], "completed", execution["stderr"])
                report = json.loads(execution["stdout"])
                self.assertFalse(report["certified"])
                self.assertTrue(report["comparable_inputs"])
                self.assertEqual(report["baseline_design_passed"], passed)
                self.assertEqual(report["next_route_to_try"] is not None, passed)
                self.assertEqual(len(report["attempts"]), 3)

    def test_limits_and_receipt(self):
        code = ("import os,resource; assert len(os.sched_getaffinity(0))==1; "
                "assert os.environ['OPENBLAS_NUM_THREADS']=='1'; "
                "assert resource.getrlimit(resource.RLIMIT_AS)[0] <= 128*1024**2; print('ok')")
        result = run_command([sys.executable, "-I", "-c", code], memory_mib=128)
        self.assertEqual(result["status"], "completed", result["stderr"])
        self.assertEqual(result["stdout"].strip(), "ok")
        self.assertGreater(result["peak_rss_mib"], 0)

    def test_timeout_is_not_mathematical_rejection(self):
        result = run_command([sys.executable, "-I", "-c", "import time; time.sleep(30)"], timeout=.1)
        self.assertEqual(result["status"], "timeout")

    def test_rss_cutoff(self):
        code = "import time; data=bytearray(80*1024**2); time.sleep(10)"
        result = run_command([sys.executable, "-I", "-c", code], memory_mib=256, rss_mib=48)
        self.assertEqual(result["status"], "rss_limit")

    def test_preserve_passing_baseline_on_failed_alternative(self):
        attempts = [dict(execution=dict(status="completed"), result=dict(
            route="baseline-a-v1", design_predicate_passed=True, log10_margin_estimate=2)),
            dict(execution=dict(status="timeout")),
            dict(execution=dict(status="completed"), result=dict(
                route="b-classical", design_predicate_passed=False, log10_margin_estimate=4))]
        self.assertEqual(select_next(attempts), "baseline-a-v1")
        attempts[0]["result"]["design_predicate_passed"] = False
        self.assertIsNone(select_next(attempts))

    def test_changed_package_is_not_compared(self):
        attempts = [dict(execution=dict(status="completed"), result=dict(
            route="baseline-a-v1", design_predicate_passed=True, log10_margin_estimate=2,
            package_sha256="first")), dict(execution=dict(status="completed"), result=dict(
            route="b-classical", design_predicate_passed=True, log10_margin_estimate=4,
            package_sha256="changed"))]
        self.assertIsNone(select_next(attempts))


if __name__ == "__main__":
    unittest.main()
