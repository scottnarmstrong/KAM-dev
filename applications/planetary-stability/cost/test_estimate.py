"""Independent arithmetic, provenance and scheduling tests for the cost note."""
import unittest
from fractions import Fraction as Q
if __package__:
    from . import basis, estimate as c
else:
    import basis, estimate as c


class Projection(unittest.TestCase):
    def setUp(self):
        self.d = c.measurements()

    def test_exact_cost(self):
        # From the three GNU time records. Units in this calculation are centiseconds.
        leaf = (82153 + 2024) * 40000
        # Ten starts per checkpoint. 0 + 1 + ... + 9 = 45.
        replay = Q(10210 + 53, 250) * 4000 * 45 * 25
        serial = Q(10210 + 53, 250) * 800000
        join = (35 + 18) * 20 * (3125 + 196 + 13 + 1)
        result = c.estimate(self.d)
        self.assertAlmostEqual(result["cpu_hours"], float((leaf+replay+serial+join)/360000))
        self.assertEqual(result["replay_years"], 4500000)
        self.assertEqual(result["join_counts_per_stage"], [3125,196,13,1])
        self.assertEqual(result["slots_per_stage"], 2000)
        self.assertEqual(result["stages"], 20)

    def test_transcribed_timers(self):
        # Even moving one centisecond between user and system must be detected,
        # since the Lean source specifies both inputs separately.
        data = basis.verify()
        for folder in ("measurements","rebuild","clean"):
            for name in ("worker","prepare","join"):
                with self.subTest(folder=folder,task=name):
                    timer = data[folder]["timers"][name]
                    timer["user_cs"] += 1
                    timer["system_cs"] -= 1
                    with self.assertRaisesRegex(ValueError,"timer transcription"):
                        basis.arithmetic(data)
                    timer["user_cs"] -= 1
                    timer["system_cs"] += 1
        self.assertEqual(data["arithmetic"],basis.arithmetic(data))

    def test_endpoints(self):
        cold = c.estimate(self.d, ready=0)
        hot = c.estimate(self.d, ready=1000000)
        self.assertAlmostEqual(cold["cpu_hours"], 9990.003055555555)
        self.assertAlmostEqual(hot["cpu_hours"], 9875.969722222222)
        self.assertEqual(hot["delayed_start_hours"], 0)
        for label in ("prove", "replay", "joins"):
            self.assertEqual(cold["cpu_by_component"][label],hot["cpu_by_component"][label])

    def test_reservations(self):
        base = c.estimate(self.d, margin=25)
        self.assertAlmostEqual(base["cpu_hours"],12458.995486111111)
        self.assertAlmostEqual(base["elapsed_hours"],119.22832013888889)
        self.assertAlmostEqual(base["delayed_reservation_core_hours"],13413.199555555555)
        for n in (1,32,64,96,128,256,512):
            q = c.estimate(self.d, n, margin=25)
            self.assertAlmostEqual(q["cpu_hours"],base["cpu_hours"])
            self.assertGreaterEqual(q["elapsed_hours"],q["cpu_by_component"]["serial"])
            self.assertGreaterEqual(q["immediate_reservation_core_hours"]+1e-6,
                                    q["delayed_reservation_core_hours"])
            self.assertGreaterEqual(q["delayed_reservation_core_hours"]+1e-6,q["cpu_hours"])

    def test_inputs_before_first_stage(self):
        # At 64 workers the stage takes longer than the serial time for its input.
        k = 64
        warm = c.estimate(self.d,workers=k,ready=150000)
        self.assertAlmostEqual(warm["delayed_start_hours"],0)
        for ready in (0,50000,100000,150000):
            seconds = (150000-ready)*102.63/250
            lag = seconds/3600
            run = c.estimate(self.d,workers=k,ready=ready)
            self.assertAlmostEqual(run["first_stage_inputs_hours"],lag)
            self.assertAlmostEqual(run["delayed_start_hours"],lag)
            self.assertAlmostEqual(run["elapsed_hours"],warm["elapsed_hours"]+lag)
            self.assertAlmostEqual(run["cpu_hours"],warm["cpu_hours"]+lag)
            self.assertAlmostEqual(run["immediate_reservation_core_hours"]-
                                   run["delayed_reservation_core_hours"],k*lag)
        for ready in (200000,250000,1000000):
            self.assertEqual(c.estimate(self.d,ready=ready)["first_stage_inputs_hours"],0)

    def test_compact_sample(self):
        sample = c.compact_sample(self.d)
        self.assertAlmostEqual(sample["worker"],1119.12-25*102.63/250)
        alt = c.estimate(sample)
        self.assertAlmostEqual(alt["cpu_hours"],12934.829722222222)
        base = c.estimate(self.d)
        for k in ("serial","replay","joins"):
            self.assertEqual(alt["cpu_by_component"][k],base["cpu_by_component"][k])

    def test_rates(self):
        scaled = c.estimate(self.d, speed=.8, generator_speed=.8)
        self.assertAlmostEqual(scaled["cpu_hours"],c.estimate(self.d,margin=25)["cpu_hours"])
        for bad in [{"margin":-1},{"ready":200001},{"workers":0},{"speed":0},{"generator_speed":0}]:
            with self.assertRaises(ValueError):
                c.estimate(self.d, **bad)


if __name__ == "__main__":
    unittest.main()
