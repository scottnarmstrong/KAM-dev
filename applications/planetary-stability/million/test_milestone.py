"""Check every possible interior cutoff and the plans requested in the guide."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from million import milestone as m


class Targets(unittest.TestCase):
    def test_partial(self):
        # Independent exact cover. Every join of 16 disjoint children
        # removes 15 roots. Repeatedly carry incomplete groups forward.
        for years in range(25,50000,25):
            roots = m.forest(150000,years)
            length = years
            widths = []
            size = 1
            while length:
                length,n = divmod(length,16)
                widths += [size]*n
                size *= 16
            self.assertEqual([b-a for a,b in roots],list(reversed(widths)))
            prev = 150000
            for a,b in roots:
                self.assertEqual(a,prev)
                self.assertEqual((a-150000)%(b-a),0)
                prev = b
            self.assertEqual(prev,150000+years)

    def test_limits(self):
        for y in (0,-25,27,249,170001,1000025,True,170000.0):
            with self.assertRaises(ValueError):
                m.plan(y)
        with self.assertRaises(ValueError):
            m.plan(100000,100001)
        self.assertEqual(m.plan(100000,0)["serial_years"],150000)
        self.assertEqual(m.plan(170000,150000)["serial_years"],50000)
        self.assertEqual(m.plan(170000)["serial_years"],0)

    def test_targets(self):
        rates = m.c.measurements()
        for year,n,j,replay in [(275,11,18,1125),(100000,4000,6670,450000),
                                (170000,6800,11337,765000),(200000,8000,13340,900000)]:
            plan = m.plan(year)
            self.assertEqual((plan["worker_jobs"],plan["join_jobs"],plan["replay_years"]),
                             (n,j,replay))
            total = (n*84177 + j*53 + replay*10263/250)/360000
            self.assertAlmostEqual(m.price(plan,rates)["active_cpu_hours"],total)
        last = m.plan(170000)["stages"][-1]
        self.assertEqual(last["slots"],[800,1250,78,4,0])
        self.assertEqual([b-a for a,b in last["roots"]],[4096]*4+[256]*14+[16]*2)
        self.assertEqual(m.plan(275)["stages"][0]["roots"],
                         [[0,256],[256,272],[272,273],[273,274],[274,275]])

    def test_archived_totals(self):
        # Even the last printed decimal must agree on every supported Python version.
        directory = Path(__file__).resolve().parents[1]/"reports/milestones"
        for year in (275,50000,100000,170000,200000,250000,1000000):
            expected = m.c.read(directory/f"plan-{year}.json")["estimate"]
            self.assertEqual(m.price(m.plan(year),m.c.measurements()),expected)

    def test_full(self):
        rates = m.c.measurements()
        for ready in (0,150000,200000,250000,1000000):
            plan = m.plan(1000000,ready)
            stage = m.price(plan,rates)
            independent = m.c.estimate(rates,ready=ready)
            for key,amount in independent["cpu_by_component"].items():
                self.assertAlmostEqual(stage["cpu_by_component"][key],amount)
            self.assertAlmostEqual(stage["active_cpu_hours"],independent["cpu_hours"])
            self.assertAlmostEqual(stage["with_25_percent"],
                                   m.c.estimate(rates,ready=ready,margin=25)["cpu_hours"])


if __name__=="__main__":
    unittest.main()
