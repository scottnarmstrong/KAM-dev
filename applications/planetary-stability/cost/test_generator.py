"""Audit the archived single-thread samples and the one-term sensitivity."""
from fractions import Fraction
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import unittest

if __package__:
    from . import estimate as c
    from . import generator as g
else:
    import estimate as c
    import generator as g


class Generator(unittest.TestCase):
    def test_isolated_term(self):
        times = sum(round(100*c.cpu_time(g.OUT/f"{a}.time")) for a,_,_ in g.CASES)
        rate = Fraction(times,100*747)
        test = g.review()
        self.assertEqual(test["years"],747)
        self.assertAlmostEqual(test["seconds_per_year"],float(rate))
        original = Fraction(35881907,3600)
        changed = original+800000*(rate-Fraction(10263,25000))/3600
        self.assertAlmostEqual(test["revised_total_hours"],float(changed))

    def test_damaged_records(self):
        for i,k,v in ((0,"result","0"*64),(1,"right","1"*64),(2,"source","0"*64),
                      (1,"cpu_seconds",0),(0,"last",250250),(2,"steps",1)):
            with TemporaryDirectory() as work:
                q = Path(work)/"trial"
                shutil.copytree(g.OUT,q)
                rows = c.read(q/"trials.json")
                rows[i][k] = v
                (q/"trials.json").write_text(json.dumps(rows))
                with self.assertRaises(ValueError):
                    g.review(q)

    def test_invalid_timer(self):
        with TemporaryDirectory() as work:
            folder = Path(work)/"trial"
            shutil.copytree(g.OUT,folder)
            f = folder/"249750.time"
            f.write_text(f.read_text().replace("Exit status: 0","Exit status: 1"))
            with self.assertRaises(ValueError):
                g.review(folder)


if __name__=="__main__":
    unittest.main()
