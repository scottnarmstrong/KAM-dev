"""Exercise integer failure cases without Lean or NumPy."""
import copy
import lzma
import unittest
from . import stress as s


class Extrapolation(unittest.TestCase):
    def setUp(self):
        self.row = s.c.read(s.BASELINE/"examples.json")["examples"][0]
        self.wire = lzma.decompress((s.BASELINE/"247000.txt.xz").read_bytes())

    def test_exact_ratio(self):
        self.assertGreater(s.counterexample(self.wire,self.row),614000000)
        self.assertTrue(all(s.conditions(s.record("survey/stress/frames/estimates")[-1]["upper_estimates"]).values()))

    def test_zero_displacement(self):
        base = self.wire[s.entries.SIDE:]
        with self.assertRaises(ValueError):
            s.counterexample(base*2,self.row)

    def test_vector(self):
        for coord in (0,4,53):
            row = copy.deepcopy(self.row)
            row["x"][coord] += 10**12
            with self.assertRaises(ValueError):
                s.counterexample(self.wire,row)
        with self.assertRaises(ValueError):
            s.counterexample(self.wire,dict(self.row,max_abs=self.row["max_abs"]-1))

    def test_defect(self):
        first = s.c.read(s.BASELINE/"tail.json")[0]["upper_estimates"]
        self.assertFalse(s.conditions(first)["quartic"])
        first["defect"][4] = 2*s.DEN**2//25
        self.assertTrue(s.conditions(first)["quartic"])
        first["defect"][4] += 1
        self.assertFalse(s.conditions(first)["quartic"])


if __name__=="__main__":
    unittest.main()
