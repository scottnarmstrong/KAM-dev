"""Regression tests for the standalone minimum check. Run from the application root."""
from copy import deepcopy
import lzma
import unittest
from . import minimum as m


class Minimum(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.result = m.record("closest-250000")
        cls.report = m.record("external/exact/report-250000-integration")
        cls.rows = m.extraction(cls.result)

    def test_strict_convexity_and_brackets(self):
        self.assertEqual(m.verify(self.result,self.rows,self.report),17)

    def test_trace_mutations(self):
        data = lzma.decompress((m.ROOT/(m.NAME+".txt.xz")).read_bytes())
        meta = self.result["extractions"][0]
        part = data.splitlines(keepends=True)
        a = part[0].split(b" ",3)[2]
        altered = data.replace(b" 2 "+a+b" ",b" 2 "+str(int(a)+1).encode()+b" ",1)
        for word,message in [(altered,"changed polynomial"),(b"".join(part[1:]),"minimizing year"),
                             (part[1]+part[0]+b"".join(part[2:]),"trace order or length")]:
            with self.assertRaisesRegex(ValueError,message):
                m.read_polynomials(word,meta)

    def test_missing_piece(self):
        with self.assertRaisesRegex(ValueError,"uncovered time"):
            m.verify(self.result,self.rows[:83]+self.rows[84:],self.report)

    def test_false_minimum(self):
        for tag,value,message in [
            ("distance_min_AU",["17.3","17.4"],"minimum distance bracket"),
            ("relative_coordinate_slacks",["0","0","0"],"outward rounding"),
            ("squared_distance_curvature_scaled_lower","1","curvature at the minimum"),
            ("time_years",[str(m.R(t)+m.R(1,100000)) for t in self.result["time_years"]],
             "derivative signs")]:
            obj = deepcopy(self.result)
            obj[tag] = value
            with self.assertRaisesRegex(ValueError,message):
                m.verify(obj,self.rows,self.report)


if __name__=="__main__":
    unittest.main()
