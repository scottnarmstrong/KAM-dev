"""Independent arithmetic and rejection tests for the timed C++ offsets."""
from fractions import Fraction
import json
from pathlib import Path
import shutil
import tempfile
import unittest

if __package__:
    from . import replay
else:
    import replay


class Replay(unittest.TestCase):
    def test_rates(self):
        actual = replay.review()
        def cs(t):
            return int(100*Fraction(str(t)))

        total = 0
        for name,count in (("fixed",500),("adaptive",3500)):
            times = actual["cpu_seconds"][name]
            self.assertEqual(len(times),3)
            # Sample total covers 375 years. Three times that is the 1,125
            # years of replay per interval under the assumed linear rate.
            total += sum(map(cs,times))*3*count
            self.assertEqual(actual["replayed_years"][name],count*1125)
        self.assertAlmostEqual(actual["revised_replay_hours"],total/360000)
        self.assertAlmostEqual(actual["revised_total_hours"],
                               (84177*40000+10263*3200+53*66700+total)/360000)

    def test_rejections(self):
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)/"trial"
            shutil.copytree(replay.OUT,d)
            path = d/"records.json"
            original = path.read_text()
            replay.review(d)
            for i,k,v in [(0,"tick",1),(3,"left","0"*64),(5,"offset",123),
                          (2,"input","1"*64),(1,"probe_steps",3),(4,"cpu_seconds",0)]:
                with self.subTest(field=k):
                    data = json.loads(original)
                    data[i][k] = v
                    path.write_text(json.dumps(data))
                    with self.assertRaises(ValueError):
                        replay.review(d)
            path.write_text(original)
            shutil.copyfile(d/"fixed-125.time",d/"fixed-25.time")
            with self.assertRaises(ValueError):
                replay.review(d)


if __name__=="__main__":
    unittest.main()
