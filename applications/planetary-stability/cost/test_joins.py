"""Independent arithmetic and rejection tests for the compressed join benchmark."""
from fractions import Fraction
from pathlib import Path
import shutil
import tempfile
import unittest

if __package__:
    from . import joins as j
else:
    import joins as j

PREFIX = j.c.BASE/"early"
STUDY = j.c.BASE/"joins"


class JoinMeasurements(unittest.TestCase):
    def test_from_seconds(self):
        actual = j.review(STUDY,PREFIX)
        self.assertEqual(len(actual["cpu_seconds"]),15)
        durations = []
        for i in range(15):
            raw = (STUDY/f"join{i}.time").read_text().splitlines()
            durations.append(sum(Fraction(s.split()[-1]) for s in raw
                                 if s.strip().startswith(("User time ","System time "))))
        mean = sum(durations)/15
        self.assertAlmostEqual(actual["mean_cpu"],float(mean))
        baseline = Fraction(35881907,3600)
        delta = mean-Fraction(53,100)
        self.assertAlmostEqual(actual["level_one_only_hours"],float(baseline+delta*62500/3600))
        self.assertAlmostEqual(actual["all_levels_hours"],float(baseline+delta*66700/3600))

    def test_wrong_command(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)/"changed"
            shutil.copytree(STUDY,folder)
            shutil.copyfile(folder/"join2.time",folder/"join3.time")
            with self.assertRaisesRegex(ValueError,"invocation"):
                j.review(folder)

    def test_reuse(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)/"changed"
            shutil.copytree(STUDY,folder)
            (folder/"join0.txt").write_text("Reused slot00000.xz\n")
            with self.assertRaisesRegex(ValueError,"cached"):
                j.review(folder)


if __name__=="__main__":
    unittest.main()
