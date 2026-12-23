"""Cross-check replay accounting and the interpretation of the two experiments."""
import copy
from fractions import Fraction
import unittest

if __package__:
    from . import blocks as b
    from .estimate import estimate, measurements
else:
    import blocks as b
    from estimate import estimate, measurements


class Blocks(unittest.TestCase):
    def test_cached_run_is_not_a_calibration(self):
        import json
        import shutil
        import tempfile
        from pathlib import Path
        folder = b.BASE/"late"
        rows,packs = b.validate_chain(folder,True)
        notes = (folder/"work.txt").read_text()
        reports = [json.loads(s) for s in notes.splitlines() if s.startswith('{"level":')]
        self.assertAlmostEqual(b.recheck(folder,notes,reports),4.92)
        with tempfile.TemporaryDirectory() as work:
            scratch = Path(work)
            shutil.copyfile(folder/"recheck.time",scratch/"local.time")
            shutil.copyfile(folder/"recheck.txt",scratch/"work.txt")
            with self.assertRaisesRegex(ValueError,"worker reports"):
                b.timers(scratch,rows,packs,True)
            shutil.copyfile(folder/"recheck.time",scratch/"recheck.time")
            old = (folder/"recheck.txt").read_text()
            for a,d in [("Reused slot00000.xz","Reused slot00001.xz"),
                        ("LocalCertified.nearby","LongCertified.nearby")]:
                (scratch/"recheck.txt").write_text(old.replace(a,d,1))
                with self.assertRaises(ValueError):
                    b.recheck(scratch,notes,reports)

    def test_reference(self):
        v = measurements()
        times = [float(Fraction("841.77")+i*Fraction("102.63")/10) for i in range(10)]
        for ready in (0,200000,250000,1000000):
            r = b.projection(times,v,ready,25)
            self.assertAlmostEqual(r["workers_with_replay"],9353+513.15)
            self.assertAlmostEqual(r["with_allowance"],estimate(v,margin=25,ready=ready)["cpu_hours"])
            self.assertAlmostEqual(r["serial"],(1000000-ready)*102.63/250/3600)

    def test_increment(self):
        # Adding one second at one offset costs one second for each of 4,000 intervals.
        v = measurements()
        before = b.projection([800]*10,v,200000,0)
        after = b.projection([800]*9+[801],v,200000,0)
        self.assertAlmostEqual(4000/3600,after["active_cpu_hours"]-before["active_cpu_hours"])
        for bad in ([800]*9,[800]*11,[800]*9+[0]):
            with self.assertRaises(ValueError):
                b.projection(bad,v,200000,25)

    def test_chain(self):
        for scope in ("early","late"):
            local = scope=="late"
            folder = b.BASE/scope
            rows,packs = b.validate_chain(folder,local)
            b.timers(folder,rows,packs,local)
            start = b.YEARS-b.SAVE if local else 0
            sig = b.digest(folder/"plan.json")
            tampered = copy.deepcopy(rows)
            tampered[25]["artifacts"]["left.txt"] = "0"*64
            for bad in (rows[:-1],rows[::-1],tampered):
                with self.assertRaises(ValueError):
                    b.annual(bad,sig,start)
            label = "LocalCertified" if local else "LongCertified"
            log = (folder/"assumptions.txt").read_text()
            with self.assertRaises(ValueError):
                b.assumptions(log,label,not local,start)
            with self.assertRaises(ValueError):
                b.assumptions(log.replace("Quot.sound","unlisted"),label,local,start)
            with self.assertRaises(ValueError):
                b.assumptions(log.replace(b.module(start),b.module(start+1)),label,local,start)


if __name__=="__main__":
    unittest.main()
