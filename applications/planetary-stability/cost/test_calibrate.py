"""Independent checks for the CPU and elapsed-time calculations."""
from pathlib import Path
import json
import shutil
import tempfile
import unittest

if __package__:
    from . import calibrate as m
else:
    import calibrate as m


class Timings(unittest.TestCase):
    def test_baseline(self):
        times = {key:m.c.cpu_time(m.c.DATA/(key+".time"))
                 for key in ("worker","prepare","join")}
        self.assertEqual(times,dict(worker=841.77,prepare=102.63,join=.53))
        z = m.recalculate(times,128,0,200000)["projection"]
        self.assertAlmostEqual(z["cpu_hours"],35881907/3600)
        wall = m.time_projection(m.c.DATA,128,25,200000)
        t = wall["measured_wall_seconds"]
        self.assertAlmostEqual(t["worker"],879.18)
        self.assertAlmostEqual(t["prepare"],108.46)
        self.assertAlmostEqual(t["join"],.56)
        # 16 waves of workers, every wave contains a 225 year offset.
        # The four join levels take 25, 2, 1, 1 waves. The last stage
        # can begin exactly when the generator finishes all 800,000 years.
        stage = ((879.18 + .9*108.46)*16 + .56*29)*1.25/3600
        ready = 3200*108.46*1.25/3600
        result = wall["schedule_at_measured_wall_rates"]
        self.assertAlmostEqual(result["elapsed_hours"],ready+stage)
        self.assertAlmostEqual(result["delayed_reservation_core_hours"],ready+20*128*stage)
        self.assertAlmostEqual(result["immediate_reservation_core_hours"],ready+128*(ready+stage))

    def test_elapsed(self):
        with tempfile.TemporaryDirectory() as d:
            f = Path(d)/"test.time"
            def write(clock):
                f.write_text("   Elapsed (wall clock) time (h:mm:ss or m:ss): "+clock+"\n")
            for s,t in [("0:00.01",.01),("20:22.33",1222.33),("1:02:03",3723)]:
                write(s)
                self.assertAlmostEqual(m.elapsed(f),t)
            for s in ["0:00","x","0:70","1:66:03","-2:01"]:
                write(s)
                with self.assertRaises(ValueError):
                    m.elapsed(f)

    def test_scale_and_replay(self):
        times = dict(worker=900,prepare=125,join=1.5)
        for ready in (0,150000,200000,1000000):
            expected = (40000*900 + (5500000-ready)*.5 + 66700*1.5)*1.1/3600
            x = m.recalculate(times,64,10,ready)["projection"]
            self.assertAlmostEqual(x["cpu_hours"],expected)

    def test_wrong_command(self):
        with tempfile.TemporaryDirectory() as d:
            for k in ("worker","prepare","join"):
                shutil.copyfile(m.c.DATA/(k+".time"),Path(d)/(k+".time"))
            # These are genuine times but they correspond to the old full kit.
            with self.assertRaisesRegex(ValueError,"wrong command"):
                m.checked_times(Path(d))

    def test_complete_rebuild(self):
        folder = m.c.BASE/"rebuild"
        times = m.validate(folder)
        self.assertEqual(m.compare_witnesses(folder),{k:25 for k in
            ("proposals","endpoint_pairs","sources","assumption_logs","objects")})
        self.assertTrue(all(x["identical"] for x in
                            m.c.read(folder/"programs.json")["programs"].values()))
        self.assertAlmostEqual(m.recalculate(times,128,0,200000)["projection"]["cpu_hours"],
            (40000*times["worker"]+21200*times["prepare"]+66700*times["join"])/3600)

    def test_corruption(self):
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)/"test"
            shutil.copytree(m.c.BASE/"rebuild",folder)
            f = folder/"worker.time"
            f.write_text(f.read_text()+"\n")
            with self.assertRaisesRegex(ValueError,"changed worker.time"):
                m.validate(folder)

    def test_wrong_input_after_rehash(self):
        cases = [
            ("advance",lambda t:t.update(source="0"*64),"wrong generator result"),
            ("annual",lambda t:t[11]["artifacts"].update({"right.txt":"1"*64}),
             "different common endpoint"),
            ("annual",lambda t:t[10].update(proposal="2"*64),"different data"),
            ("join",lambda t:t["children"].reverse(),"first join children")]
        for name,change,reason in cases:
            with self.subTest(case=reason), tempfile.TemporaryDirectory() as d:
                folder = Path(d)/"test"
                shutil.copytree(m.c.BASE/"rebuild",folder)
                f = folder/(name+".json")
                record = m.c.read(f)
                change(record)
                f.write_text(json.dumps(record))
                data = folder/"measurement.json"
                info = m.c.read(data)
                info["files"][f.name] = m.c.digest(f)
                data.write_text(json.dumps(info))
                with self.assertRaisesRegex(ValueError,reason):
                    m.validate(folder)


if __name__=="__main__":
    unittest.main()
