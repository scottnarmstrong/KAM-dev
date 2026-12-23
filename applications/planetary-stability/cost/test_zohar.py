"""Verify the allocation note against its source timers and calendar."""
import math
from pathlib import Path
import re
import unittest

if __package__:
    from . import estimate as c
    from . import calibrate as z
    from . import basis, blocks, boundary, generator, joins, replay, steps
else:
    import estimate as c
    import calibrate as z
    import basis, blocks, boundary, generator, joins, replay, steps

APP = Path(__file__).resolve().parents[1]
NOTE = (APP/"ZOHAR.md").read_text()
EXTENDED = (APP/"cost/BLOCKS.md").read_text()


def rows(text, first):
    """Read one markdown table by its header. Ignore presentation markup."""
    lines = text.splitlines()
    start, = [i for i,line in enumerate(lines) if line.startswith("| "+first+" |")]
    result = []
    for line in lines[start+2:]:
        if not line.startswith("|"):
            break
        cells = [re.sub(r"\[([^\]]+)\]\([^)]+\)",r"\1",s.strip().replace("**",""))
                 for s in line.strip("|").split("|")]
        result.append(cells)
    return result


def clocks():
    for folder in ("measurements","rebuild","clean"):
        data = c.BASE/folder
        yield data, c.measurements() if folder=="measurements" else z.validate(data)


class PublishedNumbers(unittest.TestCase):
    def test_budget_export(self):
        guide = (APP/"cost/README.md").read_text()
        # The two commands should select exactly the same files.
        def selection(text, start, stop):
            body = text.split(start,1)[1].split(stop,1)[0].replace("\\\n"," ")
            return body.split()
        paths = selection(NOTE,"HEAD:applications/planetary-stability","```")
        self.assertEqual(paths,selection(guide,"/applications/planetary-stability/%s\\n'",
                                         "| git sparse-checkout"))
        self.assertEqual(len(paths),len(set(paths)))
        self.assertTrue(all((APP/p).exists() for p in paths))
        self.assertTrue({"cost/Allocation.lean","cost/basis.py","cost/estimate.py",
                         "cost/measurements","cost/rebuild","cost/clean"}<=set(paths))
        for name in ("test_estimate","test_calibrate"):
            self.assertIn(f"cost/{name}.py",paths)

    def test_components(self):
        tables = rows(NOTE,"Work")
        self.assertEqual(len(tables),5)
        times = c.measurements()
        base = c.estimate(times)
        for i,k in enumerate(("prove","replay","joins","serial")):
            self.assertEqual(tables[i][-1],f"{base['cpu_by_component'][k]:,.3f}")
        self.assertEqual(tables[-1][-1],f"{base['cpu_hours']:,.3f}")
        self.assertEqual([r[2] for r in tables[:4]],
                         ["841.77","0.41052","0.53","0.41052"])
        self.assertEqual([r[1].split()[0] for r in tables[:4]],
                         ["40,000","4,500,000","66,700","800,000"])
        self.assertIn(f"{round(3600*base['cpu_hours']):,} CPU-seconds",NOTE)
        self.assertEqual(round(base["cpu_hours"],-3),10000)
        intro = NOTE.split("## Four numbers to add")[0]
        self.assertIn(f"{10000-base['cpu_hours']:.1f} CPU-hours",intro)
        pilots = [z.recalculate(q,128,0,200000)["projection"]["cpu_hours"] for _,q in clocks()]
        self.assertIn(f"{pilots[1]:,.0f} and {pilots[2]:,.0f} CPU-hours",intro)
        self.assertIn(f"{pilots[0]*1.25:,.0f}",intro)

    def test_milestones(self):
        import sys
        sys.path.insert(0,str(APP))
        from million import milestone
        doc = (APP/"reports/milestones/README.md").read_text()
        data = rows(doc,"Forward years")
        years = [50000,100000,170000,200000,250000,1000000]
        self.assertEqual(len(data),len(years))
        for cells,y in zip(data,years,strict=True):
            group = milestone.plan(y)
            self.assertEqual(cells[:3],[f"{v:,}" for v in
                             (y,group["worker_jobs"],group["join_jobs"])])
            costs = [milestone.price(group,r)["active_cpu_hours"] for _,r in clocks()]
            self.assertEqual(cells[3:],[f"{v:,.3f}" for v in costs+[costs[-1]*1.25]])
            if y==170000:
                self.assertIn(cells[3]+" active CPU-hours",NOTE)
                self.assertIn(cells[5],NOTE)
        latest = milestone.price(milestone.plan(250000,250000),c.measurements())
        self.assertIn(f"{latest['active_cpu_hours']:,.3f} active CPU-hours",doc)
        for key in ["assemble","audit"]:
            time = c.cpu_time(APP/f"reports/milestones/{key}.time")
            self.assertIn(f"{time:.2f}",doc)

    def test_longest_replay(self):
        def price(d):
            worker,prep = (c.cpu_time(d/(k+".time")) for k in ("worker","prepare"))
            return worker+225*prep/250
        observed = c.cpu_time(APP/"reports/edge/worker.time")
        original = price(c.DATA)
        doc = (APP/"reports/edge/README.md").read_text()
        self.assertIn(f"{observed:,.2f} CPU-seconds",NOTE)
        self.assertIn(f"{(observed/original-1)*100:.2f}% more",NOTE)
        self.assertIn(f"{original:,.3f}",NOTE)
        self.assertIn(f"{price(c.BASE/'clean'):,.3f}",doc)
        self.assertIn(f"{original:,.3f}",doc)
        for label in ("worker","join","reuse","advance","resume"):
            actual = c.cpu_time(APP/f"reports/edge/{label}.time")
            self.assertIn(f"[{actual:,.2f}]({label}.time)",doc)
        self.assertEqual(c.read(APP/"reports/edge/verified.json")["steps"],3328)

    def test_step_counts(self):
        result = steps.compare()
        self.assertEqual(result,c.read(c.BASE/"calendar/steps.json"))
        table = rows(EXTENDED,"Interval in years")
        for cells,r in zip(table,result["external_files"],strict=True):
            group = [f"{r['first']:,}–{r['last']:,}"]
            self.assertEqual(cells,group+[f"{r[k]:,}" for k in ("slots","steps","minimum","maximum")])
        self.assertEqual(sum(result["external_histogram"].values()),10000)
        self.assertEqual(sum(int(v)*n for v,n in result["external_histogram"].items()),32163699)
        total = (35881907-841.77*136301/3230)/3600
        self.assertAlmostEqual(result["proportional_first_250000_hours"],total)
        self.assertIn(f"{total:,.3f} CPU-hours",EXTENDED)
        for text in (EXTENDED,NOTE):
            self.assertIn(f"{result['average']:,.4f}",text)
            self.assertIn(f"{result['uniform_one_percent_change_hours']:.2f}",text)

    def test_serial_generator(self):
        timing = generator.review()
        data = rows(EXTENDED,"Generator start")
        records = c.read(generator.OUT/"trials.json")
        self.assertEqual(len(data),3)
        for r,v in zip(data,records,strict=True):
            fields = [v["first"],v["last"],v["last"]-v["first"],v["steps"],v["half_steps"]]
            self.assertEqual(r,[f"{n:,}" for n in fields]+[f"{v['cpu_seconds']:.2f}"])
        for key in ("isolated_serial_hours","revised_total_hours"):
            for text in (EXTENDED,NOTE):
                self.assertIn(f"{timing[key]:,.3f}",text)
        self.assertIn(f"{timing['cpu_seconds']:.2f} / {timing['years']}",NOTE)
        self.assertIn(f"{timing['seconds_per_year']:.9f}",EXTENDED)

    def test_worker_replay(self):
        timing = replay.review()
        measured = timing["cpu_seconds"]
        table = rows(EXTENDED,"Years to advance")
        self.assertEqual(len(table),3)
        for i,k in enumerate(replay.OFFSETS):
            self.assertEqual(table[i],[str(k),f"{128*k:,}",f"{measured['fixed'][i]:.2f}",
                                        f"{measured['adaptive'][i]:.2f}"])
        for k in ("revised_replay_hours","revised_total_hours"):
            for text in (EXTENDED,NOTE):
                self.assertIn(f"{timing[k]:,.3f}",text)
        for values in measured.values():
            self.assertIn(f"{sum(values):.2f} / 375 = {sum(values)/375:.6f}",EXTENDED)

    def test_export(self):
        data = APP/"reports/transfer"
        proposal = sum(a["bytes"] for a in c.read(c.BASE/"early/annual.json"))
        packs = c.read(data/"transfer.json")["compressed_packs_bytes"]
        self.assertIn(f"{proposal:,} bytes",EXTENDED)
        self.assertIn(f"{packs:,} bytes",EXTENDED)
        self.assertIn(f"{c.cpu_time(data/'replay.time'):.2f} CPU-seconds",EXTENDED)

    def test_table_costs_are_separate(self):
        annual = APP/"reports/survey/annual"
        d = c.read(annual/"default.json")
        old = c.read(annual/"timing.json")
        clocks = d["generation"]["process"]
        total = clocks["user"]+clocks["system"]
        for proc in (old["reassembly"],d["generation"]):
            for part in ("join","read"):
                self.assertIn(f"{proc['driver'][part]['cpu']:.2f}",NOTE)
        self.assertIn(f"{total:,.2f} CPU-seconds",NOTE)
        self.assertIn("These measurements do not enter the four cost terms.",NOTE)
        self.assertEqual(set(c.estimate(c.measurements())["cpu_by_component"]),
                         {"prove","replay","joins","serial"})

    def test_strict_budget(self):
        data = basis.verify()
        grid = data["grid"]
        self.assertEqual(grid["joins_by_level"],[62500,3920,260,20])
        self.assertEqual(grid["replay_generator_units"]+grid["serial_generator_units"],21200)
        for folder,measurement in clocks():
            row = data[folder.name]
            self.assertEqual(row["total_cs"],sum(row["component_cs"].values()))
            rates = {k:v["total_cs"] for k,v in row["timers"].items()}
            self.assertEqual(rates,{k:round(measurement[k]*100) for k in rates})
            fixed = 21200*rates["prepare"]+66700*rates["join"]
            limits = row["largest_aligned_worker_cs_at_10000_hours_by_allowance_percent"]
            budget = 10000*basis.PER_HOUR*100
            for extra,t in limits.items():
                self.assertLessEqual((40000*t+fixed)*(100+int(extra)),budget)
                self.assertGreater((40000*(t+1)+fixed)*(100+int(extra)),budget)
                if folder.name=="measurements":
                    self.assertIn(f"{t/100:.2f} seconds",NOTE)

    def test_repeats(self):
        pilots = rows(NOTE,"Run")
        self.assertEqual(len(pilots),3)
        allocations = rows(NOTE,"Conditions")
        self.assertEqual(len(allocations),6)
        for i,(home,measurement) in enumerate(clocks()):
            row = pilots[i]
            self.assertEqual(row[1:4],[f"{measurement[k]:,.2f}" for k in ("worker","prepare","join")])
            busy = z.recalculate(measurement,128,25,200000)["projection"]
            raw = z.recalculate(measurement,128,0,200000)["projection"]
            wall = z.time_projection(home,128,25,200000)["schedule_at_measured_wall_rates"]
            self.assertEqual(row[-2:],[f"{r['cpu_hours']:,.0f}" for r in (raw,busy)])
            a,b = (0,1) if i==0 else (i+1,i+3)
            allocated = [(wall if i==0 else busy)["delayed_reservation_core_hours"],
                         wall["delayed_reservation_core_hours" if i else
                              "immediate_reservation_core_hours"]]
            for k,time in zip((a,b),allocated):
                self.assertEqual(allocations[k][1:],[f"{time:,.0f}",f"{1000*math.ceil(time/1000):,}"])
            self.assertIn(f"{raw['cpu_hours']:,.3f}",NOTE)

    def test_schedule(self):
        rates = c.measurements()
        schedule = rows(NOTE,"Proof workers + one generator")
        self.assertEqual([r[0] for r in schedule],["64","96","128","256"])
        for row in schedule:
            n = int(row[0])
            p = c.estimate(rates,workers=n,margin=25)
            delay = p["delayed_start_hours"]
            self.assertEqual(row[1:],[f"{p['elapsed_hours']:.2f}",f"{delay:.2f} h" if round(delay,2) else "0 h",
                f"{p['delayed_reservation_core_hours']:,.0f}",f"{p['immediate_reservation_core_hours']:,.0f}"])
        p = c.estimate(rates,ready=250000)
        self.assertIn(f"{p['cpu_hours']:,.3f}",NOTE)
        scenario = z.time_projection(c.DATA,128,25,250000)["schedule_at_measured_wall_rates"]
        self.assertIn(f"{scenario['elapsed_hours']:.2f} hours",NOTE)
        for k in ["delayed_reservation_core_hours","immediate_reservation_core_hours"]:
            self.assertIn(f"{scenario[k]:,.0f}",NOTE)

    def test_temporary_and_retained_files(self):
        tables = rows(EXTENDED,"250-year sample")
        self.assertEqual(len(tables),2)
        q = c.measurements()
        base = sum(r["bytes"] for r in c.read(c.DATA/"annual.json"))
        self.assertIn(f"{40000*base/1e12:.2f} TB",EXTENDED)
        for i,k in enumerate(("early","late")):
            folder = c.BASE/k
            raw = c.read(folder/"annual.json")
            source = sum(r["bytes"] for r in raw)
            disk = max(r["stats"]["scratch_bytes"] for r in raw)
            memory = max(r["stats"]["worker_peak_KiB"] for r in raw)
            packs = sum(r["bytes"] for r in c.read(folder/"packs.json"))
            gb = (packs*4000+q["bytes_join"]*66700)/1e9
            self.assertEqual(tables[i][1:],[f"{v:,}" for v in (source,disk,memory,packs)]+
                             [f"{4000*source/1e12:.2f}",f"{gb:.2f}"])

    def test_measured_joins(self):
        sample = joins.review(c.BASE/"joins",c.BASE/"early")
        edge = boundary.review()
        values = [sample["level_one_only_hours"],sample["all_levels_hours"],
                  sample["level_one_only_hours"]+edge["level_two_change_hours"]]
        for hours in values:
            self.assertIn(f"{hours:,.3f}",EXTENDED)
        self.assertIn(f"{sum(sample['cpu_seconds']):.2f} CPU-seconds",EXTENDED)
        self.assertIn(f"{sample['mean_cpu']:.4f}",EXTENDED)
        self.assertIn(f"{edge['cpu_seconds']['upper']:.2f} CPU-seconds",EXTENDED)
        self.assertIn(f"{edge['steps']:,} accepted steps",EXTENDED)

    def test_cold_start(self):
        rates = c.measurements()
        base = c.estimate(rates,workers=64,ready=0,margin=25)
        self.assertIn(f"{base['cpu_hours']:,.3f} active CPU-hours",NOTE)
        self.assertIn(f"{base['first_stage_inputs_hours']:.2f} hours",NOTE)
        self.assertIn(f"{base['elapsed_hours']:.2f} hours",NOTE)
        for k in ("delayed_reservation_core_hours","immediate_reservation_core_hours"):
            self.assertIn(f"{base[k]:,.0f}",NOTE)
        bare = c.estimate(rates,ready=0)
        self.assertIn(f"{bare['cpu_by_component']['serial']:.3f}",NOTE)
        self.assertIn(f"{bare['first_stage_inputs_hours']:.3f}",NOTE)
        self.assertIn(f"{bare['cpu_hours']:,.3f}",NOTE)

    def test_ten_offsets(self):
        times = rows(EXTENDED,"Offset")
        tab = rows(EXTENDED,"Ten-worker sample")
        self.assertEqual(len(times),11)
        self.assertEqual(len(tab),6)
        for k,mode in enumerate(["early","late"]):
            observed = blocks.review(c.BASE/mode,k==1)
            measured = observed["worker_cpu_seconds"]
            fmt = ",.4f" if k else ",.2f"
            self.assertEqual([r[2+2*k] for r in times],[format(x,fmt) for x in measured+[sum(measured)]])
            self.assertIn(f"{sum(measured):,.2f} CPU-seconds",NOTE)
            for i,rate in enumerate(["original","repeat","clean"]):
                v = observed["projections"][rate]
                self.assertEqual(tab[k*3+i][-2:],[f"{v[t]:,.1f}" for t in
                                 ("active_cpu_hours","with_allowance")])
            self.assertIn(f"{observed['projections']['original']['active_cpu_hours']:,.0f}",NOTE)


if __name__=="__main__":
    unittest.main()
