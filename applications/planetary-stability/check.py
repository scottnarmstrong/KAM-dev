#!/usr/bin/env python3
"""Check the evidence index, assumptions and CPU arithmetic. No proof regeneration."""
from fractions import Fraction
from pathlib import Path
import json
import re
import sys

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE))
from checks import edge, inverses, ledger, minimum, stress, survey, systems, trials
from checks.common import DATA, assumptions, c, check, record
from cost import basis, blocks, boundary, generator, joins, replay, steps
from million.view import verify as viewer
from src import model


def manifest():
    entries = {}
    for line in (BASE / "SHA256SUMS").read_text().splitlines():
        sha, rel = line.split("  ", 1)
        f = BASE / rel
        check(rel not in entries and f.resolve().is_relative_to(BASE), f"bad path {rel}")
        check(not f.is_symlink() and f.is_file() and c.digest(f) == sha, f"changed {rel}")
        entries[rel] = sha
    for folder in ("reports", "inputs", "cost/measurements", "cost/calendar", "cost/rebuild",
                   "cost/clean", "cost/generator", "cost/joins", "cost/early", "cost/replay", "cost/late", "million/seeds"):
        for f in (BASE / folder).rglob("*"):
            if f.is_file() and f.suffix != ".md":
                check(f.relative_to(BASE).as_posix() in entries, f"unlisted {f.name}")
    print(f"PASS  {len(entries)} hashes, including timing and theorem records")


def solar():
    check(model.manifest() == c.read(BASE / "inputs/model.json"), "epoch conversion")
    for y, steps, swaps in [(170000, 21922591, 1254), (200000, 25763427, 1462)]:
        a, b = record(f"external-{y}"), record(f"radial-{y}")
        run = record(f"integration-{y}")
        finish = y == 200000
        check(a["model"] == b["model"] == "SS9-1969" and
              a["production"] == a["complete"] == run["complete"] == finish and
              run["files"][-1]["through"] == y and run["files"][-1]["target"] == 200000
              and run["steps"] == steps and run["blocks"]*25 == y and
              a["direction"] == "forward" and
              a["years"] == b["years"] == y and a["steps"] == b["steps"] == steps
              and 2*steps == 256*y + a["half_steps"], "external step counts")
        check(a["radial_reversals"] == b["transverse_roots"] == swaps and
              not b["unresolved_intervals"] and sum(b["integer_dates_by_sign"]) == y+1,
              "separate radial certificate")
    prefix = record("prefix-170000")["sha256"]
    last = record("integration-170000")["files"][-1]
    check(prefix["run.log"] == last["digest"] and prefix["annual.bin"] == last["annual_sha256"]
          and prefix["t170000.bin"] == last["end_sha256"] and
          all(f"t{y}.bin" in prefix for y in range(150000,170001,250)), "170,000-year prefix")
    env = c.read(c.DATA/"environment.json")
    overlap = record("overlap")
    archived = overlap["archive"]
    check(overlap["knots"] == 801 and overlap["through"] == 200000
          and c.digest(DATA/"direct.json") == overlap["survey"] == record("angles")["direct"]
          and prefix["t150000.bin"] == env["checkpoint_at_150000"]
          and prefix["t150250.bin"] == env["checkpoint_at_150250"] and
          all(archived[f"results/to200000/t{y}.bin"] == prefix[f"t{y}.bin"]
              for y in range(150250,170001,250)), "copied checkpoints")
    screen = record("screen-review-170000")
    check(c.digest(DATA/"screen-170000.json") == screen["result"] and
          screen["windows"] == 681 and screen["steps"] == 687 and
          screen["proposals_replayed"] and not screen["intervals_connected"], "local trials")
    old = record("previous-250-record")
    files = old["artifacts"]
    check(old["steps"] == 32351 and
          c.digest(DATA/"previous-250-theorem.txt") == files["SS9Certified.lean"] and
          c.digest(DATA/"previous-250-assumptions.txt") == files["SS9Certified.log"],
          "earlier chain")
    assumptions("previous-250-assumptions.txt", ["SS9Certified.accepted",
                "SS9Certified.orbit", "SS9Certified.epoch"], "SS9", 250, 128)
    seed = [json.loads(s) for s in (DATA/"previous-250.txt").read_text().splitlines()
            if s.startswith("{")]
    check(seed[0]["anchored"] and seed[0]["steps"] == old["steps"] and
          seed[1]["plan"] == old["plan"] and seed[1]["olean"] == files["SS9Certified.olean"]
          and seed[1]["native_decisions"] == seed[2]["leaves"] == 250 and
          seed[1]["ticks"] == seed[2]["ticks"] == [0,32000], "earlier import")
    pilot, radial = c.read(c.DATA/"verified.json"), record("first-25-crossing")
    check(radial["engine"] == pilot["engine"] and
          radial["annual_decisions"] == pilot["years"] and
          radial["steps"] == pilot["steps"] and
          radial["crossings"] == radial["observation_decisions"] == 1, "25-year crossing")
    print("PASS  nine epoch vectors, external counts, prior 250-year proof and new pilot")


def numerical_inputs():
    root = DATA/"numerical"
    direct = record("direct")
    survey = record("variations")
    start = c.read(root/"direct-start.json")
    tests = c.read(root/"direct-tests.json")
    build = c.read(root/"direct-build.json")
    other = c.read(root/"survey-start.json")
    run = c.read(root/"survey-run.monitor.json")
    full = c.read(root/"survey-build.json")
    check(c.digest(root/"direct-start.json") == direct["files"]["start.json"] and
          c.digest(root/"direct-tests.json") == start["tests"] and
          start["build"] == build["original_sha256"] == tests["build"] and
          start["source"] == c.digest(BASE/"million/collocation/run.py") and
          (start["years"],start["frequency"],start["nodes"],start["resets"]) ==
          (1000000,256,8,0), "direct inputs")
    check(c.digest(root/"survey-start.json") == survey["data"]["start.json"] and
          c.digest(root/"survey-build.json") == run["build"] and
          run["inputs"] == full["inputs"] and
          other["inputs"][other["checkpoint"]] == c.read(c.DATA/"environment.json")[
              "checkpoint_at_150000"] and
          other["inputs"]["build/million/monitored"] == run["inputs"]["build/million/monitored"],
          "survey inputs")
    for item in (build,run,other):
        for name, sha in item["inputs"].items():
            if name.startswith(("million/","src/","validate/","inputs/")):
                check(c.digest(BASE/name) == sha, "numerical source "+name)
    energy = c.read(root/"survey-energy.json")
    common = c.read(root/"survey-overlap.json")
    check(c.digest(DATA/"variations.json") == run["result"] == common["survey"] ==
          energy["survey"] and energy["model"] == c.digest(BASE/"inputs/model.json")
          and energy["reference"] == c.digest(BASE/"formal/SS9L/SizeRead.lean")
          and energy["all_fit"] and (common["start"],common["through"],common["frames"])
          == (150000,200000,201), "survey overlap and reference axes")
    check(c.cpu_time(root/"survey.time") == 11731.18 and
          c.cpu_time(root/"direct.time") == 6096.77 > direct["cpu_seconds"] > 6096,
          "numerical clocks")
    prefixes = c.read(root/"prefixes.json")
    for method, source, count in (("direct","direct",4),("survey","variations",5)):
        item = prefixes[method]
        check(item["source"] == c.digest(DATA/(source+".json")) and
              len(item["files"]) == count, "short run index")
    print("PASS  numerical solver sources, build records, comparisons and clocks")


def numerical():
    numerical_inputs()
    d, obs, obj = record("direct"), record("observations"), record("direct-table-lean")
    a, geom = record("variations"), record("geometry")
    cross, structure = record("comparison"), record("variation-checks")
    check(c.digest(DATA/"direct.json") == obs["source"] == obj["run"] == cross["source"]
          and d["files"]["extrema.f64"] == obj["raw"] and
          d["through"] == obs["through"] == obj["years"] == 1000000 and
          d["steps"] == obs["ticks"] == 256000000 and obs["observations"] == 256000001
          and obs["all_radii_in_bands"] and obs["all_energies_in_test_range"] and
          obs["blocks"] == obj["rows"] == obj["group"]*obj["decision_groups"] == 40000
          and obs["radial_switches"] == obj["sign_changes"] == 4212, "direct survey")
    check(c.digest(DATA/"variations.json") == geom["result"] == structure["survey"]
          == cross["reference"] and
          (a["start"],a["through"],a["steps"]) == (150000,1000000,108800000) and
          a["frequency"]*(a["through"]-a["start"]) == geom["times_examined"]-1
          and geom["bands_passed"] and structure["checked"] == 9400 and
          cross["common_points"] == 170001 and cross["directions_agree"] and
          cross["direct_switches"] == cross["comparison_switches"] == 3084,
          "second survey")
    peak = a["extrema"]["inverse"]
    check(peak == geom["frame"]["inverse"] and peak["year"] == 963496.296875 and
          .8*649995000 < peak["value"] < 649995000, "inverse reserve")
    print("PASS  numerical surveys over 1,000,000 and 850,000 years (sampled values only)")


def repeat_pilot():
    from cost import calibrate as m
    prices = basis.verify()
    for name in ("measurements","rebuild","clean"):
        times = c.measurements() if name=="measurements" else m.validate(c.BASE/name)
        result = c.estimate(dict(c.measurements(),**times))
        terms = {k:round(v*basis.PER_HOUR) for k,v in result["cpu_by_component"].items()}
        check(prices[name]["component_cs"]==terms and
              prices[name]["total_cs"]==sum(terms.values()),"independent cost calculation")
    print("PASS  independent worker, replay, join and serial costs in centiseconds for three pilots")
    old = c.read(c.DATA/"engine.json")
    engines = {}
    for trial in ["rebuild","clean"]:
        folder = BASE/"cost"/trial
        times = m.validate(folder)
        same = m.compare_witnesses(folder)
        check(all(value==25 for value in same.values()), "different annual proofs")
        engines[trial] = inventory = c.read(folder/"engine.json")
        program = c.read(folder/"programs.json")
        check(c.digest(folder/"engine.json")==program["engine"] and
              old["environment"]==program["environment"]==inventory["environment"],
              "engine environment")
        for key,row in program["programs"].items():
            f = "formal/build/million/"+key
            check(row["identical"] and inventory["files"][f]==row["sha256"]==
                  old["files"][f]==row["original"],"rebuilt program identities")
        check(c.read(folder/"result.json")["artifacts"] == c.read(c.DATA/"record.json")["artifacts"],
              "rebuilt final theorem artifacts")
        q = m.recalculate(times,128,0,200000)["projection"]
        print(f"PASS  {trial} 25-year pilot, {q['cpu_hours']:,.3f} projected CPU-hours at its rates")
    files = engines["clean"]["files"]
    objects = {k:v for k,v in files.items() if k.endswith(".olean")}
    sources = {k:v for k,v in files.items() if k.endswith(".lean")}
    check(len(sources)==len(objects)==126
          and all(c.digest(BASE/k.replace("formal/build/million/SS9L/","formal/SS9L/"))==v
                  for k,v in sources.items())
          and all(engines["rebuild"]["files"][k]==v for k,v in objects.items()),
          "rebuilt solar modules")
    previous = {k:v for k,v in old["files"].items() if k.endswith(".olean")}
    changed = {k for k in previous if previous[k]!=objects.get(k)}
    check(len(previous)==120 and changed=={"formal/build/SS9/Join150.olean",
          "formal/build/million/objects/SS9L/Reach.olean"}, "changed module inventory")


def calendar():
    # Compare the kit's actual schedule against the calculator rather than
    # verifying just two independently transcribed totals.
    folder = BASE/"cost/calendar"
    plans = [json.loads(row) for row in (folder/"calendar.jsonl").read_text().splitlines()]
    result = c.read(folder/"conditional.json")
    totals = result["calendar"]
    n, levels, offsets = c.layout()
    check(len(plans) == n == 20, "stage count")
    for j, p in enumerate(plans):
        check((p["stage"], p["first_year"], p["through_year"]) == (j,j*50000,(j+1)*50000)
              and p["uses_rebased_frame"] == (j>=3)
              and p["width"] == 16 and p["years_per_slot"] == 25
              and p["slots"] == [len(offsets), *levels], "stage layout")
    jobs = [sum(a["slots"][j] for a in plans) for j in range(len(levels)+1)]
    check(jobs == totals["levels"] and sum(jobs) == totals["tasks"] == 106700
          and totals["annual"] == jobs[0]*25 == 1000000
          and totals["extra_years"] == n*sum(offsets) == 4500000
          and sum(jobs[1:]) == 66700, "calendar cost inputs")
    rules = BASE/"million/kit/Annual.lean"
    first = ["SS9L.Annual."+s for s in ("Schedule.covered","million","fallback")]
    ends = [f"StageTest.prefix{i+1}" for i in range(n)]
    check(c.digest(rules) == result["inputs"]["rules"] and
          result["inputs"]["goals"] == first+ends, "conditional theorem list")
    files = result["files"]
    text = rules.read_bytes()+("".join("#print axioms "+s+"\n" for s in first)).encode()
    import hashlib
    check(hashlib.sha256(text).hexdigest() == files["Annual.lean"] and
          c.digest(folder/"StageTest.txt") == files["StageTest.lean"], "conditional sources")
    for k, names in [("Annual",first),("StageTest",ends)]:
        path = folder/(k+"-axioms.txt")
        check(c.digest(path) == files[k+".log"], "conditional assumptions")
        assumptions(path,names,"",0,0)
    print("PASS  plan of 40,000 proof tasks and 66,700 joins, 20 conditional endpoints")


def local_trials():
    env = c.read(c.DATA/"environment.json")
    notes = c.read(BASE/"million/seeds/manifest.json")
    trials = {item["year"]:item["checkpoint_sha256"] for item in notes["records"]
              if item["origin"]=="independent"}
    check(notes["survey"] == c.digest(DATA/"variations.json") and len(trials)==10,
          "local survey identity")
    trials[149750] = record("overlap")["archive"]["results/to150000/t149750.bin"]
    clean = c.digest(BASE/"cost/clean/engine.json")
    for year, steps in [(963496,128),(999999,131),(149750,128),(874433,130),
                        (958614,128),(959101,130)]:
        engine = env["engine_sha256"] if year in (963496,999999) else clean
        base = DATA/f"local-{year}"
        plan = c.read(base/"plan.json")
        raw, leaf = c.read(base/"record.json"), c.read(base/"leaf.json")
        start, stop = 128*year, 128*(year+1)
        check(plan["engine"]["signature"] == engine and
              plan["checkpoints"] == {str(year//250):trials[year//250*250]}
              and not plan["grid"]["anchored"] and plan["grid"]["start"] == start
              and plan["grid"]["stop"] == stop, "local trial origin")
        proof, files = raw["identity"], raw["artifacts"]
        check(proof == dict(plans=[c.digest(base/"plan.json")], years=1, start=start,
                            stop=stop, steps=steps, native_decisions=1,
                            origin="LocalCertified.origin"), "local coverage")
        check(leaf["plan"] == proof["plans"][0] and leaf["steps"] == steps
              and leaf["artifacts"]["left.txt"] == files["left.txt"]
              and leaf["name"] == f"LongFrom{start}To{stop}"
              and c.digest(base/"LocalCertified.txt") == files["LocalCertified.lean"]
              and c.digest(base/"LocalCertified-axioms.txt") == files["LocalCertified.log"],
              "local theorem and annual decision")
        names = ["LocalCertified.nearby","LocalCertified.at_origin"]
        assumptions(base/"LocalCertified-axioms.txt",names,"Long",1,128,first=start)
        imports = c.read(base/"imports.json")
        check(len(imports)==2 and all(r["theorems"]==names and
              r["olean"]==files["LocalCertified.olean"] and
              r["axioms"]==files["LocalCertified.log"] and
              all(r[x]==v for x,v in proof.items()) for r in imports), "local imports")
        check(c.cpu_time(base/"timing.time") > leaf["stats"]["cpu"], "local timer")
    print("PASS  six one-year proofs from separate starting states with repeat imports")


def census():
    d = DATA/"census"
    a, b = [c.read(d/(s+".json")) for s in ("RadialTable","FullCensus")]
    check(a["run"]==c.digest(DATA/"direct.json") and
          a["annual"]==record("direct")["files"]["annual.f64"]
          and c.digest(d/"RadialTable.json")==b["census"]
          and a["engine"]==b["engine"]==c.digest(c.DATA/"engine.json")
          and a["rows"]==1000001 and a["years"]==b["years"]==1000000
          and a["ordinary"]==4210 and a["double_year"]==[575130]
          and a["crossings"]==b["crossings"]==4212
          and a["group"]==25000 and a["decisions"]==b["decisions"]==40,
          "annual radii and census inputs")
    for name,obj in [("RadialTable",a),("FullCensus",b)]:
        files=c.read(d/(name+"-artifacts.json"))
        if name=="RadialTable":
            files=files["files"]
        compiled = a["modules"][name] if name=="RadialTable" else b["result"]
        check(files[name+".olean"] == compiled and
              files[name+".lean"] == c.digest(d/(name+".txt")) and
              files[name+".log"] == obj["audit"] == c.digest(d/(name+"-axioms.txt")),
              "census files")
        assumptions(d/(name+"-axioms.txt"),obj["targets"],"Radii",40,25000)
    print("PASS  4,212 tabulated crossings, physical conclusion conditional on paths")


def planets():
    a, b = record("kepler47-250"), record("kepler47-lean")
    table = BASE / "exoplanets/kepler47/table7.txt"
    check(c.digest(table) == a["model"]["sha256"] and
          [len(s.split()) for s in table.read_text().splitlines() if not s.startswith("#")]
          == [6]*7 and a["model"]["bodies"] == ["A","B","b","d","c"], "Table 7")
    check(a["years"] == 250 and a["steps"] == b["steps"] == 256000 == b["ticks"]
          and b["decisions"] == 500 and [a["orbits"][k]["positive_ray_crossings"]
          for k in ("B","b","d","c")] == [12259,1902,490,302], "Kepler-47")
    check(c.digest(DATA/"kepler47-theorem.txt") == b["files"]["K47Five.lean"] and
          c.digest(DATA/"kepler47-axioms.txt") == b["files"]["K47Five.log"]
          == b["files"]["FiveImport.log"], "Kepler-47 import")
    assumptions("kepler47-axioms.txt", ["K47Five.at_table", "K47Five.nearby"],
                "K47", 500, 512)
    folder = DATA/"kepler47"
    base, spec = [c.read(folder/(name+".json")) for name in ("record","plan")]
    archive = BASE/"exoplanets/kepler47/results/250"
    ids = {file:sha for sha,file in (s.split("  ",1) for s in
           (archive/"archive.sha256").read_text().splitlines())}
    check((spec["start"],spec["stop"],spec["unit"]) == (0,256000,512)
          and c.digest(folder/"plan.json")==b["plan"] and
          spec["checkpoints"]=={f"t{i}":ids[f"run/t{i}.bin"] for i in range(250)}
          and a==c.read(archive/"report/summary.json")
          and ids["report/exact.json"]==c.digest(archive/"report/exact.json")
          and base["files"]["K47Certified.olean"]==b["imported"] and
          base["files"]["K47Certified.lean"]==c.digest(folder/"K47Certified.txt")
          and base["files"]["K47Certified.log"]==c.digest(folder/"K47Certified-axioms.txt")
          and base["n"]==base["hi"]==256000 and base["lo"]==0 and
          base["leaves"]==[f"K47From{i*512}To{(i+1)*512}" for i in range(500)],
          "Kepler-47 full proof records")
    assumptions(folder/"K47Certified-axioms.txt",["K47Certified.accepted",
                "K47Certified.orbit","K47Certified.epoch"],"K47",500,512)
    year = record("kepler47-crossings-record")
    check(year["counts"] == [49,7,2,1] and year["n"] == 1024 and
          c.digest(DATA/"kepler47-crossings-K47Survey.txt") == year["files"]["K47Survey.lean"]
          and c.digest(DATA/"kepler47-crossings-K47Survey-axioms.txt")
          == year["files"]["K47Survey.log"], "one-year crossings")
    assumptions("kepler47-crossings-K47Survey-axioms.txt",
                ["K47Survey.nearby","K47Survey.epoch","K47Survey.separated"], "K47Survey", 1, 1024)
    boxes = c.read(BASE/"exoplanets/hr8799/stability/basic.json")["boxes"]
    check(len(boxes) == 5, "confinement table size")
    for i, row in enumerate(boxes):
        rho = Fraction(1,10**(14+i))
        check(Fraction(row["radius"]) == rho and row["years_each_direction"] == 10**(6+2*i)
              and Fraction(row["initial_position_AU"]) == 36*rho and
              Fraction(row["minimum_planet_AU"]) > Fraction("11.61999") and
              Fraction(row["minimum_solar_AU"]) > Fraction("13.79999"), "HR 8799 bounds")
    print("PASS  Kepler-47 theorem and assumption logs, HR 8799 comparison table")


if __name__ == "__main__":
    manifest()
    solar()
    numerical()
    repeat_pilot()
    calendar()
    local_trials()
    census()
    planets()
    systems.first_blocks()
    ledger.records()
    systems.extension()
    minimum.audit()
    systems.hr_reproduction()
    systems.binary_crossings()
    trials.sampled_trials()
    trials.archive_trials()
    trials.diagnostic("survey/grid")
    trials.diagnostic("trials")
    survey.frame_pairs()
    stress.audit()
    survey.survey_limits()
    survey.annual_decisions()
    survey.comparison()
    survey.census_repeat()
    survey.recovery()
    inverses.audit()
    trials.change_of_frame()
    trials.twice_in_one_year()
    trials.prefix_orbit()
    trials.transfer()
    trials.native_examples()
    trials.milestones()
    trials.partial_plan()
    for trial in ["early","late"]:
        folder = BASE/"cost"/trial
        block = blocks.review(folder,trial=="late")
        sig = c.read(folder/"plan.json")["engine"]["signature"]
        version = "measurements" if trial=="early" else "clean"
        check(sig==c.digest(BASE/"cost"/version/"engine.json"),"engine used for "+trial)
        rate = block["projections"]["original"]["active_cpu_hours"]
        print(f"PASS  {trial} 250-year proof records, {block['steps']:,} steps, "
              f"{rate:,.1f} projected CPU-hours with original generator and join rates")
    crossing = boundary.review()
    print(f"PASS  production checkpoint at year 250 and 275-year proof with {crossing['steps']:,} steps")
    sample = joins.review(BASE/"cost/joins",BASE/"cost/early")
    print(f"PASS  15 complete compact joins, {sample['mean_cpu']:.3f} CPU-seconds per join")
    offsets = replay.review()
    print(f"PASS  six timed C++ offsets, {offsets['revised_replay_hours']:,.3f} CPU-hours for replay at these rates")
    gen = generator.review()
    print(f"PASS  three single-thread C++ trials over {gen['years']} generator years")
    step_data = steps.compare()
    check(step_data==c.read(BASE/"cost/calendar/steps.json"),"25-year step data")
    print("PASS  step distributions in 10,000 external blocks and 22 Lean blocks")
    edge.audit()
    viewer.cheap()
    z = c.estimate(c.measurements())
    print(f"PASS  timing records and costs, {z['cpu_hours']:,.3f} projected CPU-hours")
    print("Record checks only. No trajectory generation or compiled Lean decisions were run.")
