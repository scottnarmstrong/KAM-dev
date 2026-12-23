"""Audit stored scientific checks without invoking the computational engines."""
import re
from .common import (BASE, DATA, PILOTS, assumptions, audit_names, c, check, compilation,
                     decision, record)


def first_blocks():
    folder = DATA/"external/first250"
    a = record("external/first250/summary")
    r = record("external/first250/radial")
    comp = record("external/first250/comparison")
    parts = record("external/first250/integration")
    original = record("integration-200000")
    source = record("overlap")["archive"]
    entries = lambda f: {k:h for h,k in (line.split("  ",1) for line in
                             (folder/f).read_text().splitlines())}
    inputs,outputs = entries("inputs.sha256"),entries("outputs.sha256")
    check(a["years"]==r["years"]==comp["years"]==250 and
          a["production"] and a["complete"] and
          parts["blocks"]==comp["blocks"]==10 and comp["lines"]==40 and
          parts["steps"]==a["steps"]==r["steps"]==32351 and a["half_steps"]==702 and
          r["transverse_roots"]==2 and not r["unresolved_intervals"], "first 250 external years")
    check(parts["files"]==[comp["reproduction"]] and
          original["files"][0]==comp["main_run"] and
          comp["annual_bytes"]==440*251 and comp["annual_sha256"]==
          comp["reproduction"]["annual_sha256"]==inputs["results/main/annual.bin"] and
          comp["checkpoints"]=={k:source["results/main/"+k] for k in ("t0.bin","t250.bin")}
          and all(inputs["results/main/"+k]==v for k,v in comp["checkpoints"].items())
          and all(outputs["audit/report250/"+f]==c.digest(folder/f)
                  for f in ("integration.json","summary.json")) and
          abs(c.cpu_time(folder/"first.time")-168.18)<1e-8, "ten-block external comparison")
    print("PASS  first 250 years of external solver records and fixed-degree clock")



def hr_reproduction():
    base = BASE/"exoplanets/hr8799"
    original = c.read(base/"stability/basic.json")
    fresh = record("hr8799-reproduction")
    table = base/"twist/panels.sha256"
    files = {f:d for d,f in (s.split("  ",1) for s in table.read_text().splitlines())}
    check(len(files)==4 and
          files["focus/center.json"]==original["bounds"]["center_sha256"]==
              c.digest(base/"twist/focus/center.json") and
          files["../orbit/proposal.json"]==c.digest(base/"orbit/proposal.json") and
          fresh["bounds"].pop("panels_sha256")==c.digest(table) and
          len(original["bounds"].pop("archive_sha256"))==64 and
          fresh==original, "HR 8799 comparison with rebuilt panels")
    print("PASS  HR 8799 confinement calculation and regenerated comparison agree")


def binary_endpoints(survey,shared):
    """Match the 500 half-years to each other, and the annual boundaries to the count proofs."""
    original = record("kepler47/modules")
    plan = record("kepler47/plan")
    root = "K47Certified"
    labels = [f"K47From{i*512}To{(i+1)*512}" for i in range(500)]
    check(original[root]==record("kepler47/record") and original[root]["leaves"]==labels and
          plan["checkpoints"]==shared and (plan["start"],plan["stop"],plan["unit"])==(0,256000,512),
          "Kepler-47 original plan")
    seen = set()

    def inspect(name):
        r = original[name]
        check(name not in seen and name==r["module"] and
              r["hi"]-r["lo"]==r["n"] and r["n"]>0 and
              all(re.fullmatch(r"[a-f0-9]{64}",v) for v in r["files"].values()),
              "Kepler-47 half-year record")
        seen.add(name)
        records = [inspect(child) for child in r["children"]]
        if not records:
            check(r["leaves"]==[name] and r["n"]==512 and r["lo"]==labels.index(name)*512
                  and re.fullmatch(r"[a-f0-9]{64}",r["proposal"]),"half-year inputs")
        else:
            check(len(records)<=16 and records[0]["lo"]==r["lo"] and records[-1]["hi"]==r["hi"] and
                  r["leaves"]==[x for item in records for x in item["leaves"]] and
                  r["proposal"] is None,"half-year join structure")
            for x,y in zip(records,records[1:]):
                check(x["hi"]==y["lo"] and x["files"]["right.txt"]==y["files"]["left.txt"],
                      "Kepler-47 adjacent half-year endpoints")
            if name!=root:
                check(r["files"]["left.txt"]==records[0]["files"]["left.txt"] and
                      r["files"]["right.txt"]==records[-1]["files"]["right.txt"],
                      "Kepler-47 join endpoints")
        return r

    inspect(root)
    check(seen==set(original) and len(seen)==536,"Kepler-47 half-year coverage")
    for j in range(250):
        current = survey[f"K47SurveyFrom{1024*j}To{1024*(j+1)}"]
        left,right = [original[k]["files"] for k in labels[2*j:2*j+2]]
        check(current["files"]["left.txt"]==left["left.txt"] and
              current["files"]["right.txt"]==right["right.txt"],"shared binary endpoints")
    early = record("kepler47/first-year-leaf")
    now = survey["K47SurveyFrom0To1024"]
    check(early["plan"]==record("kepler47-crossings-record")["plan"] and
          all(early[k]==now[k] for k in ("files","module","leaves","counts","n","proposal","proposal_bytes")),
          "Kepler-47 standalone first year")
    print("PASS  Kepler-47, all 251 common boundaries and the standalone first year")


def binary_crossings():
    dest = "kepler47-250-crossings"
    root = DATA/dest
    modules = record(dest+"/modules")
    name = "K47Survey"
    top = modules[name]
    spec = record(dest+"/plan")
    signature = c.digest(root/"plan.json")
    archive = BASE/"exoplanets/kepler47/results/250"
    ids = {file:sha for sha,file in (s.split("  ",1) for s in
           (archive/"archive.sha256").read_text().splitlines())}
    check((spec["start"],spec["stop"],spec["unit"])==(0,256000,1024)
          and spec["checkpoints"]=={f"t{i}":ids[f"run/t{i}.bin"] for i in range(250)}
          and ids["run/run.log"]==spec["report"],"binary survey sources")
    expected = [f"K47SurveyFrom{1024*j}To{1024*(j+1)}" for j in range(250)]
    check(top["leaves"]==expected and top["n"]==top["hi"]==256000 and top["lo"]==0 and
          top["counts"]==[12259,1902,490,302] and
          top["files"][name+".lean"]==c.digest(root/"statement.txt") and
          top["files"][name+".log"]==c.digest(root/"assumptions.txt"),"binary survey conclusion")
    visited = set()

    def visit(label):
        r = modules[label]
        check(label not in visited and label==r["module"] and signature==r["plan"] and
              r["lo"]<r["hi"] and r["n"]==r["hi"]-r["lo"] and len(r["counts"])==4,
              "binary proof record")
        visited.add(label)
        if not r["children"]:
            check(label in expected and r["n"]==1024 and r["leaves"]==[label]
                  and r["lo"]==1024*expected.index(label) and r["trimmed"]
                  and r["proposal_bytes"]>0 and re.fullmatch("[a-f0-9]{64}",r["proposal"]),
                  "binary proof leaf")
            return r
        parts = [visit(k) for k in r["children"]]
        check(1<=len(parts)<=16 and parts[0]["lo"]==r["lo"] and parts[-1]["hi"]==r["hi"]
              and r["leaves"]==[x for p in parts for x in p["leaves"]]
              and r["counts"]==[sum(p["counts"][i] for p in parts) for i in range(4)],
              "adding passage counts")
        for a,b in zip(parts,parts[1:]):
            check(a["hi"]==b["lo"] and a["files"]["right.txt"]==b["files"]["left.txt"],
                  "adjacent binary proofs")
        if label!=name:
            check(r["files"]["left.txt"]==parts[0]["files"]["left.txt"] and
                  r["files"]["right.txt"]==parts[-1]["files"]["right.txt"], "outer endpoints")
        return r

    visit(name)
    binary_endpoints(modules,spec['checkpoints'])
    check(visited==set(modules) and modules[expected[0]]["counts"]==[49,7,2,1],
          "complete crossing tree")
    assumptions(dest+"/assumptions.txt", ["K47Survey.nearby","K47Survey.epoch",
                "K47Survey.separated"], "K47Survey", 250, 1024)
    check((root/"imports.txt").read_text().count("Independent import passed 256000 steps, "
          "[12259, 1902, 490, 302] crossings, 250 native decisions")==2,
          "binary survey repeat imports")
    print("PASS  Kepler-47 survey over 250 years, crossing counts 12,259 / 1,902 / 490 / 302")



def inventory(path):
    table = {}
    for line in path.read_text().splitlines():
        sha,name = line.split("  ",1)
        check(name not in table and re.fullmatch(r"[a-f0-9]{64}",sha) and
              name and not name.startswith("/") and ".." not in name.split("/"),"manifest syntax")
        table[name] = sha
    check(table,"empty manifest")
    return table


def extension():
    end = 250000
    steps,exchanges = 32163699,1782
    d = DATA/"external"
    a,run,rad,full,forecast = [record(name) for name in (
        "external-250000","integration-250000","radial-250000","radial-250000-full","horizon-250000")]
    stamps = record("checkpoints-250000")
    files = run["files"]
    check(files==full["files"]==forecast["files"] and
          files[:-1]==record("integration-200000")["files"] and
          (files[-1]["path"],files[-1]["start"],files[-1]["target"])==("to250000",200000,end) and
          all(f["complete"] and f["through"]==f["target"] for f in files) and
          a["spans"]==[[f["scheme"],f["start"],f["through"]] for f in files],
          "external segment list")
    check(a["model"]==run["model"]==rad["model"]==full["model"]=="SS9-1969" and
          a["direction"]==run["direction"]=="forward" and
          a["method"]==run["method"]==rad["method"]==full["method"]=="mean" and
          a["radius"]==rad["rho"]==run["comparison"]["rho"]==1e-27 and
          run["rho"]==full["rho"]=="1/"+str(10**27) and
          a["complete"] and run["complete"] and a["production"] and
          a["frame_bounds"]==run["frame_bounds"] and a["basis_changes"]==[150000] and
          a["steps"]==run["steps"]==rad["steps"]==full["steps"]==steps and
          a["years"]==run["years"]==rad["years"]==full["years"]==25*run["blocks"]==end and
          a["half_steps"]==run["half_steps"]==2*steps-end*256,"external counts")
    check(rad["transverse_roots"]==full["transverse_roots"]==exchanges and
          not rad["unresolved_intervals"] and not full["unresolved_intervals"] and
          rad["integer_dates_by_sign"]==full["integer_dates_by_sign"] and
          sum(rad["integer_dates_by_sign"])==end+1 and
          a["radial_reversals"]==len(full["changes"])==rad["annual_sign_changes"] and
          exchanges==len(full["changes"])+2*len(full["pairs"]) and
          full["changes"][:1462]==record("radial-200000-full")["changes"] and
          all(0<=date<end and sign in (-1,1) for date,sign in full["changes"]) and
          all(x[0]<y[0] and x[1]==-y[1] for x,y in zip(full["changes"],full["changes"][1:])),
          "radial order records")
    check(forecast["through"]==end and forecast["production"] and
          forecast["status"].startswith("Future estimates only."),"conditional projections")
    check((stamps["start"],stamps["through"],stamps["stride"])==(200000,end,250) and
          set(stamps["archive"])=={f"results/to250000/t{n}.bin" for n in range(200000,end+1,250)}
          and stamps["archive"]["results/to250000/t200000.bin"]==files[-2]["end_sha256"] and
          c.digest(DATA/"external-250000.json")==stamps["report"] and
          c.digest(DATA/"integration-250000.json")==stamps["integration"] and
          c.digest(d/"report-250000-inputs.sha256")==stamps["inventory"], "saved checkpoint range")
    raw = {}
    for k,out in (
        ("report",{"summary":"external-250000","integration":"integration-250000"}),
        ("radial",{"summary":"radial-250000","exact/result":"radial-250000-full"}),
        ("horizon",{"summary":"horizon-250000"})):
        index = d/f"{k}-250000-inputs.sha256"
        inputs = inventory(index)
        produced = inventory(d/f"{k}-250000-outputs.sha256")
        prefix = f"audit/{k}250000/"
        check(c.digest(index)==produced[prefix+"inputs.sha256"] and
              all(c.digest(DATA/(name+".json"))==produced[prefix+file+".json"]
                  for file,name in out.items()), "analysis output "+k)
        data = {n:s for n,s in inputs.items() if n.startswith("results/")}
        if raw:
            check(data==raw,"external analysis on different archives")
        raw = data
    for part in files:
        p = "results/"+part["path"]+"/"
        check(raw[p+"run.log"]==part["digest"] and
              raw[p+"annual.bin"]==part["annual_sha256"] and
              raw[p+f"t{part['through']}.bin"]==part["end_sha256"],"segment digests")
    check(all(raw[k]==v for k,v in {**record("overlap")["archive"],**stamps["archive"]}.items()),
          "archived data")
    earlier,match = record("overlap"),record("overlap-250000")
    series = match["checkpoint_errors"]
    archive = dict(earlier["archive"])
    archive.update(stamps["archive"])
    del archive["results/to250000/t200000.bin"]
    archive["results/to250000/annual.bin"] = files[-1]["annual_sha256"]
    check((match["through"],match["years"],match["knots"])==(end,end+1,1001) and
          match["survey"]==earlier["survey"]==c.digest(DATA/"direct.json") and
          match["diagnostic"]==earlier["diagnostic"]==c.digest(BASE/"million/collocation/review.py") and
          match["archive"]==archive and
          series[:801]==earlier["checkpoint_errors"] and
          [row[0] for row in series]==list(range(0,end+1,250)) and
          all(len(row)==3 and 0<=row[1]<1e-16 and 0<=row[2]<1e-15 for row in series),
          "direct comparison and integer checkpoints")
    for idx,component in enumerate(["position_difference_AU","velocity_difference_AUyr"],1):
        field = "max_annual_"+component
        check(match["max_checkpoint_"+component]==max(row[idx] for row in series) and
              earlier[field]<=match[field]<1e-12, "difference maxima "+component)
    exact = d/"exact"
    details = sorted(exact.glob("*.json"))
    check(len(details)==13,"number of exact reports")
    for item in details:
        kind,year,part = item.stem.split("-")
        outputs = inventory(d/f"{kind}-{year}-outputs.sha256")
        check(year=="250000" and c.digest(item)==outputs[f"audit/{kind}{year}/exact/{part}.json"],
              "exact result "+item.name)
    bounds = record("external/exact/report-250000-summary")
    check(bounds["radius"]==run["rho"] and bounds["steps"]==steps and
          bounds["years"]==end and bounds["production"] and
          record("external/exact/radial-250000-summary")["transverse_roots"]==exchanges,
          "exact summary metadata")
    trace = record("external/tape-250000")
    traces = inventory(d/"tape-250000-outputs.sha256")
    check((trace["step"],trace["count"],trace["years"])==(1,end+1,end) and trace["full"] and
          c.digest(d/"tape-250000.json")==traces["audit/tape250000/meta.json"] and
          c.digest(d/"tape-250000-inputs.sha256")==traces["audit/tape250000/inputs.sha256"],
          "annual observation record")
    # The long timer measures the dual external integrator, not the serial proof kit.
    timing = d/"advance-250000.time"
    launch = record("external/advance-250000")
    source_file = d/"advance-250000-source.sha256"
    tag = "results/to250000/"
    check(launch["engine"]=="dual" and launch["through"]==end and
          launch["start"]=="results/to200000/t200000.bin" and
          launch["arguments"][2:5]==["50000","25","250"] and
          c.digest(d/"advance-250000.json")==raw[tag+"invocation.json"] and
          c.digest(source_file)==raw[tag+"source.sha256"] and
          inventory(source_file)[launch["start"]]==stamps["archive"][tag+"t200000.bin"] and
          c.digest(timing)==raw[tag+"timing.log"] and c.cpu_time(timing)==25455.96,
          "50,000-year dual external timer")
    clock = re.findall(r"^(\d+) years [|]",timing.read_text(),re.M)
    check(list(map(int,clock))==list(range(200025,end+1,25)), "external progress grid")
    from million import checkpoints as b
    pack = inventory(d/"inputs-250000.sha256")
    order = [(side,t) for side,first,last in (("early",0,150000),("later",150000,end))
             for t in range(first,last+1,250)]
    check(len(order)==1002 and list(pack)==[f"{s}/t{t}.bin" for s,t in order] and
          all(pack[f"{s}/t{t}.bin"]==b.checkpoint(s,t) for s,t in order) and
          list(inventory(d/"ss9-250000-inputs.tar.sha256"))==["ss9-250000-inputs.tar"],
          "portable input archive inventory")
    run_kit = record("external/transport")
    stage_list = BASE/"cost/calendar/calendar.jsonl"
    import json
    schedule = [json.loads(row) for row in stage_list.read_text().splitlines()]
    receipt = run_kit["kit_check"]
    check(run_kit["calendar"]==c.digest(stage_list) and not receipt["pilot"] and
          receipt["engine"]==c.digest(BASE/"cost/clean/engine.json") and
          (receipt["latest_input"],receipt["early"],receipt["later"])==(end,601,401) and
          run_kit["rejected"]=="ValueError: changed later checkpoint 250000" and
          [row["stage"] for row in run_kit["plans"]]==[0,3,4] and
          all({k:v for k,v in row.items() if k!="plan"}==schedule[row["stage"]]
              for row in run_kit["plans"]) and
          run_kit["dry_runs"]==[dict(stage=i,level=0,slot=1999,begin=50000*i+49975,
                                     end=50000*(i+1),first=49975,count=25)
                                for i in [0,3,4,19]],"production input test")
    regression = record("external/test500/check")
    short = d/"test500"
    output = inventory(short/"outputs.sha256")
    check(regression["production"] and regression["stages"]==[0,250,500] and
          regression["inputs"]==c.digest(short/"inputs.sha256")==output["audit/report500/inputs.sha256"] and
          regression["relative"]==regression["absolute"]==regression["summary"]==
          c.digest(short/"integration.json")==output["audit/report500/integration.json"] and
          regression["rejected"]=="ArithmeticError: source digest results/second/join/join.json" and
          record("external/test500/integration")["years"]==500, "production path test")
    recalc = d/"recalculation"
    repeated = c.read(recalc/"result.json")
    same = repeated["identical"]
    flagged = repeated["only_production_flag"]
    check(repeated["model"]=="SS9-1969" and repeated["years"]==end and
          not repeated["production"] and len(same)==29 and len(flagged)==6 and
          len(repeated["sources"])==46 and
          all(name.split("/")[0] in ("src","continuation","validate","observations")
              and ".." not in name.split("/") and c.digest(BASE/name)==sha
              for name,sha in repeated["sources"].items()) and
          [c.cpu_time(recalc/(tag+".time")) for tag in ("recompute","swaps","conditional")]==
          [149.12,5.06,6.84],"recalculation metadata")
    measurements = {}
    for kind in ("report","radial","horizon","tape"):
        for name,value in inventory(d/f"{kind}-250000-outputs.sha256").items():
            if not name.endswith("/inputs.sha256"):
                measurements[name] = value
    check(measurements=={**same,**{k:v["historical"] for k,v in flagged.items()}} and
          set(flagged)=={f"audit/{kind}250000/{prefix}{title}.json"
                         for kind,title in (("report","summary"),("horizon","summary"),("horizon","forecast"))
                         for prefix in ("","exact/")}, "recalculated output inventory")
    import hashlib
    for name,file in (("report","external-250000"),("horizon","horizon-250000")):
        for folder,path in (("",DATA/(file+".json")),("exact/",exact/(name+"-250000-summary.json"))):
            data = path.read_bytes()
            change = flagged["audit/"+name+"250000/"+folder+"summary.json"]
            check(data.count(b'"production": true')==1 and
                  hashlib.sha256(data.replace(b'"production": true',b'"production": false')).hexdigest()
                  ==change["recalculated"], "repeat changed more than provenance flag")
    print(f"PASS  external 250,000 years, {steps:,} steps and {exchanges:,} radial exchanges")
