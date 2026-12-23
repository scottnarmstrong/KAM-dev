"""Audit stored scientific checks without invoking the computational engines."""
import json
from .common import (BASE, DATA, PILOTS, assumptions, audit_names, c, check, compilation,
                     decision, record)


def survey_limits():
    values = record("survey/thresholds")
    p,m = compilation("survey/limits","SurveyResults",
                      ["valid","total","distance","axis","frame","maximum","stress"],
                      [f"SurveyAt{k}" for k in range(0,34000,1000)],
                      {c.digest(BASE/"cost/rebuild/engine.json")})
    data = record("variations")["data"]
    check(p["run"]==c.digest(DATA/"variations.json") and
          p["raw"]==[data["ranges.f64"],data["blocks.f64"]] and
          p["generator"]==c.digest(PILOTS/"survey_limits.py") and
          p["bounds"]==c.digest(PILOTS/"SurveyRecord.lean") and
          values["blocks_sha256"]==data["blocks.f64"] and
          (p["start"],p["through"],p["rows"],p["group"],p["decision_groups"],p["sign_changes"])
          ==(150000,1000000,34000,1000,34,3084),"survey source and extent")
    worse = values["fail_if_increased_by_one_fifth"]
    strict = values["fail_one_fifth_unused"]
    peak = record("geometry")["frame"]["inverse"]
    check(values["peak"]==peak["value"] and values["peak_year"]==peak["year"] and
          p["peak_row"]==values["peak_row"]==32539 and
          p["ceil_inverse"]==values["peak_ceiling"]==562248172 and
          values["proposal_cap"]==649995000 and
          len(worse)==p["missed"]==141 and len(strict)==980 and
          set(worse)<set(strict)<set(range(34000)) and p["peak_row"] in worse and
          worse==sorted(set(worse)) and strict==sorted(set(strict)),"inverse stress counts")
    print("PASS  34,000 sampled blocks. A 20% increase would exceed the cap in 141 blocks.")



def annual_decisions():
    from formal.million.pilots import yearly_assumptions as logs
    logs.verify()
    base = DATA/"survey/annual"
    yearly = record("survey/annual/summary")
    evidence = record("survey/annual/manifest")
    direct = record("direct")
    files = record("survey/annual/result")["files"]
    check(yearly["source"]==c.digest(DATA/"direct.json") and
          yearly["annual"]==direct["files"]["annual.f64"] and
          yearly["manifest"]==c.digest(base/"manifest.json") and
          yearly["years"]==direct["through"]==1000000 and
          yearly["tick_changes"]==4212 and yearly["sign_changes"]==4210 and
          yearly["event_bins_with_repeats"]=={"575130":2},"annual numerical evidence")
    check(all(yearly[k]==evidence[k] for k in ["engine","driver_sha","common","annual","group"])
          and len(yearly["modules"])==401 and
          yearly["modules"]["Yearly"]==files["Yearly.olean"] and
          yearly["audit"]==files["Yearly.log"] and
          c.digest(base/"statement.txt")==files["Yearly.lean"], "aggregated annual evidence")
    first = record("survey/annual/leaves")[0]
    meta = record("survey/annual/timing")
    old = record("survey/annual/original-summary")
    original = record("survey/annual/original-manifest")
    check(all(old[k]==yearly[k] for k in ("annual","source","years","sign_changes","audit",
          "records","targets","event_bins_with_repeats","tick_changes","native_groups")) and
          old["manifest"]==c.digest(base/"original-manifest.json") and
          old["engine"]==original["engine"]==c.digest(BASE/"cost/measurements/engine.json") and
          yearly["engine"]==c.digest(BASE/"cost/rebuild/engine.json"),
          "annual comparison between engines")
    for f,k in [("Anniversaries.lean","rules"),("Tabulated.lean","common"),("yearly.py","driver_sha"),
                ("anniversaries.py","parts"),("pilots.py","tools"),("tabulate.py","driver")]:
        check(c.digest(PILOTS/f)==evidence[k],"annual rule or driver "+f)
    for k in [".olean",".log"]:
        obj = first["name"]+k
        check(meta["first_group_default"]["files"][obj]==first["files"][obj],
              "first sample group compiled with default settings")
    check(meta["assumptions_bytes"]>200000000 and
          all(meta[key]["process"]["exit"]==0 and
              meta[key]["driver"]["decisions"]==1000000 for key in ["generation","audit","reassembly"])
          and meta["original_join"]["files"]["Yearly.log"]==old["audit"] and
          all(old["modules"][f]==yearly["modules"][f] for f in logs.groups()),"annual join logs")
    from . import anniversaries
    anniversaries.verify()
    fresh = record("survey/annual/default")
    leaves = record("survey/annual/default-leaves")
    check(fresh["manifest"]==yearly["manifest"] and
          fresh["summary"]==c.digest(base/"summary.json") and
          fresh["assembly"]["files"]==files and
          fresh["assumptions_bytes"]==meta["assumptions_bytes"]==222000156 and
          fresh["controls"]["tests"]==13 and
          fresh["assembly"]["stats"]==fresh["generation"]["driver"]["join"] and
          fresh["assembly"]["stats"]==fresh["audit"]["driver"]["join"] and
          leaves[0]["files"]==meta["first_group_default"]["files"] and
          old["modules"]==yearly["modules"] and
          meta["original_join"]["files"]["Yearly.olean"]==files["Yearly.olean"],
          "identity of independent compilation at default limits")
    for a,b in zip(record("survey/annual/leaves"),leaves,strict=True):
        name = a["name"]
        check(name==b["name"] and a["input_sha256"]==b["input_sha256"] and
              set(a["files"])==set(b["files"]) and
              all(a["files"][name+k]==b["files"][name+k] for k in (".log",".olean")) and
              a["files"][name+".lean"]!=b["files"][name+".lean"] and
              b["stats"]["cpu"]>0 and b["stats"]["wall"]>0,"recompilation of "+name)
    for k in ("generation","audit"):
        stats,clock = fresh[k]["driver"],fresh[k]["process"]
        check(stats["decisions"]==stats["years"]==1000000 and stats["records"]==1000001 and
              stats["annual_changes"]==4210 and stats["tick_changes"]==4212 and
              stats["repeated"]==yearly["event_bins_with_repeats"] and stats["audit"]==(k=="audit")
              and clock["exit"]==0 and 0<stats["read"]["cpu"]<=stats["cpu"]<=clock["user"]+clock["system"]
              and 0<clock["peak_kib"],"fresh annual comparison "+k)
    compiled = sum(r["stats"]["cpu"] for r in leaves)
    top = fresh["generation"]["driver"]
    check(compiled+top["join"]["cpu"]+top["read"]["cpu"]<=top["cpu"],
          "annual generation enclosing CPU time")
    print("PASS  byte matches of all 401 compiled objects and assumption reports for annual data")

def frame_pairs():
    import hashlib
    labels = [f"PairBatch{i}" for i in range(0,201,32)]
    engines = {c.digest(BASE/"cost/rebuild/engine.json")}
    a,m = compilation("survey/frames","SharedFrames",["valid","each","estimates"],labels,engines)
    b,n = compilation("survey/inverse","SuitableInverse",["at_pair","at_sample"],labels,
                      engines,["SharedFrames"])
    pairs = record("survey/grid/manifest")["points"]
    samples = record("survey/frames/estimates")
    packed = json.dumps(samples,sort_keys=True).encode()
    check(a["evidence"]==hashlib.sha256(packed).hexdigest() and
          (m["start"],m["through"],m["calendar"],m["rows"],m["group"])==(150000,200000,250,201,32)
          and [r["year"] for r in samples]==list(range(150000,200001,250)) and
          m["integer_report"]==c.digest(DATA/"overlap.json") and
          m["integer"]=={r["file"]:r["sha256"] for r in pairs} and
          a["decision_groups"]==7 and a["cases"]==len(samples)==b["frames"]==201,
          "matrix inputs")
    check(m["generator"]==c.digest(PILOTS/"frames.py") and
          m["rules"]==c.digest(PILOTS/"Sensitivity.lean") and
          n["method"]==c.digest(PILOTS/"inverse.py") and
          n["rules"]==c.digest(PILOTS/"Inverse.lean") and
          n["pairs"]==c.digest(DATA/"survey/frames/summary.json") and
          all(b["modules"][f]==d for f,d in a["modules"].items()) and
          b["factor"]==1000 and b["radius"]=="1/10^10","matrix inverse result")
    generics = ["SS9L.Inverses."+x for x in ["approximate","available","nearby"]]
    check(b["generic"]==generics, "inverse lemmas")
    assumptions("survey/inverse/generic.txt",generics,"",0,0)
    print("PASS  matrix estimates and inverse representability for 201 pairs")


def compare_at(folder,year,count):
    base = DATA/folder
    a,m = record(folder+"/summary"),record(folder+"/manifest")
    direct,survey = record("direct"),record("variations")
    external = record(f"radial-{year}-full")
    check(a["manifest"]==c.digest(base/"manifest.json") and
          all(v==m[k] for k,v in a.items() if k in m) and
          m["engine"]==c.digest(BASE/"cost/rebuild/engine.json") and
          m["generator"]==c.digest(PILOTS/"agreement.py") and
          m["rules"]==c.digest(PILOTS/"Agreement.lean") and
          m["direct"]==c.digest(DATA/"direct.json") and m["survey"]==c.digest(DATA/"variations.json") and
          m["comparison"]==c.digest(DATA/f"radial-{year}-full.json") and
          m["direct_changes"]==direct["files"]["events.f64"] and
          m["survey_changes"]==survey["data"]["switches.f64"] and
          m["sampled_survey"]==survey["data"]["orbit.f64"],"two integrations and their event lists")
    check((a["start"],a["stop"],a["observations"],a["group"])==(150000,1000000,170001,2500)
          and a["count"]==len(external["changes"])==external["transverse_roots"]==count and
          a["year"]==external["years"]==year and a["shared_events"]==3084 and a["n"]==4212
          and (a["p"],a["v"])==(1455149,47334518) and
          all(0<a[k]["value"]<a[key]/1e12 for k,key in [("position","p"),("velocity","v")]),
          "overlap and component bounds")
    states = [f"StatesAt{i}" for i in range(0,170001,2500)]
    check(a["decision_groups"]==1+len(states) and
          set(a["modules"])==set(states)|{"StateComparison","OrderComparison"},
          "paired sample groups")
    names = []
    for i,(name,kind,targets) in enumerate([("OrderComparison","events",["checked","times","years"]),
            ("StateComparison","states",["valid","times","bound"])]):
        files = record(folder+"/"+kind+"-result")["files"]
        log = base/(kind+"-assumptions.txt")
        check(files[name+".olean"]==a["modules"][name] and
              files[name+".lean"]==c.digest(base/(kind+"-statement.txt")) and
              files[name+".log"]==c.digest(log),"comparison records")
        text = log.read_text()
        goals = [name+"."+goal for goal in targets]
        if i==0:
            # The compiler shortens the private name inside its own namespace.
            # A fresh import uses the full name and breaks the longer line.
            audit_names(text,goals,["passed._native.native_decide.ax_1_1"])
            output = "".join(f"'{goal}' depends on axioms: [propext,\n Classical.choice,\n"
                             f" Quot.sound,\n {decision(name)}]\n" for goal in goals)
            audit_names(output,goals,[decision(name)])
            import hashlib
            check(hashlib.sha256(output.encode()).hexdigest()==a["fresh"][0],"imported event names")
        else:
            audit_names(text,goals,[decision(label) for label in states])
            check(c.digest(log)==a["fresh"][1],"imported coordinate comparison")
        names.extend(goals)
    check(names==a["targets"],"comparison targets")
    check(f"sequence input {year} 1000000 {count} 4212 = true" in
          (base/"events-statement.txt").read_text(),"stored comparison interval")
    return a


def comparison():
    previous = compare_at("survey/agreement",200000,1462)
    latest = compare_at("survey/agreement/extended",250000,1782)
    check({k for k in previous if previous[k]!=latest[k]}==
          {"comparison","count","manifest","modules","year"}
          and [k for k,v in previous["modules"].items() if v!=latest["modules"][k]]==
          ["OrderComparison"],"only the external list changed")
    print("PASS  exact comparisons at 170,001 shared dates and all 4,212 tabulated events")


def census_repeat():
    names = [("RadialTable","census.py"),("FullCensus","attachment.py")]
    for name,file in names:
        run = record("census/"+name+"-rerun")
        original = record("census/"+name)
        check(run["engine"]==c.digest(BASE/"cost/rebuild/engine.json") and
              run["driver_sha"]==c.digest(PILOTS/file) and
              all(c.digest(PILOTS/(k+".lean"))==v for k,v in run["rules_sha"].items()),
              "census repeat engine")
        for key in ["audit","targets","years","decisions","crossings",
                    "modules" if name=="RadialTable" else "result"]:
            check(run[key]==original[key],"census repeat "+key)
    table = record("census/RadialTable-rerun")
    check(table["run"]==c.digest(DATA/"direct.json") and
          table["annual"]==record("direct")["files"]["annual.f64"] and
          run["census"]==c.digest(DATA/"census/RadialTable-rerun.json"),
          "input to repeated census")
    path = DATA/"census/RadialTable-rerun.txt"
    files = record("census/RadialTable-rerun-artifacts")["files"]
    check(path.read_text().replace("\n\n\n","\n\n")==(DATA/"census/RadialTable.txt").read_text() and
          c.digest(path)==files["RadialTable.lean"] and table["audit"]==files["RadialTable.log"] and
          table["modules"]["RadialTable"]==files["RadialTable.olean"],"recompiled table files")
    print("PASS  rebuilt conditional census and all 40 table decisions")


def recovery():
    who = {c.digest(BASE/"cost/rebuild/engine.json")}
    groups = [f"MatrixGroup{i}" for i in range(0,9400,128)]
    a,m = compilation("survey/recovery","SavedFrames",["valid","recovery","weighted"],groups,who)
    survey = record("trials/manifest")["coverage"]["numerical"]
    library = c.read(c.DATA/"engine.json")["files"]["formal/build/million/propose"]
    rules = {s:c.digest(PILOTS/(s+".lean")) for s in ["Sensitivity","Inverse","Newton","Recovery"]}
    check(a["rules_sha"]==m["rules_sha"]==rules and m["rules"]==rules["Recovery"] and
          a["proposer"]==m["proposer"]==library and
          a["driver_sha"]==m["driver_sha"]==c.digest(PILOTS/"recovery.py") and
          a["coverage"]==m["coverage"]==dict(numerical=survey) and
          a["points"]==m["points"]==9400 and a["groupsize"]==m["groupsize"]==128 and
          (a["first"],a["last"],a["grid"],a["other"])==(19200000,128000000,3401,5999)
          and a["decision_groups"]==len(groups)==74,"compiled inverse recovery on selected frames")
    print("PASS  rounded inverse recovery statement at 9,400 recorded frames")
