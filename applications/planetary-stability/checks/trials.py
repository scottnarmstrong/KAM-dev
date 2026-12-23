"""Audit stored scientific checks without invoking the computational engines."""
import re
from .common import (BASE, DATA, PILOTS, assumptions, audit_names, c, check, compilation,
                     decision, record)



def sampled_trials():
    home = DATA/"trials"
    meta,claims = record("trials/manifest"),record("trials/summary")
    seeds = c.read(BASE/"million/seeds/manifest.json")
    archive = record("overlap")["archive"]
    points = meta["points"]
    check(len(points)==claims["tests"]==10000 and claims["connected"] is False
          and c.digest(home/"manifest.json")==claims["manifest"] and
          meta["rules"]==c.digest(BASE/"formal/million/pilots/TrialPoints.lean")
          and meta["engine"]==claims["engine"]==c.read(c.DATA/"environment.json")["engine_sha256"],
          "trial identity")
    check(meta["coverage"]["numerical"]==dict(cases=seeds["cases_sha256"],survey=seeds["survey"])
          and meta["group"]==64, "survey identity")
    check(len({r["lo"] for r in points})==10000 and
          all(re.fullmatch(r"[a-f0-9]{64}",r["sha256"]) for r in points), "distinct inputs")
    for j in range(4001):
        row = points[j]
        y = 250*j
        check(row["lo"]==128*y and row["file"]==f"t{y}.bin","250-year grid")
        if y<150000:
            run = "main" if y<=125000 else "to150000"
            check(row["sha256"]==archive[f"results/{run}/t{y}.bin"],"archived grid point")
    for row in seeds["records"]:
        if row["origin"]=="independent":
            check(points[row["year"]//250]["sha256"]==row["checkpoint_sha256"],
                  "independent trial seed")
    ticks = [r["lo"] for r in points[4001:]]
    check(ticks==sorted(ticks) and all(19200000<t<128000000 and t%32000 and
          r["file"]==f"at{t}.bin" for t,r in zip(ticks,points[4001:])), "off-grid samples")
    verify_trial_batches("trials",["RegularTrials","EventTrials"],[4001,5999],157,10239)
    print("PASS  10,000 independent local ten-body tests, 157 decisions, 10,239 steps")


def archive_trials():
    home = DATA/"survey/grid"
    meta,claims = record("survey/grid/manifest"),record("survey/grid/summary")
    archive = record("overlap")["archive"]
    points = meta["points"]
    check(len(points)==claims["tests"]==201 and claims["connected"] is False
          and c.digest(home/"manifest.json")==claims["manifest"] and
          meta["rules"]==c.digest(PILOTS/"TrialPoints.lean") and
          meta["driver"]==c.digest(PILOTS/"pilots.py") and
          meta["engine"]==claims["engine"]==c.digest(BASE/"cost/rebuild/engine.json") and
          meta["coverage"]["checkpoint_archive"]==dict(year=200000,digest=c.digest(DATA/"overlap.json"))
          and meta["group"]==64,"201 trial files")
    seam = record("prefix-170000")["sha256"]["t150000.bin"]
    for j,row in enumerate(points):
        y = 150000+250*j
        value = archive[f"results/to200000/t{y}.bin"] if j else seam
        check(row==dict(file=f"t{y}.bin",lo=128*y,sha256=value),"trial checkpoint")
    verify_trial_batches("survey/grid",["RegularTrials"],[201],4,201)
    print("PASS  201 proof tests starting from archived states using the second frame")


def verify_trial_batches(folder,labels,totals,decisions,total_steps):
    home = DATA/folder
    meta,claims = record(folder+"/manifest"),record(folder+"/summary")
    points = meta["points"]
    batch = record(folder+"/batches")
    check(len(batch)==claims["compiled_decisions"]==decisions and
          [g["tests"] for g in claims["groups"]]==totals, "trial groups")
    n,m,steps = 0,0,0
    for g,root in zip(claims["groups"],labels):
        expected = ["valid","nearby","nominal"]+(["coverage"] if root=="RegularTrials" else [])
        check(g["root"]==root and g["regular_grid"]==(root=="RegularTrials")
              and not g["unshortened_groups"] and g["targets"]==[root+"."+s for s in expected],
              "trial statements")
        start = n
        splits = 0
        for offset,label in enumerate(g["modules"]):
            row = batch[m]
            want = min(meta["group"],g["tests"]-(n-start))
            check(want>0 and label==root+str(offset)==row["module"] and
                  row["size"]==want and row["through"]==n+want and row["stats"]["cpu"]>0,
                  "trial coverage")
            group_ticks = {r["lo"] for r in points[n:n+want]}
            z = row["subdivided"]
            check(set(z)<=group_ticks and len(set(z))==len(z) and
                  all(re.fullmatch(r"[a-f0-9]{64}",row[k]) for k in ("cases","record","olean")),
                  "subdivided ticks")
            splits += len(z)
            n += want
            m += 1
        check(n-start==g["tests"] and points[start]["lo"]==g["first"]
              and points[n-1]["lo"]==g["last"] and g["steps"]==g["tests"]+splits,
              "group size or steps")
        steps += g["steps"]
        files = record(folder+"/"+root+"-record")["files"]
        log = home/(root+"-assumptions.txt")
        check(files[root+".olean"]==g["digest"] and files[root+".log"]==c.digest(log)
              and files[root+".lean"]==c.digest(home/(root+"-statement.txt")), "proof record")
        audit_names(log.read_text(),g["targets"],[decision(m) for m in g["modules"]])
    check((n,m,steps)==(sum(totals),decisions,total_steps) and claims["steps"]==steps, "local test counts")
    initial,recheck = record(folder+"/replay")
    check(not initial["audit"] and recheck["audit"] and recheck["replay_existing"]
          and all(initial[k]==recheck[k]==v for k,v in claims.items() if k!="groups"),
          "replay report")


def diagnostic(folder):
    home = DATA/folder
    run = record(folder+"/summary")
    cases = record(folder+"/manifest")["points"]
    chosen = record(folder+"/diagnostic-selection")
    measured = record(folder+"/diagnostic-measurements")
    report = record(folder+"/diagnostic-summary")
    library = c.read(c.DATA/"engine.json")["files"]["formal/build/million/libMillion.so"]
    check(chosen["summary"]==c.digest(home/"summary.json") and
          chosen["report"]==c.digest(home/"diagnostic-summary.json") and
          chosen["engine"]==run["engine"] and
          chosen["driver"]==c.digest(PILOTS/"pressure.py") and
          chosen["cases"]==len(cases) and not chosen["every"] and
          report["points"]==len(chosen["stress"]) and report["engine"]==library and
          report["log"]==c.digest(home/"diagnostic-measurements.json") and
          report["source"]==c.digest(PILOTS/"Margins.lean") and
          report["steps"]==len(measured),"diagnostic inputs")
    all_files = {r["lo"]:r for r in cases}
    split = {t for g in record(folder+"/batches") for t in g["subdivided"]}
    which = [entry["lo"] for entry in chosen["stress"]]
    check(which==sorted(set(which)) and split<=set(which),"stress sample includes every subdivision")
    offset = 0
    for entry in chosen["stress"]:
        tick = entry["lo"]
        check({k:entry[k] for k in ["lo","sha256","file"]}==all_files[tick] and
              entry["duration"]==1 and entry["count"]==1+int(tick in split),"stress case")
        for i in range(entry["count"]):
            line = measured[offset]
            check(line["case"]==entry["file"] and line["proposal"]==entry["hint"] and
                  line["half_tick"]==2*tick+i and line["ticks_256"]==2//entry["count"] and
                  set(line["ppb"])==set(report["maxima"]) and
                  all(type(x) is int and 0<=x<=10**9 for x in line["ppb"].values()),
                  "individual diagnostic ratio")
            offset+=1
    check(offset==len(measured) and len(report["maxima"])==16, "stress step counts")
    for key,summary in report["maxima"].items():
        worst = max(measured,key=lambda m:m["ppb"][key])
        check(dict(fraction=worst["ppb"][key]/10**9,year=worst["half_tick"]/256,
                   file=worst["case"])==summary,"reported diagnostic maximum")
    print(f"PASS  {len(which):,} detailed rechecks out of {len(cases):,} short trials")


def change_of_frame():
    folder = "survey/seam"
    base = DATA/folder
    a = record(folder+"/result")
    plan,files = a["plan"],a["files"]
    inputs = []
    steps = 0
    for i,y in enumerate([149999,150000]):
        key = f"plan-{y}.json"
        s = c.read(base/key)
        leaf = record(folder+f"/leaf-{y}")
        digest = c.digest(base/key)
        check(digest==leaf["plan"]==plan["plans"][i] and
              leaf["name"]==f"LongFrom{128*y}To{128*(y+1)}" and
              plan["engine"]==s["engine"]["signature"]==c.digest(BASE/"cost/rebuild/engine.json") and
              s["grid"]["start"]==128*y and s["grid"]["stop"]==128*(y+1),"change of frame input")
        inputs.append(s["checkpoints"])
        steps += leaf["steps"]
    seeds = c.read(BASE/"million/seeds/manifest.json")["records"]
    index = {r["file"]:r["checkpoint_sha256"] for r in seeds}
    center = index["early-150000.txt"]
    check(inputs==[{"599":index["early-149750.txt"], "handover":center},
                   {"600":index["later-150000.txt"],"handover":center}],
          "basis change data")
    check(plan["years"]==plan["native_decisions"]==2 and plan["steps"]==steps and
          plan["start"]==128*149999 and plan["end"]==128*150001 and
          plan["origin"]==c.digest(base/"left.txt")==files["left.txt"] and
          plan["proof"]==c.digest(PILOTS/"LocalChange.lean") and
          c.digest(base/"statement.txt")==files["LocalTransfer.lean"] and
          c.digest(base/"assumptions.txt")==files["LocalTransfer.log"], "transfer result")
    assumptions(folder+"/assumptions.txt",["LocalTransfer.nearby","LocalTransfer.at_origin"],
                "Long",2,128,first=128*149999)
    info = record(folder+"/imports")
    check(len(info)==2 and all(r["axioms"]==files["LocalTransfer.log"] and
              all(r[x]==v for x,v in plan.items()) for r in info),"change of frame import")
    print("PASS  two adjacent years at the change of frame, local statement only")


def twice_in_one_year():
    folder = "survey/double"
    base = DATA/folder
    meta, manifest, rows, imports = [record(folder+"/"+k) for k in ("result","manifest","checks","imports")]
    source = next(r["checkpoint_sha256"] for r in c.read(BASE/"million/seeds/manifest.json")["records"]
                  if r["file"]=="independent-575000.txt")
    q, files = meta["inputs"], meta["files"]
    name = "TwoAt575130"
    offset = 575130*128
    ticks = [offset+t for t in (0,49,50,127,128)]
    check(q["source"]==source==manifest["initial"] and
          q["engine"]==c.digest(BASE/"cost/rebuild/engine.json")==manifest["engine"] and
          manifest["dates"]==ticks and manifest["version"]==c.digest(PILOTS/"double.py") and
          all(c.digest(PILOTS/k)==v for k,v in manifest["dependencies"].items()) and
          q["evaluation"]==c.digest(base/"checks.json") and
          (q["elapsed"],q["local_label"],q["leaves"])==(1,575130,4) and
          files[name+".lean"]==c.digest(base/"statement.txt") and
          files[name+".log"]==c.digest(base/"assumptions.txt") and
          files["left.txt"]==c.digest(base/"left.txt"),"double event inputs")
    labels = [f"LongFrom{a}To{b}" for a,b in zip(ticks,ticks[1:])]
    check([r["module"] for r in rows]==labels and
          set(q["proof_files"])==set(labels) and
          sum(r["steps"] for r in rows)==q["steps"] and rows[0]["first"]==files["left.txt"] and
          all(a["last"]==b["first"] for a,b in zip(rows,rows[1:])),"double event proof pieces")
    goals = [name+".nearby",name+".nominal"]
    audit_names((base/"assumptions.txt").read_text(),goals,[decision(m) for m in labels])
    check(len(imports)==2 and all(r["first_label"]==575130 and r["elapsed"]==1 and
          r["axes"]==goals and r["decisions"]==4 and r["exact_changes_in_last_year"]==2 and
          r["brackets_ticks"]==[[49,50],[127,128]] and r["assumptions"]==files[name+".log"]
          for r in imports), "double event imports")
    print("PASS  two transverse exchanges in one independently tested year")


def prefix_orbit():
    base = BASE/"cost/early"
    rows = c.read(base/"annual.json")
    packs = c.read(base/"packs.json")
    sources = {r["name"]:r["artifacts"][r["name"]+".olean"] for r in rows}
    extra = [f"ObservedFrom{i}To{i+25}" for i in range(0,250,25)]
    sample,meta = compilation("survey/prefix","ObservedOrbit",["nearby","epoch"],
                              list(sources)+extra,[c.digest(c.DATA/"engine.json")])
    check(sample["years"]==sample["annual_decisions"]==len(rows)==250 and
          sample["crossings"]==2 and sample["steps"]==sum(r["steps"] for r in rows) and
          sample["observation_decisions"]==len(extra) and
          all(sample["modules"][n]==v for n,v in sources.items()) and
          meta["source"]==c.digest(DATA/"direct.json") and
          meta["year_data"]==record("direct")["files"]["annual.f64"] and
          meta["verified"]==c.digest(base/"verified.json") and
          meta["archive"]=={f"slot{i:05d}.xz":q["sha256"] for i,q in enumerate(packs)} and
          meta["driver_sha"]==c.digest(PILOTS/"prefix_census.py") and
          all(v==c.digest(PILOTS/(n+".lean")) for n,v in meta["rules_sha"].items()),
          "first 250 years in the census")
    print("PASS  first 250 years of physical motion with two transverse exchanges")


def transfer():
    import json
    loc = DATA/"transfer"
    early = BASE/"cost/early"
    stamp = c.read(loc/"transfer.json")
    obj = stamp["starter"]
    before = c.read(early/"verified.json")
    after = c.read(loc/"verified.json")
    files = obj["files"]
    slots = [f"level{k}/slot{i:05}.xz" for k,m in [(0,10),(1,15)] for i in range(m)]
    check(sorted(files)==slots and obj["years"]==250 and
          obj["record"]==c.digest(early/"verified.json") and
          all(re.fullmatch(r"[a-f0-9]{64}",v) for v in files.values()) and
          stamp["exported_files"]==26 and stamp["years_of_input"]==200000 and
          stamp["engine"]==before["engine"]!=stamp["rejected_engine"] and
          stamp["rejected_engine"]==c.digest(BASE/"cost/clean/engine.json") and
          stamp["message"]=="ValueError: wrong starter", "transfer input")
    packs = c.read(early/"packs.json")
    check(all(files[slots[row["slot"]]]==row["sha256"] for row in packs) and
          sum(r["bytes"] for r in packs)<stamp["compressed_packs_bytes"]<stamp["bundle_bytes"],
          "worker packs")
    n = sum(r["bytes"] for r in c.read(early/"annual.json"))
    report = (loc/"replay.txt").read_text()
    check(f"Reproduced {n} bytes of proposals." in report and
          "Checked and installed 250 annual proofs and 15 joins" in report and
          'Command being timed: "./run starter --replay"' in (loc/"replay.time").read_text() and
          c.cpu_time(loc/"replay.time")>0, "witness replay")
    again = json.loads((loc/"import.txt").read_text().splitlines()[-1])
    check(all(before[k]==after[k]==again[k] for k in
              ("years","steps","engine","native_decisions","roots","theorems","axioms","olean")),
          "same proof after transfer")
    print(f"PASS  production transfer, 250 annual decisions imported, {n:,} proposal bytes replayed")


def native_examples():
    from formal.million.pilots import witness_examples as w
    d = DATA/"probes"
    r = c.read(d/"results.json")
    seeds = c.read(BASE/"million/seeds/manifest.json")["records"]
    late, = [v for v in seeds if v["year"]==999750 and v["origin"]=="independent"]
    plan = c.read(c.DATA/"stage00.json")
    check(r["driver"]==c.digest(PILOTS/"witness_examples.py") and
          r["engine"]==c.digest(BASE/"cost/clean/engine.json") and
          r["expected"]==[True,True]+[False]*9 and r["tests"]==w.TESTS and
          list(r["records"])==[case[0] for case in w.CASES], "witness test inputs")
    for name,start,n,_ in w.CASES:
        row = r["records"][name]
        seed = late["checkpoint_sha256"] if start else plan["checkpoints"]["0"]
        check(row["seed"]==seed and row["tick"]==start and row["steps"]==n and
              len(row["hashes"])==len(row["bytes"])==9 and
              row["bytes"]["short"]<row["bytes"]["full"] and
              row["bytes"]["trailing"]==row["bytes"]["short"]+1 and
              len(set(row["hashes"].values()))==9, "probe hashes and lengths")
        altered = [row["sign_byte"][k] for k in w.WORDS]
        check(altered==sorted(set(altered)) and altered[0]==row["bytes"]["left"]+2 and
              altered[-1]<row["bytes"]["short"] and
              all(row["bytes"][k]==row["bytes"]["short"] for k in w.WORDS),
              "four polynomial sign changes")
        src = d/(name+".txt")
        log = d/(name+"-assumptions.txt")
        fresh = d/(name+"-import.txt")
        flags = ", ".join(str(x).lower() for x in r["expected"])
        check(row["source"]==c.digest(src) and row["audit"]==c.digest(log) and
              row["import_audit"]==c.digest(fresh) and
              f"theorem observed : verdicts = [{flags}] := passed" in src.read_text() and
              src.read_text().count("accept Size.test ")==len(r["tests"]),
              "compiled acceptance results")
        audit_names(log.read_text(),[name+".observed"],["passed._native.native_decide.ax_1_1"])
        audit_names(fresh.read_text(),[name+".observed"],[decision(name)])
    print("PASS  two checker examples, four positive results and 18 expected rejections")


def milestones():
    import json
    from cost import calibrate
    from million import milestone
    d = DATA/"milestones"
    for year in (275,50000,100000,170000,200000,250000,1000000):
        case = c.read(d/f"plan-{year}.json")
        plan = milestone.plan(year)
        check(case==dict(status="plan only",plan=plan,
                         estimate=milestone.price(plan,c.measurements())),"milestone calendar")
    warm = milestone.plan(250000,250000)
    check(c.read(d/"ready-250000.json")==dict(status="plan only",plan=warm,
          estimate=milestone.price(warm,c.measurements())) and warm["serial_years"]==0 and
          warm["worker_jobs"]==10000 and warm["join_jobs"]==16675,"latest inventory")
    target = c.read(d/"clean-170000.json")
    rates = calibrate.validate(c.BASE/"clean")
    plan = milestone.plan(170000)
    check(target==dict(status="plan only",plan=plan,estimate=milestone.price(plan,rates)) and
          plan["stages"][-1]["slots"]==[800,1250,78,4,0] and
          plan["worker_jobs"]==6800 and plan["join_jobs"]==11337 and
          plan["replay_years"]==765000 and plan["serial_years"]==0, "170,000-year estimate")
    v = c.read(d/"verified.json")
    previous = record("boundary/imports")[0]
    info = {k:x for k,x in previous.items() if k!="import_stats"}
    check(v["plans"]==[c.digest(BASE/"cost/early/plan.json")] and
          v["inputs"]==record("boundary/composition")["inputs"]["children"] and
          v["years"]==275 and v["result"]==info,"milestone proof versus benchmark")
    for mode in ("assemble","audit"):
        proof = json.loads((d/(mode+".txt")).read_text().splitlines()[0])
        check(c.cpu_time(d/(mode+".time"))>0 and
              all(proof[k]==x for k,x in info.items()),"milestone import")
    for year in (300,170000,1000000):
        check((d/f"refused-{year}.txt").read_text().strip()==
              "ValueError: missing completed task ./run work 0 0 11 --compact",
              "missing worker at "+str(year))
    check((d/"changed.txt").read_text().strip()=="ValueError: changed conclusion",
          "rejection of modified theorem source")
    print("PASS  exact milestone plans and repeat assembly of the 275-year proof")


def individual_plan(y,count):
    from million import milestone,check_plan
    root = DATA/f"milestones/conditional-{y}"
    obj = c.read(root/"conditional.json")
    plan = milestone.plan(y)
    nodes = check_plan.spans(plan)
    goals = ["Milestone.ofParts","Milestone.ofYears"]
    check(obj["status"]=="conditional" and obj["years"]==y and obj["parts"]==nodes and
          obj["goals"]==goals and len(nodes)==count and
          obj["engine"]==c.digest(BASE/"cost/clean/engine.json"),"conditional proof inputs")
    path = BASE/"million"
    for key,file in [("driver","check_plan.py"),("planner","milestone.py"),
                     ("rules","kit/Annual.lean"),("assembly","kit/implication.py")]:
        check(obj[key]==c.digest(path/file),"conditional driver "+key)
    text = (root/"Milestone.txt").read_text()
    expected = [f"(h{i} : Size.Part {128*a} {128*b} (n {i}) (a.enter {a}) (a.exit {b}))"
                for i,(a,b) in enumerate(nodes)]
    join = next(s for s in text.splitlines() if s.startswith("  have H := "))
    check([s.strip() for s in text.splitlines() if " : Size.Part " in s]==expected and
          join.count("Size.Part.join")==count-1-int(y>150000) and
          join.count(".later ")==int(y>150000) and join.count(".early ")==int(y<=150000) and
          re.findall(r"\bh(\d+)\b",join)==list(map(str,range(len(nodes)))) and
          f"(ok : ∀ y < {y}, a.ready y)" in text and
          text.count(f"Size.Detailed x₀ {y} := by")==2,"formal hypotheses")
    for mod in ("Annual","Milestone","ImportMilestone"):
        names = goals if mod!="Annual" else ["SS9L.Annual."+s for s in
                                            ("Schedule.covered","million","fallback")]
        result = obj["results"][mod]
        log = root/(mod+"-assumptions.txt")
        if mod=="Annual":
            import hashlib
            src = (path/"kit/Annual.lean").read_text()+"".join("#print axioms "+s+"\n" for s in names)
            sha = hashlib.sha256(src.encode()).hexdigest()
        else:
            sha = c.digest(root/(mod+".txt"))
        check(sha==result["source"] and c.digest(log)==result["assumptions"],mod+" digests")
        audit_names(log.read_text(),names,[])
    return obj["results"]["Annual"]["source"]


def partial_plan():
    cutoffs = [(50000,1),(100000,2),(170000,23),(200000,4),(250000,5),(1000000,20)]
    check(len({individual_plan(y,n) for y,n in cutoffs})==1,"shared Lean schedule rule")
    print("PASS  six Lean implications through 50,000 to one million years, paths outstanding")
