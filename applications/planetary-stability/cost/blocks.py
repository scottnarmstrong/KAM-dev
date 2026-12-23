#!/usr/bin/env python3
"""Compare the original extrapolation with whole intervals between checkpoints.

No compiled evidence is run on the read path. The collector reads only local,
trusted kits. See BLOCKS.md for the two different scopes of the statements.
"""
import argparse
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile

if __package__:
    from . import estimate as c
    from .calibrate import validate
else:
    import estimate as c
    from calibrate import validate

BASE, DATA, FANOUT, SAVE, SLOT, TICK, YEARS = c.BASE,c.DATA,c.FANOUT,c.SAVE,c.SLOT,c.TICK,c.YEARS
cpu_time, digest, layout, measurements, read, require = (c.cpu_time,c.digest,c.layout,
                                                        c.measurements,c.read,c.require)


def module(year, span=1):
    return f"LongFrom{year*TICK}To{(year+span)*TICK}"


def valid_hash(value):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{64}",value) is not None


def collect(kit, dest, local):
    """Export the records in the ten compact packs, checking the recorded bytes."""
    kit = kit.resolve()
    sys.path.insert(0,str(kit/"tools"))
    import compact
    require(compact.KIT == kit and compact.SAVE == SAVE and compact.LEAVES == SLOT,
            "wrong kit or grid")
    if local:
        work = kit/"work"/"local"/f"from{YEARS-SAVE}to{YEARS}"
        home, proof, name = work/"trial", work/"compact-proof", "LocalCertified"
    else:
        home = kit/"work"/"proofs"/"stage00"
        proof = kit/"work"/"first250"/"LongCertified"
        name = "LongCertified"
    start = YEARS-SAVE if local else 0
    signature = digest(home/"plan.json")
    records, packs = [], []
    for slot in range(SAVE//SLOT):
        pack = compact.packed(home/"compact",(0,slot))
        first = start+SLOT*slot
        spans = [(j*TICK,(j+1)*TICK) for j in range(first,first+SLOT)]
        with tempfile.TemporaryDirectory() as temp:
            compact.unpack(pack,signature,spans,Path(temp))
            for y in range(first,first+SLOT):
                folder = Path(temp)/module(y)
                rec = read(folder/"record.json")
                expected = {p.name:digest(p) for p in folder.iterdir() if p.name!="record.json"}
                require(rec["artifacts"]==expected and rec["plan"]==signature,
                        "archived annual data")
                records.append(rec)
        packs.append(dict(slot=slot,sha256=digest(pack),bytes=pack.stat().st_size))
    final = read(proof/"record.json")
    for ext in (".lean",".log",".olean"):
        require(digest(proof/(name+ext))==final["artifacts"][name+ext],"final proof output")
    dest.mkdir(parents=True,exist_ok=False)
    shutil.copyfile(home/"plan.json",dest/"plan.json")
    shutil.copyfile(proof/"record.json",dest/"record.json")
    shutil.copyfile(proof/(name+".log"),dest/"assumptions.txt")
    shutil.copyfile(proof/(name+".lean"),dest/"statement.txt")
    if local:
        shutil.copyfile(proof/"left.txt",dest/"left.txt")
    if not local:
        shutil.copyfile(proof.parent/"verified.json",dest/"verified.json")
    for key, data in [("packs",packs),("annual",records)]:
        (dest/(key+".json")).write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
    validate_chain(dest, local)


def assumptions(text, name, local, start, count=SAVE):
    names = [name+".nearby", name+(".at_origin" if local else ".epoch")]
    blocks = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",text)
    require([n for n,_ in blocks]==names, "wrong final statements")
    expected = {"propext","Classical.choice","Quot.sound"}
    for year in range(start,start+count):
        m = module(year)
        expected.add(f"_private.{m}.0.{m}.passed._native.native_decide.ax_1_1")
    for _,body in blocks:
        found = [s.strip() for s in body.split(",")]
        require(len(found)==len(expected) and set(found)==expected,
                "unexpected or missing annual decision")
    return names


def annual(rows, signature, start, count=SAVE):
    require(len(rows)==count, "coverage")
    previous = None
    for i,rec in enumerate(rows):
        m = module(start+i)
        files = rec["artifacts"]
        require(rec["name"]==m and rec["plan"]==signature and rec["children"]==[]
                and rec["trimmed"] and TICK<=rec["steps"]<=2*TICK, "annual part")
        require(set(files)=={"left.txt","right.txt",m+".lean",m+".olean",m+".log"}
                and all(map(valid_hash,files.values())) and valid_hash(rec["proposal"])
                and rec["bytes"]>0 and rec["stats"]["cpu"]>0, "annual digests")
        require(previous is None or files["left.txt"]==previous,"inconsistent meeting point")
        previous = files["right.txt"]


def validate_chain(folder, local):
    plan = read(folder/"plan.json")
    signature = digest(folder/"plan.json")
    start = YEARS-SAVE if local else 0
    name = "LocalCertified" if local else "LongCertified"
    grid = plan["grid"]
    require(grid["start"]==TICK*start and grid["anchored"] is (not local) and
            grid["unit"]==TICK and grid["fanout"]==FANOUT and
            grid["stop"]==TICK*(YEARS if local else 50000), "grid or origin")
    if local:
        seeds = read(BASE.parent/"million"/"seeds"/"manifest.json")["records"]
        seed, = [r for r in seeds if r["year"]==start and r["origin"]=="independent"]
        require(plan["checkpoints"]=={str(start//SAVE):seed["checkpoint_sha256"]},
                "local seed identity")
    else:
        original = read(DATA/"stage00.json")
        require(grid==original["grid"] and plan["checkpoints"]==original["checkpoints"]
                and valid_hash(plan["engine"]["signature"]), "epoch plan or checkpoints")
    rows = read(folder/"annual.json")
    annual(rows,signature,start)

    packs = read(folder/"packs.json")
    require([p["slot"] for p in packs]==list(range(SAVE//SLOT)) and
            all(valid_hash(p["sha256"]) and p["bytes"]>0 for p in packs), "packs")
    final = read(folder/"record.json")
    identity, files = final["identity"],final["artifacts"]
    require(identity["years"]==identity["native_decisions"]==SAVE and
            identity["steps"]==sum(r["steps"] for r in rows), "proof coverage")
    log = folder/"assumptions.txt"
    require(digest(log)==files[name+".log"], "assumption log")
    statement = folder/"statement.txt"
    point = "origin" if local else "initial"
    text = statement.read_text()
    require(digest(statement)==files[name+".lean"] and
            "namespace "+name+"\n" in text and "theorem nearby " in text and
            f"Size.Detailed {point} {SAVE}" in text and f"Size.Detailed x₀ {SAVE}" in text and
            "1/10^32" in text, "theorem statement")
    targets = assumptions(log.read_text(),name,local,start)
    if local:
        require(identity["plans"]==[signature] and identity["origin"]=="LocalCertified.origin"
                and identity["start"]==grid["start"] and identity["stop"]==grid["stop"]
                and files["left.txt"]==rows[0]["artifacts"]["left.txt"]==digest(folder/"left.txt"),
                "local identity")
    else:
        check = read(folder/"verified.json")
        require(all(check[k]==v for k,v in identity.items()) and check["theorems"]==targets
                and check["olean"]==files[name+".olean"] and check["axioms"]==digest(log)
                and identity["engine"]==plan["engine"]["signature"], "fresh import")
        end = 0
        for r in identity["roots"]:
            lo,hi = r["first"],r["last"]
            require(lo==end and lo<hi<=SAVE*TICK and hi%TICK==0 and valid_hash(r["olean"])
                    and r["steps"]==sum(a["steps"] for a in rows[lo//TICK:hi//TICK]),
                    "coverage by imported roots")
            end = hi
        require(end==SAVE*TICK,"last root")
    return rows, packs


def recheck(folder, original, measured):
    """Distinguish a verified restart from the run that compiled all the decisions."""
    rows = (folder/"recheck.txt").read_text().splitlines()
    timer = folder/"recheck.time"
    seconds = cpu_time(timer)
    require('Command being timed: "./run local 999750 1000000 --compact"' in timer.read_text()
            and len(rows)==len(measured)*2+3,"local restart command")
    reused = 0
    for i,job in enumerate(measured):
        label = f"Reused slot{job['slot']:05d}.xz"
        require(rows[2*i]==label,"expected a reused local record")
        replay = json.loads(rows[2*i+1])
        require((replay["level"],replay["slot"])==(job["level"],job["slot"]) and
                0<=replay["cpu"]<=seconds,"local restart slot")
        reused += replay["cpu"]
    old,new = [json.loads(lines[-2]) for lines in (original.splitlines(),rows)]
    first,second = old.pop("import_stats"),new.pop("import_stats")
    require(rows[-3::2]==original.splitlines()[-3::2] and
            old==new and first["cpu"]>0 and second["cpu"]>0 and
            reused+second["cpu"]<=seconds+0.02,"local restart identity or clock")
    return seconds


def timers(folder, rows, packs, local):
    """Sum worker process times, excluding repeats, top-level joins and proof imports."""
    notes = (folder/"work.txt").read_text()
    # Only the historical run used an already measured, uncompressed first task.
    reused = not local and not (folder/"slot0.time").exists()
    if reused:
        require(digest(folder/"plan.json")==digest(DATA/"stage00.json") and
                rows[:SLOT]==read(DATA/"annual.json"), "original first worker identity")
        notes = (DATA/"worker.log.txt").read_text().rstrip()+"\n"+notes
    lines = re.findall(r"^(LongFrom\d+To\d+) (\d+) (\{.*\})$",notes,re.M)
    def is_annual(m):
        a,b = map(int,re.findall(r"\d+",m))
        return b-a==TICK

    annual_lines = [(m,int(n),json.loads(t)) for m,n,t in lines if is_annual(m)]
    require(annual_lines==[(r["name"],r["steps"],r["stats"]) for r in rows],
            "worker reports and archived records disagree")
    written = [int(x) for x in re.findall(r"^Saved 25 records in (\d+) bytes$",notes,re.M)]
    require(written==[p["bytes"] for p in packs[int(reused):]], "storage counts")
    if local:
        checks = [json.loads(s) for s in notes.splitlines() if s.startswith('{"plans":')]
        final = read(folder/"record.json")
        require(len(checks)==1 and all(checks[0][k]==v for k,v in final["identity"].items())
                and checks[0]["theorems"]==["LocalCertified.nearby","LocalCertified.at_origin"]
                and checks[0]["olean"]==final["artifacts"]["LocalCertified.olean"]
                and checks[0]["axioms"]==digest(folder/"assumptions.txt"), "local fresh import")
        reports = [json.loads(s) for s in notes.splitlines() if s.startswith('{"level":')]
        times = [r for r in reports if r["level"]==0]
        require([r["slot"] for r in times]==list(range(SAVE//SLOT)), "local worker sequence")
        require([(r["level"],r["slot"]) for r in reports if r["level"]!=0]==
                [(1,i) for i in range(16)]+[(2,0)], "local joins")
        seconds = [r["cpu"] for r in times]
        total = folder/"local.time"
        require('Command being timed: "./run local 999750 1000000 --compact"' in total.read_text()
                and sum(r["cpu"] for r in reports)<=cpu_time(total)+0.02, "local process total")
        if folder==BASE/"late" or any((folder/f).exists() for f in ("recheck.time","recheck.txt")):
            recheck(folder,notes,reports)
    else:
        seconds = [cpu_time(DATA/"worker.time")] if reused else []
        for i in range(int(reused),SAVE//SLOT):
            path = folder/f"slot{i}.time"
            require(f'Command being timed: "./run work 0 0 {i} --compact"' in path.read_text(),
                    "wrong slot timer")
            seconds.append(cpu_time(path))
    for k,t in enumerate(seconds):
        events = rows[k*SLOT:(k+1)*SLOT]
        require(0<sum(r["stats"]["cpu"] for r in events)<=t+0.01,
                "annual subtotals exceed worker clock")
    return seconds


def projection(seconds, reference, ready, margin):
    """The measured 250 years already contain all 1,125 years of replay."""
    require(isinstance(ready,int) and 0<=ready<=YEARS and ready%50000==0, "input stages")
    require(0<=margin<=500, "margin")
    n,levels,offsets = layout()
    require(len(seconds)==SAVE//SLOT and all(v>0 for v in seconds),"ten measured workers")
    count = YEARS//SAVE
    jobs = n*sum(levels)
    require((n*len(offsets),n*sum(offsets),jobs)==(40000,4500000,66700), "grid totals")
    work = count*sum(seconds)/3600
    joins = jobs*reference["join"]/3600
    serial = (YEARS-ready)//SAVE*reference["prepare"]/3600
    total = work+joins+serial
    return dict(block_seconds=sum(seconds), workers_with_replay=work, joins=joins, serial=serial,
                active_cpu_hours=total, with_allowance=total*(1+margin/100))


def review(folder, local, ready=200000, margin=25, rates=None):
    rows, packs = validate_chain(folder, local)
    seconds = timers(folder, rows, packs, local)
    models = {"original":measurements(),"repeat":validate(BASE/"rebuild"),
              "clean":validate(BASE/"clean")}
    if rates is not None:
        models["target"] = validate(rates)
    return dict(initial_state="independent" if local else "epoch", start=YEARS-SAVE if local else 0,
                years=SAVE, steps=sum(x["steps"] for x in rows), ready=ready, margin=margin,
                worker_cpu_seconds=seconds, packed_bytes=sum(p["bytes"] for p in packs),
                proposal_bytes=sum(x["bytes"] for x in rows),
                peak_scratch_bytes=max(r["stats"]["scratch_bytes"] for r in rows),
                peak_worker_KiB=max(r["stats"]["worker_peak_KiB"] for r in rows),
                projections={k:projection(seconds,v,ready,margin) for k,v in models.items()})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scope",choices=["early","late","both"],default="both")
    parser.add_argument("--ready",type=int,default=200000)
    parser.add_argument("--margin",type=float,default=25)
    parser.add_argument("--collect",nargs=2,type=Path,metavar=("TRUSTED_KIT","NEW_FOLDER"))
    parser.add_argument("--read",type=Path,help="read one additional sample directory")
    parser.add_argument("--rates",type=Path,help="include the generator and join clocks of a calibration")
    args = parser.parse_args()
    if args.scope=="both" and (args.read or args.collect):
        parser.error("select either early or late for --read or --collect")
    if args.collect:
        if args.read or args.rates:
            parser.error("collect separately from reading or applying rates")
        collect(*args.collect,args.scope=="late")
        return
    cases = ["early","late"] if args.scope=="both" else [args.scope]
    if args.read and args.scope=="early":
        require((args.read/"slot0.time").is_file(), "measure all ten workers on a fresh prefix")
    result = {k:review(args.read or BASE/k,k=="late",args.ready,args.margin,args.rates)
              for k in cases}
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
