#!/usr/bin/env python3
"""Check the first change of checkpoint and the first complete level-two join.

Use --measure on a trusted production kit after ./run prefix 250. It adds
one worker task and three joins. The kit's bounded starter stays at 250.
"""
import argparse
import json
from pathlib import Path
import shutil
import sys

# The production engine imports its own native/blocks.py by its short
# name during collection. Leave that name free, including in script mode.
if not __package__:
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from cost import blocks, calibrate as z, estimate as c

T, W = c.TICK, c.FANOUT
YEARS = c.SAVE+c.SLOT
BASE = c.BASE.parent/"reports/boundary"
TASKS = [("worker",0,10),("join15",1,15),("join16",1,16),("upper",2,0)]
require = c.require


def put(path,data):
    path.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")


def measure(kit,folder):
    """Time fresh tasks using the same full stage plan. Preserve all successful work."""
    kit,folder = kit.resolve(),folder.resolve()
    require(not folder.exists(),"choose a new measurement folder")
    stage = kit/"work/proofs/stage00"
    stored = stage/"compact"
    for label,level,i in TASKS:
        f = stored/f"level{level}"/f"slot{i:05d}.xz"
        require(not f.exists() and not f.with_suffix(".partial").exists(),"cached work for "+label)
    old = kit/"work/first250/verified.json"
    require(old.is_file() and c.read(old)["years"]==c.SAVE,"first complete ./run prefix 250")
    for level,count in ((0,10),(1,15)):
        require(all((stored/f"level{level}"/f"slot{i:05d}.xz").is_file() for i in range(count)),
                "missing inputs from the first 250 years")
    folder.mkdir(parents=True)
    z.run(kit,folder,"check","check")
    for label,level,i in TASKS:
        z.run(kit,folder,label,"work","0",str(level),str(i),"--compact",timed=True)


def collect(kit,folder):
    """Read the exact proof objects, including all 275 annual leaves. Import twice."""
    kit,folder = kit.resolve(),folder.resolve()
    sys.path.insert(0,str(kit/"tools"))
    import compact
    from conclusion import physical, Segment
    require(compact.KIT==kit and compact.SAVE==c.SAVE and compact.LEAVES==c.SLOT,
            "incompatible kit")
    w = compact.worker(0,True)
    require(w.grid.describe()==compact.layout(0).describe(),"expected the full first stage")
    spans = [w.grid.part(0,i) for i in range(YEARS)]
    out = kit/"work/first275"
    with compact.access(w):
        cache = {span:w.verify(span,[]) for span in spans}
        w.connection(None,spans)
        joins = []
        for level,n in [(1,17),(2,1)]:
            for i in range(n):
                (span,children), = compact.group(w.grid,level,i)
                rec = w.verify(span,children)
                ends = w.connection(span,children)
                require(len(children)==W and
                        all(compact.b.digest(v)==rec["artifacts"][k] for k,v in ends.items()) and
                        rec["steps"]==sum(cache[s]["steps"] for s in children),"bad join "+str(span))
                joins.append(rec)
                cache[span] = rec
        top = [w.grid.part(2,0),w.grid.part(1,16),*spans[272:]]
        parts = [Segment(*s,cache[s]["steps"],w.path(s),w.grid.leaves(*s),w.center) for s in top]
        imports = [physical(out,parts,check=(out/"LongCertified").exists()),
                   physical(out,parts,check=True)]
        require(all(d["years"]==d["native_decisions"]==YEARS and
                    d["steps"]==sum(cache[s]["steps"] for s in spans) for d in imports),
                "different final statement")
        put(folder/"annual.json",[cache[s] for s in spans[c.SAVE:]])
        put(folder/"joins.json",joins)
        put(folder/"imports.json",imports)
    name = blocks.module(0,YEARS)
    for f,dst in [(out/"LongCertified/record.json","record.json"),
                  (out/"LongCertified/LongCertified.lean","statement.txt"),
                  (out/"LongCertified/LongCertified.log","assumptions.txt"),
                  (out/name/"record.json","composition.json")]:
        shutil.copyfile(f,folder/dst)
    packed = {}
    for level,n in [(0,11),(1,17),(2,1)]:
        for i in range(n):
            f = compact.packed(w.home/"compact",(level,i))
            packed[f"{level}/{i}"] = dict(sha256=c.digest(f),bytes=f.stat().st_size)
    put(folder/"run.json",dict(engine=c.digest(kit/"engine/engine.json"),plan=w.signature,
        processor=z.processor(),prefix=c.digest(kit/"work/first250/verified.json"),packs=packed,
        tools={f:c.digest(kit/"tools"/f) for f in ("conclusion.py","compact.py","dispatch.py","kit.py")}))


def group(rec,start,width,children,plan):
    """Check a complete join, including the step totals and both outer endpoints."""
    name = blocks.module(start,width)
    a = rec["artifacts"]
    require(rec["name"]==name and rec["plan"]==plan and
            [r["name"] for r in children]==rec["children"] and len(children)==W and
            rec["steps"]==sum(r["steps"] for r in children) and
            a["left.txt"]==children[0]["artifacts"]["left.txt"] and
            a["right.txt"]==children[-1]["artifacts"]["right.txt"] and
            all(blocks.valid_hash(a[name+suffix]) for suffix in (".lean",".log",".olean")),
            "invalid join "+name)


def clock(folder,key,level,i,pack,records):
    tick = folder/(key+".time")
    cmd = f"./run work 0 {level} {i} --compact"
    require(f'Command being timed: "{cmd}"' in tick.read_text(),"timed argument")
    raw = (folder/(key+".txt")).read_text().splitlines()
    width = c.SLOT if level==0 else W**level
    header = json.loads(raw[0])
    require((header["stage"],header["level"],header["slot"],header["begin"],header["end"])==
            (0,level,i,width*i,width*(i+1)) and len(raw)==2+len(records) and
            raw[-1]==f"Saved {len(records)} records in {pack['bytes']} bytes","cached or wrong job")
    for s,r in zip(raw[1:-1],records,strict=True):
        name,n,details = s.split(" ",2)
        require(name==r["name"] and int(n)==r["steps"] and json.loads(details)==r["stats"],
                "different task output")
    cpu = c.cpu_time(tick)
    require(0<sum(r["stats"]["cpu"] for r in records)<=cpu+.01,"incorrect enclosing timer")
    return cpu


def review(folder=BASE,prefix=c.BASE/"early"):
    early,old = blocks.validate_chain(prefix,False)
    rows = early+c.read(folder/"annual.json")
    joins = c.read(folder/"joins.json")
    run = c.read(folder/"run.json")
    engine = run["engine"]
    plan = c.digest(prefix/"plan.json")
    source = c.read(prefix/"plan.json")
    need_packs = {f"{lev}/{i}" for lev,n in [(0,11),(1,17),(2,1)] for i in range(n)}
    packs = run["packs"]
    archive = c.read(c.BASE.parent/"reports/overlap.json")["archive"]
    require(run["plan"]==plan and run["prefix"]==c.digest(prefix/"verified.json") and
            source["engine"]["signature"]==engine==c.read(folder/"check.txt")["engine"] and
            source["checkpoints"]["1"]==archive["results/main/t250.bin"] and
            set(packs)==need_packs and all(blocks.valid_hash(r["sha256"]) and r["bytes"]>0
                for r in packs.values()) and all(packs[f"0/{i}"]["sha256"]==p["sha256"]
                for i,p in enumerate(old)),"wrong checkpoint, kit or previous proof")
    require(all(run["tools"][k]==c.digest(c.BASE.parent/"million/kit"/k) for k in
                ("conclusion.py","compact.py")),"different composition rules")
    blocks.annual(rows,plan,0,YEARS)
    require(len(joins)==18,"join count")
    for i,rec in enumerate(joins[:17]):
        group(rec,i*W,W,rows[i*W:(i+1)*W],plan)
    group(joins[-1],0,W**2,joins[:16],plan)
    timed = [rows[c.SAVE:],[joins[15]],[joins[16]],[joins[17]]]
    seconds = {label:clock(folder,label,lev,i,packs[f"{lev}/{i}"],records)
               for (label,lev,i),records in zip(TASKS,timed,strict=True)}
    q = c.read(folder/"composition.json")
    name = blocks.module(0,YEARS)
    parts = [joins[-1],joins[16],*rows[272:]]
    starts = [0,256,272,273,274,275]
    expected = [dict(first=a*T,last=b*T,steps=r["steps"],olean=r["artifacts"][r["name"]+".olean"])
                for r,a,b in zip(parts,starts[:-1],starts[1:],strict=True)]
    require(q["inputs"]==dict(children=expected,signature=engine) and
            q["artifacts"]["left.txt"]==rows[0]["artifacts"]["left.txt"] and
            q["artifacts"]["right.txt"]==rows[-1]["artifacts"]["right.txt"],"composition")
    final = c.read(folder/"record.json")
    steps = sum(r["steps"] for r in rows)
    top = dict(first=0,last=YEARS*T,steps=steps,olean=q["artifacts"][name+".olean"])
    goal = dict(engine=engine,years=YEARS,steps=steps,native_decisions=YEARS,roots=[top])
    label = "LongCertified"
    log = folder/"assumptions.txt"
    proof = folder/"statement.txt"
    names = blocks.assumptions(log.read_text(),label,False,0,YEARS)
    files = final["artifacts"]
    require(final["identity"]==goal and c.digest(log)==files[label+".log"] and
            c.digest(proof)==files[label+".lean"] and
            all(s in proof.read_text() for s in ("Size.Detailed initial 275","Size.Detailed x₀ 275",
                                                  "1/10^32",name)),"final proof statement")
    imports = c.read(folder/"imports.json")
    require(len(imports)==2 and all(r["theorems"]==names and
            r["olean"]==files[label+".olean"] and r["axioms"]==files[label+".log"] and
            all(r[k]==v for k,v in goal.items()) for r in imports),"fresh imports")
    stages,levels,_ = c.layout()
    require(stages*levels[1]==3920,"level-two join count")
    return dict(years=YEARS,steps=steps,decisions=YEARS,checkpoint_year=250,
                common_endpoint=rows[250]["artifacts"]["left.txt"],
                first_level_two_years=256,cpu_seconds=seconds,
                level_two_change_hours=(seconds["upper"]-c.measurements()["join"])*3920/3600)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--measure",type=Path,help="kit with the first 250 years in compact packs")
    mode.add_argument("--collect",type=Path,help="collect proof results from the timed kit again")
    parser.add_argument("--folder",type=Path,help="directory for the extended measurement")
    parser.add_argument("--prefix",type=Path,default=c.BASE/"early",help="the matching 250-year records")
    args = parser.parse_args()
    if args.measure or args.collect:
        if not args.folder:
            parser.error("supply a measurement directory with --folder")
        if args.measure:
            measure(args.measure,args.folder)
        collect(args.measure or args.collect,args.folder)
    print(json.dumps(review(args.folder or BASE,args.prefix),indent=2))


if __name__=="__main__":
    main()
