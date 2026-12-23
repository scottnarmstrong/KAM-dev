#!/usr/bin/env python3
"""Measure the 15 complete level-one joins within the first 250 years.

Run from the application. Measurement requires a trusted production kit
containing the first ten compressed annual packs. All joins run in a
temporary copy with an empty output directory. Reading needs only Python.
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
    from . import calibrate as z
    from .blocks import module
else:
    import estimate as c
    import calibrate as z
    from blocks import module


N = c.SAVE // c.FANOUT
STAGE = Path("work/proofs/stage00")
require = c.require


def lower(work, i):
    return work / "compact/level0" / f"slot{i:05d}.xz"


def measure(source, folder):
    """Read the input archive only. No timing uses a previously built join."""
    src, folder = source.resolve(), folder.resolve()
    require(not folder.exists(), "choose a fresh destination")
    require(not folder.is_relative_to(src), "put the measurement outside the kit")
    pre = src/STAGE
    files = [lower(pre,i) for i in range(c.SAVE//c.SLOT)]
    require((pre/"plan.json").is_file() and all(f.is_file() for f in files),
            "complete all ten level-zero tasks through year 250 first")
    folder.mkdir(parents=True)
    with tempfile.TemporaryDirectory() as work:
        kit = Path(work)/"replica"
        kit.mkdir()
        for name in ("data","engine","tools"):
            shutil.copytree(src/name,kit/name)
        for name in ("run","SHA256SUMS","lakefile.toml","README.md"):
            shutil.copy2(src/name,kit/name)
        z.run(kit,folder,"check","check")
        z.run(kit,folder,"plan","plan","0")
        home = kit/STAGE
        signature = c.digest(home/"plan.json")
        require(signature==c.digest(pre/"plan.json"), "the copy gives a different stage plan")
        lower(home,0).parent.mkdir(parents=True,exist_ok=True)
        for i,path in enumerate(files):
            shutil.copyfile(path,lower(home,i))
        inputs = [c.digest(lower(home,i)) for i in range(len(files))]
        upper = home/"compact/level1"
        for i in range(N):
            key = f"join{i}"
            require(not (upper/f"slot{i:05d}.xz").exists(),"cached join")
            z.run(kit,folder,key,"work","0","1",str(i),"--compact",timed=True)
        # Untimed unpacking, comparison of hashes and inspection of the
        # whole proof record are separate from each measured invocation.
        sys.path.insert(0,str(kit/"tools"))
        import compact
        require(compact.KIT==kit, "other compact kit already imported")
        witness = []
        for i in range(N):
            base = c.FANOUT*i
            pack = upper/f"slot{i:05d}.xz"
            left = c.TICK*base
            name = module(base,c.FANOUT)
            root = Path(work)/name
            compact.unpack(pack,signature,[(left,left+c.TICK*c.FANOUT)],Path(work))
            record = c.read(root/"record.json")
            require(record["artifacts"]==
                    {p.name:c.digest(p) for p in root.iterdir() if p.name!="record.json"},
                    "inconsistent files in pack")
            witness.append(dict(record=record,bytes=pack.stat().st_size,sha256=c.digest(pack)))
        rec = dict(plan=signature,inputs=inputs,joins=witness,processor=z.processor(),
                   engine=c.digest(kit/"engine/engine.json"),compact=c.digest(kit/"tools/compact.py"))
        (folder/"records.json").write_text(json.dumps(rec,indent=2,sort_keys=True)+"\n")


def review(folder, prefix=None):
    """Use each outer timer once. Compare to the published pilot at 200,000 ready years."""
    rec = c.read(folder/"records.json")
    grid, plan = [json.loads(row) for row in (folder/"plan.txt").read_text().splitlines()]
    require(grid["anchored"] and grid["start"]==0 and grid["years"]==c.STAGE and
            plan["stage"]==0 and plan["width"]==c.FANOUT and rec["plan"]==plan["plan"] and
            rec["engine"]==c.read(folder/"check.txt")["engine"] and
            rec["compact"]==c.digest(c.BASE.parent/"million/kit/compact.py"),"kit identity")
    require(len(rec["inputs"])==10 and len(rec["joins"])==N==15,"expected 10 packs and 15 joins")
    if prefix is not None:
        annual = c.read(prefix/"annual.json")
        require(rec["plan"]==c.digest(prefix/"plan.json") and
                rec["inputs"]==[p["sha256"] for p in c.read(prefix/"packs.json")],
                "different prefix")
    cpu, wall, sizes = [], [], []
    for i,packed in enumerate(rec["joins"]):
        start = i*c.FANOUT
        label = module(start,c.FANOUT)
        output = packed["record"]
        stats = output["stats"]
        key = f"join{i}"
        clock = folder/(key+".time")
        require(f'Command being timed: "./run work 0 1 {i} --compact"' in clock.read_text(),
                "unexpected invocation")
        t = c.cpu_time(clock)
        log = (folder/(key+".txt")).read_text().splitlines()
        require(len(log)==3 and log[-1]==f"Saved 1 records in {packed['bytes']} bytes" and
                re.fullmatch(r"[a-f0-9]{64}",packed["sha256"]) and packed["bytes"]>0,
                "missing join or reuse of cached proof")
        job = json.loads(log[0])
        name,steps,inner = log[1].split(" ",2)
        require((job["stage"],job["level"],job["slot"],job["begin"],job["end"])==
                (0,1,i,start,start+c.FANOUT) and
                output["name"]==name==label and output["steps"]==int(steps) and
                output["plan"]==rec["plan"] and stats==json.loads(inner) and
                0<stats["cpu"]<=t+.01 and output["children"]==[module(start+k)
                for k in range(c.FANOUT)],"join record or coverage")
        if prefix is not None:
            rows = annual[start:start+c.FANOUT]
            files = output["artifacts"]
            require(output["steps"]==sum(r["steps"] for r in rows) and
                    files["left.txt"]==rows[0]["artifacts"]["left.txt"] and
                    files["right.txt"]==rows[-1]["artifacts"]["right.txt"],"wrong boundary")
        cpu.append(t)
        wall.append(z.elapsed(clock))
        sizes.append(packed["bytes"])
    mean = sum(cpu)/N
    difference = mean-c.measurements()["join"]
    stages, levels, _ = c.layout()
    low = stages*levels[0]
    total = stages*sum(levels)
    require((low,total)==(62500,66700),"join counts")
    baseline = c.estimate(c.measurements())["cpu_hours"]
    return dict(cpu_seconds=cpu,elapsed_seconds=wall,packed_bytes=sizes,mean_cpu=mean,
                level_one_count=low,all_levels_count=total,
                level_one_only_hours=baseline+low*difference/3600,
                all_levels_hours=baseline+total*difference/3600)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--measure",type=Path,help="trusted kit with first 250 years in compact packs")
    parser.add_argument("--folder",type=Path,help="new output for measurement or existing run to read")
    parser.add_argument("--prefix",type=Path,help="also compare with corresponding collected annual records")
    args = parser.parse_args()
    if args.measure and not args.folder:
        parser.error("choose a new output directory with --folder")
    if args.measure:
        measure(args.measure,args.folder)
    book = args.folder or c.BASE/"joins"
    prefix = args.prefix or (None if args.folder else c.BASE/"early")
    print(json.dumps(review(book,prefix),indent=2))


if __name__=="__main__":
    main()
