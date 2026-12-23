#!/usr/bin/env python3
"""Plan or assemble a forward SS9L proof ending on a 25-year worker boundary.

Without --kit this prints a plan and an estimate, never a proof. In a trusted
production kit run the listed slots with --compact. The last stage may end
partway through the fixed schedule. Only complete groups wholly inside the
requested range are used there. The stored stage plans are never shortened.
"""
import argparse
import json
import math
from pathlib import Path
import shutil
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from cost import calibrate, estimate as c

need = c.require
CALENDAR = c.BASE/"calendar/calendar.jsonl"


def forest(start, years):
    """Cover an incomplete stage by maximal complete groups in chronological order."""
    need(0<years<c.STAGE and years%c.SLOT==0,"partial worker")
    span = 1
    while span*c.FANOUT<=years:
        span *= c.FANOUT
    roots = []
    left,remaining = start,years
    while span:
        q,remaining = divmod(remaining,span)
        for _ in range(q):
            roots.append([left,left+span])
            left += span
        span //= c.FANOUT
    need(left==start+years and remaining==0,"missing years")
    return roots


def plan(year,ready=200000):
    need(type(year) is int and 0<year<=c.YEARS and year%c.SLOT==0,
         "target must be a positive multiple of 25 through one million")
    need(type(ready) is int and 0<=ready<=c.YEARS and ready%c.STAGE==0,
         "initial inventory must be on the 50,000-year grid")
    rows = [json.loads(s) for s in CALENDAR.read_text().splitlines()]
    _,joins,_ = c.layout()
    stages = []
    for i,first in enumerate(range(0,year,c.STAGE)):
        row = rows[i]
        last = first+c.STAGE
        through = min(year,last)
        need((row["stage"],row["first_year"],row["through_year"],row["width"],
              row["years_per_slot"])==(i,first,last,c.FANOUT,c.SLOT),"calendar row")
        need(row["slots"]==[c.STAGE//c.SLOT,*joins],"different production grid")
        years = through-first
        if through==last:
            slots = row["slots"]
            roots = [[first,last]]
        else:
            # At an interior cutoff a final incomplete group is not a production job.
            slots = [years//c.SLOT]+[years//c.FANOUT**k for k in range(1,len(row["slots"]))]
            roots = forest(first,years)
            need(years-(c.FANOUT-1)*sum(slots[1:])==len(roots),"partial joins")
        stages.append(dict(stage=i,first_year=first,through_year=through,
                           slots=slots,full_stage=through==last,roots=roots))
    n = sum(p["slots"][0] for p in stages)
    j = sum(sum(p["slots"][1:]) for p in stages)
    required = max(c.MINIMUM_KIT_YEARS,len(stages)*c.STAGE)
    serial = max(0,required-ready)
    skip = sum(t%c.SAVE for t in range(0,year,c.SLOT))
    need(n*c.SLOT==year,"worker grid")
    return dict(years=year,years_ready=ready,inputs_required_through=required,
                worker_jobs=n,join_jobs=j,replay_years=skip,serial_years=serial,stages=stages)


def price(grid,rates):
    terms = dict(prove=grid["worker_jobs"]*rates["worker"]/3600,
                 replay=grid["replay_years"]*rates["prepare"]/c.SAVE/3600,
                 joins=grid["join_jobs"]*rates["join"]/3600,
                 serial=grid["serial_years"]*rates["prepare"]/c.SAVE/3600)
    clocks = {k:rates[k] for k in ("worker","prepare","join")}
    # Keep the published totals identical across Python versions with different sum algorithms.
    total = math.fsum(terms.values())
    return dict(pilot_seconds=clocks,cpu_by_component=terms,active_cpu_hours=total,
                with_25_percent=total*1.25)


def partial(w,stage,parent,kit,Segment):
    """Audit the included records and keep the roots beyond the unpacking cache."""
    counts = list(stage["slots"])
    counts[0] *= c.SLOT
    seen = {}
    cutoff = stage["through_year"]*c.TICK
    total = 0
    parts = []
    with kit.access(w):
        for level,count in enumerate(counts):
            for i in range(count):
                span = w.grid.part(level,i)
                kids = w.grid.children(level,i)
                need(span[1]<=cutoff and span not in seen and
                     (len(kids)==0 if level==0 else len(kids)==c.FANOUT),"incomplete group")
                row = w.verify(span,kids)
                if kids:
                    endpoints = w.connection(span,kids)
                    need(all(kit.b.digest(v)==row["artifacts"][k] for k,v in endpoints.items())
                         and row["steps"]==sum(seen[k][0] for k in kids),"inconsistent join")
                else:
                    total += row["steps"]
                seen[span] = row["steps"],row["artifacts"]
        for first,last in stage["roots"]:
            s = (first*c.TICK,last*c.TICK)
            n,hashes = seen[s]
            name = kit.g.module(*s)
            folder = parent/name
            shutil.copytree(w.path(s),folder)
            need(all(c.digest(folder/f)==h for f,h in hashes.items()),"changed during copy")
            center = w.center if kit.g.SEAM in s else None
            parts.append(Segment(*s,n,folder,w.grid.leaves(*s),center))
    need(total==sum(p.steps for p in parts),"step count in partial stage")
    return parts


def assemble(folder,kitdir,grid,audit):
    sys.path.insert(0,str(kitdir/"tools"))
    import compact as kit
    from conclusion import physical, Segment
    need(kit.KIT==kitdir and not c.read(kit.DATA/"identity.json").get("pilot",False)
         and (kit.SPAN,kit.LEAVES,kit.TICK,kit.SAVE,kit.WIDTH,kit.HORIZON)==
         (c.STAGE,c.SLOT,c.TICK,c.SAVE,c.FANOUT,c.YEARS),"wrong production kit")
    for stage in grid["stages"]:
        i = stage["stage"]
        stored = kit.stage(i)/"compact"
        for level,count in enumerate(stage["slots"]):
            for slot in range(count):
                need(kit.packed(stored,(level,slot)).is_file(),
                     f"missing completed task ./run work {i} {level} {slot} --compact")
    engine = kit.g.pin.verify()
    year = grid["years"]
    reference = kit.seeds(grid["inputs_required_through"])
    rows = [json.loads(s) for s in CALENDAR.read_text().splitlines()]
    with tempfile.TemporaryDirectory() as working:
        base = Path(working)
        parts = []
        plans = []
        for stage in grid["stages"]:
            i = stage["stage"]
            need(kit.report(i)==rows[i],"different stage layout")
            w = kit.worker(i,True,reference=reference)
            plans.append(w.signature)
            if stage["full_stage"]:
                parts.append(kit.audited(w,base))
            else:
                parts += partial(w,stage,base,kit,Segment)
        wanted = [(a*c.TICK,b*c.TICK) for s in grid["stages"] for a,b in s["roots"]]
        need([(p.first,p.last) for p in parts]==wanted and
             sum(len(p.leaves) for p in parts)==year,"dates or decisions")
        # This is the same proof and fresh import routine as ./run finish.
        result = physical(folder,parts,check=audit)
        need(result["engine"]==engine==kit.g.pin.verify() and
             result["years"]==result["native_decisions"]==year and
             result["steps"]==sum(p.steps for p in parts),"final proof")
        result.pop("import_stats")
        record = dict(years=year,plans=plans,inputs=[p.describe() for p in parts],result=result)
        stamp = folder/"verified.json"
        if audit:
            need(c.read(stamp)==record,"changed milestone")
        else:
            kit.b.dump(stamp,record)
    print("Independently imported" if audit else "Assembled and imported",
          year,"years,",result["steps"],"accepted steps",flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("year",type=int)
    parser.add_argument("--ready",type=int,help="initial inventory for timing only")
    parser.add_argument("--rates",type=Path,help="directory of target-node calibration records")
    parser.add_argument("--kit",type=Path,help="trusted production kit with completed compact tasks")
    parser.add_argument("--out",type=Path,help="new proof directory, existing one for --audit")
    parser.add_argument("--audit",action="store_true",help="verify the completed assembly again")
    args = parser.parse_args()
    if args.kit is None:
        if args.out or args.audit:
            parser.error("--out and --audit require --kit")
        grid = plan(args.year,200000 if args.ready is None else args.ready)
        rates = calibrate.validate(args.rates) if args.rates else c.measurements()
        print(json.dumps(dict(status="plan only",plan=grid,estimate=price(grid,rates)),
                         indent=2,allow_nan=False))
        return
    if not args.out or args.ready is not None or args.rates:
        parser.error("use --out with --kit and reserve --ready and --rates for timing only")
    grid = plan(args.year)
    kitdir = args.kit.resolve(strict=True)
    if args.audit:
        assemble(args.out.resolve(strict=True),kitdir,grid,True)
    else:
        dst = args.out.absolute()
        need(not dst.exists() and not dst.is_symlink(),"choose an unused output path")
        dst.parent.mkdir(exist_ok=True,parents=True)
        with tempfile.TemporaryDirectory(dir=dst.parent) as tmp:
            work = Path(tmp)/"assembled"
            work.mkdir()
            assemble(work,kitdir,grid,False)
            need(not dst.exists() and not dst.is_symlink(),"output path appeared during assembly")
            work.rename(dst)


if __name__=="__main__":
    main()
