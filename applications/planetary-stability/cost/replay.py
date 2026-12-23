"""Time the exact C++ skip used by production workers, plus one output tick."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if __package__:
    from . import estimate as c
else:
    import estimate as c

APP = c.BASE.parent
OUT = c.BASE/"replay"
OFFSETS = (25,125,225)
CASES = (("fixed",0,"early","early"),("adaptive",999750,"independent","late"))
BIN = "formal/build/million"


def commands(scheme,skip):
    return ["./"+scheme,"input.bin",str(skip*c.TICK),"1"]


def measure(engine,inputs,folder):
    """The Rust decode is outside the C++ timer. All files come from a trusted local build."""
    sys.path.insert(0,str(APP))
    from formal.native.blocks import Proposals
    binary = engine/BIN
    signature = c.read(engine/"engine.json")["files"]
    folder.mkdir()
    output = []
    rust = binary/"propose"
    c.require(c.digest(rust)==signature[BIN+"/propose"],"different Rust executable")
    for scheme,y,source,_ in CASES:
        exe = binary/scheme/"emit"
        seed = inputs/source/f"t{y}.bin"
        c.require(c.digest(exe)==signature[f"{BIN}/{scheme}/emit"],"different emitter")
        with tempfile.TemporaryDirectory() as tmp:
            work = Path(tmp)
            (work/scheme).symlink_to(exe.resolve())
            (work/"input.bin").symlink_to(seed.resolve())
            for skip in OFFSETS:
                name = f"{scheme}-{skip}.time"
                timing = (folder/name).resolve()
                run = subprocess.run(["/usr/bin/time","-v","-o",str(timing),*commands(scheme,skip)],
                                     cwd=work,env=dict(os.environ,LC_ALL="C"),check=True,
                                     stdout=subprocess.PIPE)
                raw = subprocess.check_output([rust,"--framed","--trim"],input=run.stdout)
                tick = (y+skip)*c.TICK
                feed = Proposals(io.BytesIO(raw),tick,tick+1)
                left,_,count = feed.take(tick+1,work/f"probe-{skip}")
                feed.finish()
                row = dict(scheme=scheme,checkpoint=y,offset=skip,input=c.digest(seed),
                           emitter=c.digest(exe),propose=c.digest(rust),timer=name,tick=tick,
                           left=hashlib.sha256(left).hexdigest(),probe_steps=count,
                           proposal=hashlib.sha256(raw).hexdigest(),cpu_seconds=c.cpu_time(timing))
                output.append(row)
                print(scheme,skip,row["cpu_seconds"],row["left"],flush=True)
    (folder/"records.json").write_text(json.dumps(output,indent=2,sort_keys=True)+"\n")


def review(folder=OUT):
    data = c.read(folder/"records.json")
    c.require([(v["scheme"],v["offset"]) for v in data]==
              [(scheme,k) for scheme,*_ in CASES for k in OFFSETS],"case order")
    times = {}
    seeds = c.read(APP/"million/seeds/manifest.json")["records"]
    late, = [v for v in seeds if v["year"]==999750 and v["origin"]=="independent"]
    for scheme,y,source,series in CASES:
        group = [v for v in data if v["scheme"]==scheme]
        annual = c.read(c.BASE/series/"annual.json")
        seed = late["checkpoint_sha256"] if y else c.read(c.DATA/"stage00.json")["checkpoints"]["0"]
        for row in group:
            k = row["offset"]
            date = (y+k)*c.TICK
            c.require(row["checkpoint"]==y and row["tick"]==date and row["input"]==seed and
                      annual[k]["name"]==f"LongFrom{date}To{date+c.TICK}" and
                      row["left"]==annual[k]["artifacts"]["left.txt"] and
                      row["probe_steps"] in (1,2), "replayed left endpoint")
            c.require(row["timer"]==f"{scheme}-{k}.time" and
                      re.fullmatch(r"[a-f0-9]{64}",row["proposal"]),"probe identity")
            timing = folder/row["timer"]
            cmd = " ".join(commands(scheme,k))
            c.require(f'Command being timed: "{cmd}"' in timing.read_text() and
                      c.cpu_time(timing)==row["cpu_seconds"]>0,"command or CPU time")
        times[scheme] = [v["cpu_seconds"] for v in group]
    c.require(len({v["propose"] for v in data})==1 and
              all(len({v["emitter"] for v in data if v["scheme"]==scheme})==1
                  for scheme in times),"inconsistent executables")
    if folder.resolve()==OUT.resolve():
        files = c.read(c.BASE/"clean/engine.json")["files"]
        for row in data:
            c.require(row["emitter"]==files[BIN+"/"+row["scheme"]+"/emit"] and
                      row["propose"]==files[BIN+"/propose"],"reference programs")
    # Price the real set of 40,000 offsets with these two sampled slopes.
    counts = dict(fixed=0,adaptive=0)
    for start in range(0,c.YEARS,c.SLOT):
        counts["fixed" if start<125000 else "adaptive"] += start%c.SAVE
    rates = {k:sum(v)/sum(OFFSETS) for k,v in times.items()}
    revised = sum(counts[k]*rates[k] for k in counts)/3600
    base = c.estimate(c.measurements())
    old = base["cpu_by_component"]["replay"]
    return dict(cpu_seconds=times,seconds_per_year=rates,replayed_years=counts,
                baseline_replay_hours=old,revised_replay_hours=revised,
                revised_total_hours=base["cpu_hours"]-old+revised)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--folder",type=Path)
    parser.add_argument("--inputs",type=Path,help="checkpoint directory restored by million/checkpoints.py")
    parser.add_argument("--measure",type=Path,metavar="ENGINE",help="trusted engine from the timing pilot")
    args = parser.parse_args()
    if args.measure:
        if not (args.folder and args.inputs):
            parser.error("specify --folder for fresh results and --inputs for restored checkpoints")
        measure(args.measure.resolve(),args.inputs,args.folder)
    elif args.inputs:
        parser.error("--inputs requires --measure")
    else:
        print(json.dumps(review(args.folder or OUT),indent=2))


if __name__=="__main__":
    main()
