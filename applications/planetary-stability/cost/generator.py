"""Check the serial C++ generator at the edge of the archive and on two local trials."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile

if __package__:
    from . import estimate as c
else:
    import estimate as c

APP = c.BASE.parent
OUT = c.BASE/"generator"
CASES = ((249750,250000,"later"), (963250,963497,"independent"), (999750,1000000,"independent"))


def settings(start,stop):
    return ["./advance","frame.txt",str(stop-start),"25","250","output",f"t{start}.bin"]


def node(propose,file,tick):
    """Use the ordinary Rust encoder to compare the entire state, frame and inverse."""
    data = file.read_bytes()
    marker = tick.to_bytes(8,"little")
    c.require(len(data)==47968 and data[:16]==b"SS901"+bytes(3)+marker,"wrong date")
    wire = b"SS9P"+data[8:]+bytes(1)+marker
    result = sp.run([propose,"--framed"],input=wire,check=True,capture_output=True)
    raw = result.stdout
    coded = raw[16:-20]
    c.require(raw[:16]==b"SS9H"+marker+len(coded).to_bytes(4,"little") and
              raw[-20:]==bytes(4)+marker+bytes(8) and len(coded)>100000,"encoding")
    return hashlib.sha256(coded).hexdigest()


def measure(kit,inputs,dst):
    """Time only the generator. Work outside the kit to avoid changing any proof inputs."""
    sys.path.insert(0,str(kit/"tools"))
    import kit as k
    c.require(k.KIT==kit and k.g.pin.verify()==c.digest(kit/"engine/engine.json"),"engine")
    exe = kit/"tools/advance"
    propose = kit/"engine/formal/build/million/propose"
    frame = kit/"data/frame.txt"
    identity = c.read(kit/"data/identity.json")
    c.require(c.digest(exe)==identity["generator"] and
              c.digest(frame)==identity["frame"]==c.digest(APP/"inputs/frame.txt"),"kit inputs")
    dst.mkdir()
    result = []
    for first,last,kind in CASES:
        seed = inputs/kind/f"t{first}.bin"
        timer = dst/f"{first}.time"
        with tempfile.TemporaryDirectory() as work:
            y = Path(work)
            (y/"advance").symlink_to(exe)
            (y/"frame.txt").symlink_to(frame)
            (y/seed.name).symlink_to(seed)
            tmp = y/"output"
            tmp.mkdir()
            with (tmp/"run.log").open("xb") as log,(tmp/"timing.log").open("xb") as diag:
                sp.run(["/usr/bin/time","-v","-o",timer,*settings(first,last)],
                       check=True,cwd=y,env=dict(os.environ,LC_ALL="C"),stdout=log,stderr=diag)
            clock = k.parse_log(tmp,first,last)
            c.require(c.digest(seed)==c.digest(tmp/seed.name),"generator start")
            end = tmp/f"t{last}.bin"
            p = dict(first=first,last=last,origin=kind,engine=identity["engine"],
                     generator=c.digest(exe),encoder=c.digest(propose),
                     source=c.digest(seed),result=c.digest(end),
                     left=node(propose,seed,first*128),right=node(propose,end,last*128),
                     cpu_seconds=c.cpu_time(timer),**clock)
            for name in ("run","timing"):
                raw = (tmp/(name+".log")).read_bytes()
                out = dst/f"{first}-{name}.txt"
                out.write_bytes(raw)
                p[name] = c.digest(out)
            print(json.dumps(p),flush=True)
            result.append(p)
    c.require(k.g.pin.verify()==identity["engine"] and c.digest(exe)==identity["generator"],
              "generator or engine changed")
    (dst/"trials.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")

def compare_last_block(folder):
    """Count changed integer fields, including any floating-point bound diagnostics."""
    import lzma
    archived = lzma.decompress((APP/"reports/ledger/logs/to250000.txt.xz").read_bytes())
    original = archived.splitlines()[-41:-1]
    regenerated = (folder/"249750-run.txt").read_bytes().splitlines()[1:-1]
    c.require(len(original)==len(regenerated)==40,"ten archived blocks")
    counts = {"BLOCK":0,"SQUARE":0,"NODES":0,"TAIL":0}
    for x,y in zip(original,regenerated):
        v,w = x.split(),y.split()
        name = v[0].decode("ascii")
        c.require(w[0]==v[0] and len(v)==len(w) and (name!="BLOCK" or v[:6]==w[:6]),
                  "different progress counters")
        counts[name] += sum(a!=b for a,b in zip(v,w))
    return counts


def review(folder=OUT):
    trials = c.read(folder/"trials.json")
    c.require(len(trials)==len(CASES),"generator cases")
    seeds = {(r["origin"],r["year"]):r["checkpoint_sha256"]
             for r in c.read(APP/"million/seeds/manifest.json")["records"]}
    serial = c.read(APP/"reports/checkpoints-250000.json")["archive"]
    total,years = 0,0
    for (a,b,origin),row in zip(CASES,trials,strict=True):
        c.require((row["first"],row["last"],row["origin"])==(a,b,origin) and
                  row["source"]==seeds[origin,a] and
                  all(re.fullmatch(r"[a-f0-9]{64}",row[k]) for k in
                      ("engine","generator","encoder","left","right","result")), "starting point")
        clock = folder/f"{a}.time"
        c.require(0<row["cpu_seconds"]==c.cpu_time(clock) and
                  'Command being timed: "'+" ".join(settings(a,b))+'"' in clock.read_text(),
                  "generator clock")
        lines = (folder/f"{a}-run.txt").read_text().splitlines()
        c.require(lines[0]==f"SS9A 1 128 66 36 {128*a} {128*b}" and
                  lines[-1]==f"END {128*b}" and len(lines)==42 and
                  all(c.digest(folder/f"{a}-{key}.txt")==row[key] for key in ["run","timing"]) and
                  (folder/f"{a}-timing.txt").read_text().splitlines()[-1].startswith("ADAPT "),
                  "complete integration")
        count = half = 0
        for i,k in enumerate(range(a,b,25)):
            part = [line.split() for line in lines[4*i+1:4*i+5]]
            c.require([(v[0],len(v)) for v in part]==
                      [("BLOCK",8),("SQUARE",91),("NODES",55),("TAIL",32)],"block structure")
            start,stop,n,h = map(int,part[0][1:5])
            c.require((start,stop)==(128*k,128*min(k+25,b)) and h>=0 and 2*n-h==2*(stop-start),
                      "steps")
            count += n
            half += h
        c.require((count,half)==(row["steps"],row["half_steps"]),"step totals")
        if origin=="later":
            c.require(row["source"]==serial[f"results/to250000/t{a}.bin"] and
                      row["result"]==serial[f"results/to250000/t{b}.bin"],"archived endpoint")
        else:
            local = c.read(APP/f"reports/local-{b-1}/leaf.json")["artifacts"]["right.txt"]
            c.require(row["right"]==local,"local proof endpoint")
        if folder.resolve()==OUT.resolve():
            c.require(row["generator"]==c.read(c.BASE/"clean/advance.json")["generator"] and
                      row["engine"]==c.digest(c.BASE/"clean/engine.json") and
                      row["encoder"]==c.read(c.BASE/"clean/engine.json")["files"]["formal/build/million/propose"],
                      "published programs")
        total += row["cpu_seconds"]
        years += b-a
    c.require(all(len({r[k] for r in trials})==1 for k in ("engine","generator","encoder")),
              "inconsistent generator")
    changes = compare_last_block(folder)
    if folder.resolve()==OUT.resolve():
        c.require(changes=={"BLOCK":20,"SQUARE":0,"NODES":0,"TAIL":0},"archived C and E fields")
    base = c.estimate(c.measurements())
    rate = total/years
    serial_hours = rate*(base["years"]-base["ready"])/3600
    original = base["cpu_by_component"]["serial"]
    return dict(years=years,cpu_seconds=round(total,2),seconds_per_year=rate,
                last_block_changes=changes,
                original_serial_hours=original,isolated_serial_hours=serial_hours,
                revised_total_hours=base["cpu_hours"]-original+serial_hours)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--measure",type=Path,metavar="KIT")
    parser.add_argument("--inputs",type=Path)
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    if args.measure:
        if not (args.output and args.inputs):
            parser.error("--measure needs restored --inputs and a fresh --output directory")
        measure(args.measure.resolve(),args.inputs.resolve(),args.output.resolve())
    elif args.inputs:
        parser.error("--inputs requires --measure")
    else:
        print(json.dumps(review(args.output or OUT),indent=2))
