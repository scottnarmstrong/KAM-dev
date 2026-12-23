#!/usr/bin/env python3
"""Restore the trial seeds, or reproduce a chosen range of 250-year checkpoints.

No option generates a Lean proof. Restore is inexpensive. Regeneration costs
roughly one hundred CPU-seconds per 250 years and is strictly opt-in.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess as sp
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
SEEDS = ROOT/"million/seeds"
EPOCH = ROOT/"inputs"
REPORTS = ROOT/"reports"
CHANGE = 150_000
ADAPT = 125_000
LAST = 250_000
STEP = 250


def need(test, message):
    if not test:
        raise ValueError(message)


def sha(f):
    with f.open("rb") as h:
        return hashlib.file_digest(h, "sha256").hexdigest()


def read(f):
    return json.loads(f.read_bytes())


def words(values, width):
    return b"".join(v.to_bytes(width,"little",signed=True) for v in values)


def encode(y, state, matrix):
    need(len(state)==54 and len(matrix)==54 and all(len(row)==54 for row in matrix),
         "state or frame dimensions")
    return (b"SS901"+bytes(3)+(128*y).to_bytes(8,"little")+words(state,24)+
            words([v for row in matrix for v in row],16))


def initial():
    """The first frame uses a 60-bit grid, stored subsequently with 96 bits."""
    sys.path.insert(0,str(ROOT/"src"))
    import model
    need(read(EPOCH/"model.json")==model.manifest(),"inconsistent epoch data")
    state = [round(x*2**160) for v in model.Q for x in v]
    state += [round(x*2**155) for v in model.V for x in v]  # 1/32 year
    frame = [[int(v)<<36 for v in row.split()] for row in (EPOCH/"frame.txt").read_text().splitlines()]
    return encode(0,state,frame)


def archive_name(side, y):
    if side=="early":
        return "main" if y<=ADAPT else "to150000"
    return "to200000" if y<=200000 else "to250000"


def checkpoint(side, y):
    need(side in ("early","later") and y%STEP==0 and
         (0<=y<=CHANGE if side=="early" else CHANGE<=y<=LAST), "input date")
    if side=="later" and y==CHANGE:
        return read(REPORTS/"prefix-170000.json")["sha256"]["t150000.bin"]
    directory = archive_name(side,y)
    index = "checkpoints-250000" if y>200000 else "overlap"
    return read(REPORTS/f"{index}.json")["archive"][f"results/{directory}/t{y}.bin"]


def from_archive(home, archive, through):
    """Import checked copies from a production archive without running the solver."""
    need(through in (CHANGE,200000,LAST),"select 150000, 200000 or 250000")
    count = 0
    for side,first,stop in [("early",0,CHANGE),("later",CHANGE,through)]:
        for y in range(first,stop+1,STEP):
            src = archive/archive_name(side,y)/f"t{y}.bin"
            write_once(saved(home,side,y),src.read_bytes(),checkpoint(side,y))
            count += 1
    print(f"Imported {count} saved inputs including both frames at {CHANGE}.")


def saved(home, side, y):
    return home/side/f"t{y}.bin"


def write_once(path, data, expected):
    need(hashlib.sha256(data).hexdigest()==expected,"incorrect reconstruction "+str(path))
    path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():
        need(path.read_bytes()==data,"a different checkpoint exists "+str(path))
        return
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        staged = Path(tmp)/path.name
        staged.write_bytes(data)
        os.link(staged,path)


def restore(home):
    seeds = read(SEEDS/"manifest.json")
    need(seeds["model"]=="SS9-1969" and seeds["coordinates"]==54 and seeds["scale"]==[160,96]
         and sha(REPORTS/"variations.json")==seeds["survey"],"model or survey")
    write_once(saved(home,"early",0),initial(),checkpoint("early",0))
    seen = set()
    for item in seeds["records"]:
        side, y = item["origin"],item["year"]
        need(side in ("early","later","independent") and y%STEP==0 and
             (side,y) not in seen and item["file"]==f"{side}-{y}.txt","unexpected seed")
        seen.add((side,y))
        path = SEEDS/item["file"]
        need(sha(path)==item["text_sha256"],"changed seed "+str(path))
        lines = path.read_text().splitlines()
        need(lines[0]==f"SS9-1969 {side} {y}" and len(lines)==57,"seed label or row count")
        values = [list(map(int,row.split())) for row in lines[1:]]
        need(len(values[0])==len(values[1])==27,"incorrect state")
        blob = encode(y,values[0]+values[1],values[2:])
        if side!="independent":
            need(checkpoint(side,y)==item["checkpoint_sha256"],"archive identity")
        write_once(saved(home,side,y),blob,item["checkpoint_sha256"])
    left,right = [saved(home,s,CHANGE).read_bytes() for s in ("early","later")]
    need(left[:1312]==right[:1312] and left[1312:]!=right[1312:],"frame change")
    print(f"Restored the epoch and {len(seen)} selected seeds. No intervals were checked.",
          flush=True)


def dates(first, through):
    need(0<=first<through<=LAST and first%STEP==through%STEP==0,
         f"choose dates on the 250-year grid from 0 to {LAST}")
    for y in range(first,through,STEP):
        yield ("early" if y<CHANGE else "later"),y


def audit(home, through):
    for side,y in dates(0,through):
        for k in (y,y+STEP):
            need(sha(saved(home,side,k))==checkpoint(side,k),f"changed {side} checkpoint {k}")
    print(f"Checked every saved input through {through}, including both frames at the switch"
          if through>CHANGE else f"Checked every saved input through {through}")


def generate(home, engine, first, through, repeat):
    steps = list(dates(first, through))
    need(engine.is_dir(),"pass the frozen engine directory")
    sys.path.insert(0,str(engine/"formal/million"))
    import pin
    from producer import CXX
    need(pin.root==engine,"wrong engine")
    identity = pin.verify()
    build = engine/"formal/build/million"
    print(f"{len(steps)} potential advances, up to {STEP*len(steps)} years. "
          "Each 250 years can take several minutes.",flush=True)
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        for style in sorted(set("fixed" if y<ADAPT else "adaptive" for _,y in steps)):
            sp.run(CXX+["driver.cpp","-o",str(work/style)],cwd=build/style,check=True)
        for side,y in steps:
            style = "fixed" if y<ADAPT else "adaptive"
            origin,dest = [saved(home,side,k) for k in (y,y+STEP)]
            need(sha(origin)==checkpoint(side,y),f"missing or incorrect start at {y}")
            expected = checkpoint(side,y+STEP)
            if dest.exists() and not repeat:
                need(sha(dest)==expected,f"incorrect saved output at {y+STEP}")
                continue
            begin = time.monotonic()
            with tempfile.TemporaryDirectory(dir=work) as out:
                out = Path(out)
                cmd = [work/style,EPOCH/"frame.txt",str(STEP),"25",str(STEP),out,origin]
                with (out/"run.log").open("wb") as stream:
                    sp.run(cmd,stdout=stream,check=True)
                lines = (out/"run.log").read_text().splitlines()
                need(lines[-1]==f"END {(y+STEP)*128}" and len(lines)==42,"incomplete advance")
                need((out/origin.name).read_bytes()==origin.read_bytes(),"different start")
                write_once(dest,(out/dest.name).read_bytes(),expected)
            print(f"{side} {y+STEP} {expected} {time.monotonic()-begin:.1f} s",flush=True)
    need(pin.verify()==identity,"engine changed during regeneration")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out",type=Path)
    parser.add_argument("--engine",type=Path,help="frozen engine for generating missing checkpoints")
    parser.add_argument("--first",type=int,default=0,help="first checkpoint for generation")
    parser.add_argument("--through",type=int,help="also generate all missing inputs up to this year")
    parser.add_argument("--repeat",action="store_true",help="also regenerate and compare existing files")
    parser.add_argument("--audit",type=int,help="verify the complete input sequence through this date")
    parser.add_argument("--from-archive",type=Path,
                        help="copy from a results/ directory through the --audit date")
    args = parser.parse_args()
    if args.from_archive and (args.audit is None or args.through is not None or args.repeat):
        parser.error("--from-archive requires --audit and excludes generation")
    home = args.out.resolve()
    restore(home)
    if args.from_archive:
        from_archive(home,args.from_archive,args.audit)
    if args.through is not None:
        if not args.engine:
            parser.error("--through requires --engine")
        generate(home,args.engine.resolve(),args.first,args.through,args.repeat)
    elif args.repeat or args.first or args.engine:
        parser.error("generation options require --through")
    if args.audit:
        audit(home,args.audit)


if __name__=="__main__":
    os.umask(0o077)
    main()
