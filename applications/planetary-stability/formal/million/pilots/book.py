#!/usr/bin/env python3
"""Replay integer summaries in Lean, using kernel reduction at the default limits.

First build the pilot modules with build.py. Only the integer ledger is
discharged. Each motion theorem retains its hypotheses for the two streams.
"""
import argparse
import json
import os
from pathlib import Path
import re
import resource
import subprocess as sp
import sys
import time

from book_data import REPORTS, VOLUME, LENGTH, SPLIT, need, blocks, ranges, aggregate, digest, read
from book_sources import audit, conclusion, goals, pages, theorem_name, volume


HERE = Path(__file__).resolve().parent
LIMITS = (170000,200000,250000)
LEAN = ["lean","-j1","-DautoImplicit=false","-DrelaxedAutoImplicit=false"]


def sha(path):
    return digest(path.read_bytes())


def child():
    t = resource.getrusage(resource.RUSAGE_CHILDREN)
    return t.ru_utime+t.ru_stime


def identity(years,rows,times):
    lo,hi = ranges(aggregate(rows))
    return dict(years=years,split=SPLIT,at_change=times[SPLIT//LENGTH],end=times[-1],
                blocks=len(rows),bounds_millionths_AU=dict(lo=lo,hi=hi),
                integration=sha(REPORTS/f"integration-{years}.json"),goals=goals(years),
                conditional_motion=True)


def environment():
    sys.path.insert(0,str(HERE.parents[1]))
    import build
    modules,deps = build.inventory("pilots")
    version = build.configure(modules)
    names = build.plan(modules,deps,["BookTransfer"])
    source,compiled = {},{}
    for name in names:
        folder,out,relative = modules[name]
        obj = out/relative.with_suffix(".olean")
        info = read(build.BUILD/"checks"/name/"record.json")
        source[name] = sha(folder/relative)
        compiled[name] = sha(obj)
        need(source[name]==info["input"]["source"] and compiled[name]==
             info["products"][str(obj.relative_to(build.BUILD))],"stale pilot "+name)
    return dict(lean=version,mathlib=build.MATHLIB,sources=source,compiled=compiled,
                drivers={k:sha(HERE/k) for k in ("book.py","book_sources.py","book_data.py")})


def inspect(text,years):
    """The ledger uses no native decisions. The motion theorem must keep all three premises."""
    names = goals(years)
    lines = text.splitlines()
    for line,goal in zip(lines[:len(names)],names,strict=True):
        first = "'"+goal+"'"
        if line==first+" does not depend on any axioms":
            continue
        m = re.fullmatch(re.escape(first)+r" depends on axioms: \[([^\]]+)\]",line)
        need(m and set(m[1].split(", ")) <= {"propext","Classical.choice","Quot.sound"},
             "unexpected assumption for "+goal)
    for k in ("epoch","motion","neptune_pluto"):
        need(sum(line.startswith("SS9.Log."+theorem_name(years)+"."+k+" ") for line in lines)==1,
             "missing declaration "+k)
    need(text.count("SS9.Log.Window.Input")==4 and text.count("SS9.Log.Window.Interface")==2,
         "unexpected local hypotheses")


def run(folder,name,text,prior=None,probe=False):
    """Existing objects are accepted only against a previous complete record."""
    file = folder/(name+".lean")
    obj = file.with_suffix(".olean")
    log = file.with_suffix(".txt")
    if prior is not None:
        need(file.read_bytes()==text.encode() and prior["source"]==sha(file),"different input "+name)
        if not probe:
            need(prior["object"]==sha(obj),"different compiled result "+name)
            return prior
        need(prior["log"]==sha(log),"different assumption list "+name)
    else:
        need(not any(p.exists() for p in (file,obj,log)),"unexpected output "+name)
        file.write_text(text)
    cmd = LEAN+([] if probe else ["-o",obj.name])+[file.name]
    start,elapsed = child(),time.monotonic()
    proc = sp.run(cmd,cwd=folder,stdout=sp.PIPE,stderr=sp.STDOUT)
    stats = dict(cpu=round(child()-start,4),wall=round(time.monotonic()-elapsed,4))
    if proc.returncode or (not probe and proc.stdout):
        print(proc.stdout.decode()[:5000],file=sys.stderr)
        raise ValueError(f"inspect {file}")
    if not probe:
        rec = dict(source=sha(file),object=sha(obj),**stats)
    else:
        if prior is None:
            log.write_bytes(proc.stdout)
        need(log.read_bytes()==proc.stdout,"new import differs")
        rec = dict(source=sha(file),log=sha(log),**stats)
    print(name,stats,flush=True)
    return rec


def sources(rows,times):
    for i in range(len(rows)//VOLUME):
        a,b = i*VOLUME,(i+1)*VOLUME
        yield volume(i),pages(rows[a:b],times[a:b+1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out",type=Path,help="new output or existing result for a repeat import")
    parser.add_argument("--through",type=int,choices=LIMITS,default=max(LIMITS))
    parser.add_argument("--audit",action="store_true",help="verify files and reimport each result")
    a = parser.parse_args()
    folder = a.out.resolve()
    folder.mkdir(parents=True,exist_ok=a.audit)
    data = environment()
    os.environ["LEAN_PATH"] = str(folder)+os.pathsep+os.environ["LEAN_PATH"]
    path = folder/"summary.json"
    old = read(path) if a.audit else None
    if old:
        need(old["environment"]==data and old["through"]==a.through,"changed inputs")
    results = {}
    files = {}

    def get(name,source,probe=False):
        prior = old["files"][name] if a.audit else None
        files[name] = run(folder,name,source,prior,probe)

    rows,times = blocks(a.through)
    for name,q in sources(rows,times):
        get(name,q)
    for y in LIMITS:
        if y>a.through:
            break
        earlier,marks = (rows,times) if y==a.through else blocks(y)
        need(earlier==rows[:len(earlier)] and marks==times[:len(marks)],"inconsistent prefix")
        tag = theorem_name(y)
        results[tag] = identity(y,earlier,marks)
        get(tag,conclusion(earlier,marks))
        get(tag+"Import",audit(y),True)
        inspect((folder/(tag+"Import.txt")).read_text(),y)
    report = dict(through=a.through,environment=data,results=results,files=files)
    if a.audit:
        need(json.loads(json.dumps(results))==old["results"] and
             set(files)==set(old["files"]),"changed ledger or coverage")
    else:
        path.write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")
    print(f"PASS  {len(rows):,} blocks and {len(results)} conditional motion statements")


if __name__=="__main__":
    main()
