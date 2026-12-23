#!/usr/bin/env python3
"""Measure a fresh SS9 pilot kit and recompute the four CPU costs.

Run 'measure' once on the target node. Use 'read' later with its small
record directory. A measurement takes about one thousand CPU-seconds.
"""
from pathlib import Path
import argparse
import json
import math
import os
import platform
import re
import shutil
import subprocess as sp
import time

if __package__:
    from . import estimate as c
else:
    import estimate as c

need = c.require


def checked_times(folder):
    times = {}
    for key in ("worker", "prepare", "join"):
        timer = folder/(key+".time")
        raw = timer.read_text()
        cmd = {"worker":"benchmark worker", "join":"benchmark join",
               "prepare":"prepare 150250"}[key]
        need(f'Command being timed: "./run {cmd}"' in raw, "wrong command")
        times[key] = c.cpu_time(timer)
    need(all(t > 0 for t in times.values()), "missing measurement")
    return times


def elapsed(path):
    """GNU time -v using the C locale, in minutes or hours."""
    text = path.read_text()
    matches = re.findall(r"^\s*Elapsed \(wall clock\) time \(h:mm:ss or m:ss\): "
                         r"(?:(\d+):)?(\d+):(\d+(?:\.\d+)?)\s*$", text, re.M)
    need(len(matches)==1, "missing or ambiguous elapsed time")
    hours, minutes, seconds = matches[0]
    need((not hours or int(minutes)<60) and float(seconds)<60, "elapsed time range")
    total = int(hours or 0)*3600 + int(minutes)*60 + float(seconds)
    need(total>0, "elapsed time resolution")
    return total


def time_projection(folder, workers, margin, ready):
    # This is a separate scheduling scenario. Wall time never enters the
    # estimate of active process CPU. Billed reservations can include idle time.
    elapsed_seconds = {k:elapsed(folder/(k+".time")) for k in ("worker","prepare","join")}
    projected = recalculate(elapsed_seconds,workers,margin,ready)["projection"]
    return dict(measured_wall_seconds=elapsed_seconds,
                schedule_at_measured_wall_rates={k:projected[k] for k in
                ("elapsed_hours","delayed_start_hours","delayed_reservation_core_hours",
                 "immediate_reservation_core_hours")})


def signature(kit):
    # Report binary identity separately from package identity. A new compiler
    # may change these hashes, even for the same mathematical definitions.
    orig = c.read(c.DATA/"engine.json")
    current = c.read(kit/"engine/engine.json")
    fields = ("libMillion.so", "fixed/emit", "adaptive/emit", "propose")
    programs = {}
    for key in fields:
        path = "formal/build/million/"+key
        ref = orig["files"][path]
        new = current["files"][path]
        need(new==c.digest(kit/"engine"/path), "changed executable "+key)
        programs[key] = dict(sha256=new, original=ref, identical=new==ref)
    return dict(engine=c.digest(kit/"engine/engine.json"),
                environment=current["environment"], programs=programs)


def processor():
    source = Path("/proc/cpuinfo")
    if source.is_file():
        for row in source.read_text().splitlines():
            if row.partition(":")[0].strip()=="model name":
                return row.partition(":")[2].strip()
    return platform.machine()


def run(kit, folder, key, *args, timed=False):
    cmd = ["./run", *args]
    print(" ".join(cmd),flush=True)
    env = dict(os.environ, LC_ALL="C", PYTHONDONTWRITEBYTECODE="1")
    if timed:
        cmd = ["/usr/bin/time","-v","-o",folder/(key+".time"),*cmd]
    with (folder/(key+".txt")).open("x") as log:
        proc = sp.run(cmd, cwd=kit, stdout=log, stderr=sp.STDOUT, env=env)
    need(proc.returncode==0, f"{key} failed, see {folder/(key+'.txt')}")


def copy_results(work, folder):
    batch = work/"benchmark/part000"
    leaves = [c.read(batch/f"LongFrom{128*i}To{128*(i+1)}/record.json") for i in range(25)]
    (folder/"annual.json").write_text(json.dumps(leaves,indent=2)+"\n")
    shutil.copyfile(batch/"LongFrom0To2048/record.json",folder/"join.json")


def compare_witnesses(folder):
    """Report agreement separately for the data, the code and the imported objects."""
    before, after = [c.read(d/"annual.json") for d in (c.DATA,folder)]
    need(len(before)==len(after)==25,"annual coverage")
    keys = ("bytes","name","proposal","steps","trimmed")
    counters = dict(proposals=0, endpoint_pairs=0, sources=0, assumption_logs=0, objects=0)
    for a,b in zip(before,after,strict=True):
        counters["proposals"] += all(a[k]==b[k] for k in keys)
        h,g = a["artifacts"],b["artifacts"]
        counters["endpoint_pairs"] += all(h[k]==g[k] for k in ("left.txt","right.txt"))
        for label,suffix in (("sources",".lean"),("assumption_logs",".log"),("objects",".olean")):
            key = a["name"]+suffix
            counters[label] += h[key]==g[key]
    return counters


def measure(kit, folder):
    need(not folder.exists(), "choose a new measurements directory")
    data = c.read(kit/"data/identity.json")
    need(data["pilot"] and data["through"]==150000, "use a fresh --pilot kit")
    work = kit/"work"
    need(not any((work/key).exists() for key in ("benchmark","benchmark-result","inputs")),
         "cached results would distort timings, unpack a fresh kit")
    folder.mkdir(parents=True)
    start = time.monotonic()
    run(kit,folder,"check","check")
    hardware = signature(kit)
    need(hardware["engine"]==data["engine"], "kit engine")
    (folder/"programs.json").write_text(json.dumps(hardware,sort_keys=True,indent=2)+"\n")
    run(kit,folder,"plan","benchmark","plan")
    run(kit,folder,"prepare","prepare","150250",timed=True)
    run(kit,folder,"worker","benchmark","worker",timed=True)
    run(kit,folder,"join","benchmark","join",timed=True)
    run(kit,folder,"finish","benchmark","finish")
    run(kit,folder,"audit","benchmark","audit")
    run(kit,folder,"recheck","check")
    for f,name in [(work/"inputs/to150250/record.json","advance.json"),
                   (work/"benchmark-result/record.json","result.json"),
                   (work/"benchmark-result/LongCertified.log","assumptions.txt"),
                   (work/"benchmark-result/LongCertified.lean","theorem.txt"),
                   (work/"benchmark/plan.json","plan.json")]:
        shutil.copyfile(f,folder/name)
    copy_results(work,folder)
    info = dict(seconds_including_setup=time.monotonic()-start,
                cpu_arch=platform.machine(), processor=processor(), platform=platform.system(),
                engine=data["engine"], enclosures=25, ticks=3200)
    info["files"] = {f.name:c.digest(f) for f in folder.iterdir()}
    (folder/"measurement.json").write_text(json.dumps(info,indent=2,sort_keys=True)+"\n")


def validate(folder):
    items = c.read(folder/"measurement.json")
    expected = {"worker.time","join.time","prepare.time","advance.json","result.json",
                "plan.json","assumptions.txt","theorem.txt","programs.json","annual.json","join.json"}
    expected.update(key+".txt" for key in
                    ("check","plan","prepare","worker","join","finish","audit","recheck"))
    need(set(items["files"])==expected and items["ticks"]==3200 and items["enclosures"]==25,
         "unexpected measurement index")
    for key in sorted(expected):
        need(c.digest(folder/key)==items["files"][key], f"changed {key}")
    ident = c.read(folder/"programs.json")
    need(ident["engine"]==items["engine"] and
         set(ident["programs"])=={"libMillion.so","fixed/emit","adaptive/emit","propose"},
         "wrong programs")
    orig = c.read(c.DATA/"engine.json")
    for key, program in ident["programs"].items():
        need(program["original"]==orig["files"]["formal/build/million/"+key] and
             program["identical"]==(program["sha256"]==program["original"]),
             "incorrect program comparison")
    check = c.read(folder/"check.txt")
    need(check==c.read(folder/"recheck.txt") and check["engine"]==items["engine"]
         and check["pilot"] and check["latest_input"]==150000, "kit changed")
    times = checked_times(folder)
    env = c.read(c.DATA/"environment.json")
    advance,plan,result = [c.read(folder/(k+".json")) for k in ("advance","plan","result")]
    need(advance["first"]==150000 and advance["through"]==150250 and
         advance["steps"]==32079 and advance["half_steps"]==158 and
         advance["source"]==env["checkpoint_at_150000"] and
         advance["output"]==env["checkpoint_at_150250"],"wrong generator result")
    proof = result["identity"]
    need(proof["years"]==proof["native_decisions"]==25 and proof["steps"]==3230
         and (proof["start"],proof["stop"],proof["origin"])==(0,3200,"initial"),
         "different problem or coverage")
    need(proof["plans"]==[c.digest(folder/"plan.json")] and
         plan["engine"]["signature"]==items["engine"] and
         plan["grid"]["jobs"]==[25,2,1], "incorrect plan or engine")
    need(plan["grid"]==dict(start=0,stop=3200,ticks=3200,years=25,unit=128,fanout=16,
                              jobs=[25,2,1],anchored=True) and
         plan["checkpoints"]=={"0":c.read(c.BASE.parent/"reports/overlap.json")
                              ["archive"]["results/main/t0.bin"]}, "wrong initial checkpoint")
    need("Verified 25 years from the epoch" in (folder/"audit.txt").read_text(),
         "no independent import")
    details = [json.loads(s) for s in (folder/"audit.txt").read_text().splitlines()
               if s.startswith("{") and "theorems" in s]
    need(len(details)==1 and details[0]["plans"]==proof["plans"] and
         details[0]["theorems"]==["LongCertified.nearby","LongCertified.epoch"]
         and details[0]["olean"]==result["artifacts"]["LongCertified.olean"] and
         details[0]["axioms"]==result["artifacts"]["LongCertified.log"] and
         details[0]["axioms"]==c.digest(folder/"assumptions.txt") and
         c.digest(folder/"theorem.txt")==result["artifacts"]["LongCertified.lean"],
         "incorrect theorem import")
    need(c.digest(folder/"assumptions.txt")==c.digest(c.DATA/"assumptions.txt"),
         "assumptions differ from the original pilot")
    rows = re.findall(r"^LongFrom(\d+)To(\d+) (\d+) (\{.*\})$",
                      (folder/"worker.txt").read_text(),re.M)
    need([(int(a),int(b)) for a,b,n,s in rows]==[(128*i,128*(i+1)) for i in range(25)]
         and sum(int(n) for a,b,n,s in rows)==3230, "missing annual result")
    values = [(int(a),int(b),int(n),json.loads(s)) for a,b,n,s in rows]
    c.worker_identity(c.read(folder/"annual.json"),c.read(folder/"join.json"),
                      c.digest(folder/"plan.json"),values)
    comparison = compare_witnesses(folder)
    need(comparison["proposals"]==comparison["endpoint_pairs"]==25,
         "pilot produces different data, compare inputs before extrapolating")
    return times


def recalculate(times, workers, margin, ready):
    baseline = c.measurements()
    # The scheduler and layout stay fixed. All three CPU costs are replaced.
    sample = dict(baseline,**times)
    model = c.estimate(sample,workers=workers,margin=margin,ready=ready)
    check = ((40000*times["worker"] + (4_500_000 + 1_000_000 - ready)*times["prepare"]/250
             + 66700*times["join"])*(1+margin/100)/3600)
    need(math.isclose(model["cpu_hours"],check),"cost disagreement")
    return dict(measured_cpu_seconds=times,projection=model)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action",choices=("measure","read","reference"))
    parser.add_argument("folder",type=Path,nargs="?",help="measurement directory")
    parser.add_argument("--kit",type=Path,help="unpacked pilot kit directory for measure")
    parser.add_argument("--workers",type=int,default=128)
    parser.add_argument("--margin",type=float,default=0.)
    parser.add_argument("--ready",type=int,default=200000,
                        help="assumed production inputs, independent of calibration")
    args = parser.parse_args()
    if args.action=="reference":
        if args.folder or args.kit:
            parser.error("reference uses the original timing files")
        folder = c.DATA
        reference = c.measurements()
        times = {key:reference[key] for key in ("worker","prepare","join")}
    elif not args.folder:
        parser.error("supply a measurement directory")
    else:
        folder = args.folder.resolve()
    if args.action=="measure":
        if not args.kit:
            parser.error("--kit is required for measurement")
        measure(args.kit.resolve(),folder)
    if args.action!="reference":
        times = validate(folder)
    info = recalculate(times,args.workers,args.margin,args.ready)
    info.update(time_projection(folder,args.workers,args.margin,args.ready))
    if args.action!="reference":
        info["matching_out_of_25"] = compare_witnesses(folder)
    print(json.dumps(info,indent=2,allow_nan=False))


if __name__=="__main__":
    os.umask(0o077)
    main()
