"""Unique closest Neptune-Pluto approach for a chain of full ten-body runs.

Use the same interval polynomial tests as validate/near_jets.py. Infer the
replay scheme per checkpoint, compare to the saved endpoints and all block
summaries, then isolate the minimum with the error budget for the full chain.
"""
import argparse
import json
import math
import os
import subprocess
import tempfile
from pathlib import Path
from fractions import Fraction as R
from chain import ROOT, report, check, sha, HEADERS, check_manifest
from sections import sections, repeat
from measure import near
from near_jets import (get, jets, evaluate, root_candidates, derivative_errors,
                       b, UNIT, up, down, sqrtlo, sqrthi, to_float)
from collect import digests


def plan(paths, rep, pre):
    remaining = set(pre["possible_years"])
    for folder, info in zip(paths, rep["files"], strict=True):
        current, parts = sections(folder)
        for key in ("scheme","through","digest","start"):
            check(current[key] == info[key], "changed replay record")
        for a,c,*_ in parts:
            chosen = sorted(k for k in remaining if a <= k < c)
            if chosen:
                yield folder, info["scheme"], a, c, chosen
                remaining.difference_update(chosen)
    check(not remaining, "uncovered years")


def trace_source(src):
    code = (src / "driver.cpp").read_text()
    step = "bool step(Trial& a,int e) {"
    for old,new in ((step, (ROOT/"tests/trace.inc").read_text()+"\n"+step),
                    ("a.bounds=next;", "a.bounds=next; trace_piece(e);"),
                    ("init(argv[1]);", "trace_init(); init(argv[1]);"),
                    ('std::printf("END ', 'CHECK(!std::fclose(pieces)); std::printf("END ')):
        check(code.count(old)==1, "source guard "+old)
        code = code.replace(old,new)
    return code


def build(scheme,dst):
    src = ROOT / {"SS9":"validate","SS9A":"build/prune"}[scheme]
    work = dst / scheme
    work.mkdir()
    driver = work / "driver.cpp"
    driver.write_text(trace_source(src))
    exe = work / "trace"
    cmd = ["g++","-march=native","-std=c++20","-Wall","-Wextra","-fno-math-errno",
           "-mprefer-vector-width=512","-DSTATE_DEG=66","-DFRAME_DEG=36",
           "-DKEEP_ANNUAL","-O3","-fwrapv","-I",str(src),str(driver),"-o",str(exe)]
    (work / "command.json").write_text(json.dumps(cmd,indent=2)+"\n")
    deps = [src/h for h in HEADERS] + [ROOT/"tests/trace.inc",driver,work/"command.json"]
    digests(deps,work/"inputs.sha256")
    subprocess.run(cmd,check=True)
    check_manifest(work/"inputs.sha256")
    return exe


def extract(parts,dst):
    dst.mkdir(parents=True,exist_ok=False)
    engines = {}
    keep = os.environ.copy()
    try:
        for folder,scheme,a,c,years in parts:
            if scheme not in engines:
                engines[scheme] = build(scheme,dst)
            path = dst / f"pieces-{a}-{c}.bin"
            with tempfile.TemporaryDirectory(dir=dst) as name:
                tmp = Path(name)/"jets"
                os.environ.update(SS9_PIECES=str(tmp.resolve()),SS9_YEARS=",".join(map(str,years)))
                z, = repeat(folder,[a],exe=engines[scheme])
                check((z["start"],z["end"],z["scheme"]) == (a,c,scheme), "replay dates")
                z.update(years=years,sha256=sha(tmp))
                tmp.rename(path)
                path.with_suffix(".json").write_text(json.dumps(z,indent=2)+"\n")
    finally:
        for key in ("SS9_PIECES","SS9_YEARS"):
            if key in keep:
                os.environ[key] = keep[key]
            else:
                os.environ.pop(key,None)


def refine(rep, pre, parts, dst, precision=38):
    check(12<=precision<=42 and pre["years"]==rep["years"] and
          pre["minimum_AU"][0]>0, "preliminary minimum")
    slack = derivative_errors(rep)
    points, pieces, logs = [], [], []
    total = 0
    for folder,scheme,start,stop,years in parts:
        def source_check(path,a,c,log):
            if "scheme" in log:
                check(log["scheme"] == scheme, "wrong executable scheme")
                work = dst / scheme
                check_manifest(work/"inputs.sha256")
                check(sha(work/"trace") == log["executable"], "changed executable")
                src = ROOT / {"SS9":"validate","SS9A":"build/prune"}[scheme]
                check((work/"driver.cpp").read_text()==trace_source(src),"changed trace source")
            else:
                # A verified fixed-degree extraction can be shared across horizons.
                check(scheme=="SS9" and sha(ROOT/"build/trace")==log["executable"],
                      "require original fixed-degree trace")
                check((ROOT/"build/trace.cpp").read_text()==trace_source(ROOT/"validate"),
                      "fixed-degree trace source")
            logs.append(log)
        for l,r,raw in get(folder,start,stop,years,dst,extra_check=source_check):
            total += 1
            keep = [(max(l,a),min(r,z)) for a,z in pre["time_intervals_years"] if l<=z and r>=a]
            if not keep:
                continue
            g = (l,r,jets(raw,32*(r-l)))
            pieces.append(g)
            for a,z in keep:
                for t in (0,rep["years"]):
                    if a<=t<=z:
                        points.append((R(t), R(t), *evaluate(g,t,t,slack)))
                points.extend(root_candidates(g,a,z,slack,b(-precision)))
    check(total>=128*len(pre["possible_years"]) and points, "incomplete minimum search")
    upper = min(s.hi for _,_,s,_,_ in points)
    candidates = [p for p in points if p[2].lo<=upper]
    left = min(p[0] for p in candidates)
    right = max(p[1] for p in candidates)
    # Strict convexity on the entire hull rules out two minimizers.
    covered = left
    curvature = None
    for g in pieces:
        a,z = max(left,g[0]),min(right,g[1])
        if z<=a:
            continue
        check(a==covered, "incomplete convexity test")
        low = evaluate(g,a,z,slack)[2].lo
        curvature = low if curvature is None else min(low,curvature)
        covered = z
    check(covered==right and (left==right or curvature>0), "uniqueness unresolved")
    lower = []
    upper = []
    for a,z,_,ds,_ in candidates:
        g = next(p for p in pieces if p[0]<=a<=z<=p[1])
        m = (a+z)/2
        value = evaluate(g,m,m,slack)[0]
        # The derivative is in scaled time, with 32 units per year.
        lower.append(value.lo-math.ceil(16*(z-a)*max(abs(ds.lo),abs(ds.hi))))
        upper.append(value.hi)
    lo,hi = sqrtlo(R(min(lower),UNIT)),sqrthi(R(min(upper),UNIT))
    check(0<lo<=hi and pre["minimum_AU"][0]<=hi and lo<=pre["minimum_AU"][1],
          "minimum consistency")
    return dict(model=rep["model"],years=rep["years"],rho=rep["rho"],method=rep["method"],
                annual_test=pre,extractions=logs,pieces=total,intersecting=len(pieces),
                relative_coordinate_slacks=[R(x,UNIT) for x in slack],minimum_unique=True,
                interior=left>0 and right<rep["years"],domains_retained=len(candidates),
                distance_min_AU=[down(lo,10**18),up(hi,10**18)],time_years=[left,right],
                time_width_seconds=up((right-left)*31557600,10**12),
                squared_distance_curvature_scaled_lower=R(curvature,UNIT) if curvature else None)


def run(paths,dst,rho,method,production,run,precision):
    report_data,raw,*_ = report(paths,rho=rho,method=method,production=production)
    hashes = {p:sha(p) for p in raw}
    screened = near(paths,report_data)
    parts = list(plan(paths,report_data,screened))
    if run:
        extract(parts,dst)
    result = refine(report_data,screened,parts,dst,precision)
    check(all(sha(p)==s for p,s in hashes.items()),"input changed during analysis")
    return result


if __name__=="__main__":
    os.umask(0o027)
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("paths",type=Path,nargs="+")
    a.add_argument("--dir",required=True,type=Path)
    a.add_argument("--rho",type=R,default=R("1e-27"))
    a.add_argument("--method",choices=("mean","plain","distances","sharp"),default="mean")
    a.add_argument("--production",action="store_true")
    a.add_argument("--extract",action="store_true",help="build and replay the necessary intervals")
    a.add_argument("--precision",type=int,default=38)
    a.add_argument("--exact",action="store_true")
    args = a.parse_args()
    result = run([p.resolve() for p in args.paths],args.dir.resolve(),args.rho,args.method,
                 args.production,args.extract,args.precision)
    print(json.dumps(result if args.exact else to_float(result),indent=2,default=str))
