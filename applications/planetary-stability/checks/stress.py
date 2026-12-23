"""Audit stored scientific checks without invoking the computational engines."""
import argparse
import hashlib
import json
import lzma
from pathlib import Path
from formal.million.pilots import extended, entries
from .common import (BASE, DATA, PILOTS, assumptions, audit_names, c, check, compilation,
                     decision, record)

BASELINE = DATA/"survey/stress"
DEN = 1<<96


def digest(b):
    return hashlib.sha256(b).hexdigest()


def conditions(s):
    """The integer inequalities of testRow, with no floating-point tolerance."""
    p,q,r,t = s["inverse"]
    a,b,d,e,f = s["defect"]
    check(min(s["G"],s["H"],p,q,r,t,a,b,d,e,f)>=0, "negative norm")
    return {"G":5*s["G"]<=4*DEN, "H":1000*s["H"]<=DEN, "P":p<=470000000*DEN,
            "Q":q<=2000000*DEN, "R":r<=75000000*DEN, "S":t<=1000000*DEN,
            "small":1000*max(a,b,d,e)<=DEN**2, "quartic":25*f<=2*DEN**2}


def positive():
    labels = [f"PairBatch{i}" for i in range(0,401,32)]
    engines = {c.digest(BASE/"cost/rebuild/engine.json")}
    a,m = compilation("survey/stress/frames","SharedFrames",["valid","each","estimates"],labels,engines)
    b,n = compilation("survey/stress/inverse","SuitableInverse",["at_pair","at_sample"],labels,
                      engines,["SharedFrames"])
    pairs = record("survey/grid/manifest")["points"]
    samples = record("survey/stress/frames/estimates")
    packed = json.dumps(samples,sort_keys=True).encode()
    check(a["evidence"]==hashlib.sha256(packed).hexdigest() and
          (m["start"],m["through"],m["calendar"],m["rows"],m["group"])==(150000,250000,250,401,32)
          and [r["year"] for r in samples]==list(range(150000,250001,250)) and
          m["integer_report"]==c.digest(DATA/"overlap-250000.json") and
          m["extension"]==c.digest(DATA/"checkpoints-250000.json") and
          m["interface_report"]==c.digest(DATA/"prefix-170000.json") and
          m["integer"]==({r["file"]:r["sha256"] for r in pairs} |
          {k.rsplit("/",1)[1]:v for k,v in record("checkpoints-250000")["archive"].items()}) and
          a["decision_groups"]==13 and a["cases"]==len(samples)==b["frames"]==401,
          "matrix inputs")
    files = extended.sources()
    check(m["generator"]==digest(files["frames.py"].encode()) and
          m["rules"]==digest(files["Sensitivity.lean"].encode()) and
          n["method"]==digest(files["inverse.py"].encode()) and
          n["rules"]==c.digest(PILOTS/"Inverse.lean") and
          n["pairs"]==c.digest(DATA/"survey/stress/frames/summary.json") and
          all(b["modules"][f]==d for f,d in a["modules"].items()) and
          b["factor"]==375 and b["radius"]=="1/10^10","matrix inverse result")
    generics = ["SS9L.Inverses."+x for x in ["approximate","available","nearby"]]
    check(b["generic"]==generics, "inverse lemmas")
    assumptions("survey/stress/inverse/generic.txt",generics,"",0,0)
    check(all(all(conditions(row["upper_estimates"]).values()) for row in samples),
          "375-fold test")
    old = record("survey/frames/estimates")
    tail = c.read(BASELINE/"tail.json")
    check([x["year"] for x in tail]==list(range(200250,250001,250)) and
          [r["input"] for r in samples[:201]]==[r["input"] for r in old],
          "201 common matrix pairs")
    bad = {k:[] for k in conditions(old[0]["upper_estimates"])}
    for low,high in zip(samples,old+tail,strict=True):
        x,y = low["upper_estimates"],high["upper_estimates"]
        check(x["F"]==y["F"] and x["G"]==y["G"] and 8*x["H"]==3*y["H"] and
              x["inverse"][0]==y["inverse"][0] and x["defect"][0]==y["defect"][0],
              "different matrices in stress tests")
        for key,ok in conditions(y).items():
            if not ok:
                bad[key].append(high["year"])
    check({key:(dates[0],len(dates)) for key,dates in bad.items() if dates}==
          {"R":(202000,192),"quartic":(200250,179)},"1,000-fold stress report")
    return samples,tail



def original_and_scaled(wire,scale=1000):
    full = entries.rows(wire[entries.SIDE:]+wire[:entries.SIDE])
    base = list(entries.rows(wire))
    change = [[scale*(a-g) for a,g in zip(u,v,strict=True)]
              for u,v in zip(full,base,strict=True)]
    return base,change


def counterexample(wire,r):
    g,d = original_and_scaled(wire)
    x = r["x"]
    check(len(x)==54 and all(type(v) is int for v in x),"integer vector")
    products = [sum(v*(a+b) for v,a,b in zip(x,p,q,strict=True))
                for p,q in zip(g,d,strict=True)]
    cap = 1000000001
    check(max(map(abs,products))==r["max_abs"]<=DEN*cap and
          abs(x[4])>600000000*cap,"refutation of 1,000-fold inverse estimate")
    return abs(x[4])*DEN/r["max_abs"]


def refutations(samples,tail):
    d = c.read(BASELINE/"examples.json")
    wires = {}
    for y in (200250,247000,250000,"cubic"):
        name = f"{y}.txt.xz"
        wires[y] = lzma.decompress((BASELINE/name).read_bytes())
        check(d["encoding"][name]==digest(wires[y]) and
              (y=="cubic" or digest(wires[y])==samples[(y-150000)//250]["input"]),
              "encoded pair and extra witness")
    # Multiply the highest coefficient by 1000*(A-G) exactly at the first rejection.
    _,diff = original_and_scaled(wires[200250])
    coeff = list(entries.rows(wires["cubic"]*2))
    cols = list(zip(*diff,strict=True))
    defect = max(sum(abs(sum(a*b for a,b in zip(u,v))) for v in cols) for u in coeff)
    check(defect==tail[0]["upper_estimates"]["defect"][4] and 25*defect>2*DEN**2,
          "first quartic defect")
    x = d["examples"]
    check([r["year"] for r in x]==[247000,250000],"counterexample dates")
    ratios = [counterexample(wires[r["year"]],r) for r in x]
    check([int(t/10**6) for t in ratios]==[614,828],"inverse bound lower estimates")

    folder = BASELINE/"negative"
    meta,orig = (c.read(folder/(k+".json")) for k in ("manifest","original"))
    for source,file in ((meta,"FrameExample.lean"),(orig,"Sensitivity.lean")):
        check(source["rules"]==c.digest(PILOTS/file) and source["driver"]==c.digest(PILOTS/"tabulate.py")
              and source["tools"]==c.digest(PILOTS/"pilots.py") and
              source["engine"]==c.digest(BASE/"cost/rebuild/engine.json"),"negative test programs")
    files = c.read(folder/"module.json")["files"]
    statement = (folder/"statement.txt").read_text()
    check(meta["original"]==c.digest(folder/"original.json") and
          meta["method"]==c.digest(PILOTS/"counterexample.py") and
          meta["examples"]==c.digest(BASELINE/"examples.json") and
          files["FrameExamples.lean"]==c.digest(folder/"statement.txt") and
          files["FrameExamples.log"]==c.digest(folder/"assumptions.txt") and
          all("#["+",".join(map(str,r["x"]))+"]" in statement for r in x),
          "negative test witnesses")
    goals = ["FrameExamples.at247000","FrameExamples.at250000"]
    audit_names((folder/"assumptions.txt").read_text(),goals,["passed._native.native_decide.ax_1_1"])
    audit_names((folder/"import.txt").read_text(),goals,[decision("FrameExamples")])


def repeat(directory,samples,tail):
    """Optional NumPy replay using the retained pairs of the 375-fold test."""
    import sys
    sys.path.insert(0,str(PILOTS))
    import frames
    import numpy as np
    for i,r in enumerate(tail,201):
        wire = (directory/f"PairBatch{i-i%32}"/f"s{i%32}").read_bytes()
        check(digest(wire)==samples[i]["input"],"replay pair")
        g,d = original_and_scaled(wire,1)
        g,d = np.asarray(g,dtype=object),np.asarray(d,dtype=object)
        _,result = frames.propose(g+d,g)
        check(result==r["upper_estimates"],"changed cubic estimates")


def audit(replay=None):
    samples,tail = positive()
    refutations(samples,tail)
    if replay:
        repeat(replay,samples,tail)
    print("PASS  375-fold bounds for 401 pairs and two counterexamples at 1,000-fold")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay",type=Path,help="375-fold frame output, costs about a CPU-minute")
    audit(parser.parse_args().replay)
