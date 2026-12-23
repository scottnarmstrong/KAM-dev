"""Cross-check one production slot ending at the last archived checkpoint."""
import json
from .common import BASE, DATA, c, check, record
from cost import blocks, steps

ROOT = DATA/"edge"
T = 128
START,END = 249975,250000


def clock(label,command):
    timer = ROOT/(label+".time")
    seconds = c.cpu_time(timer)
    check(f'Command being timed: "./run {command}"' in timer.read_text()
          and seconds>0,"production command "+label)
    return seconds


def work(label,rows,level,slot):
    cmd = f"work 4 {level} {slot} --compact"
    seconds = clock(label,cmd)
    lines = (ROOT/(label+".txt")).read_text().splitlines()
    y = START if level==0 else END-16
    check(json.loads(lines[0])==dict(stage=4,level=level,slot=slot,begin=y,end=END,
          first=slot*25 if level==0 else slot,count=len(rows)),"production slot dates")
    for value,r in zip(lines[1:-1],rows,strict=True):
        name,n,stats = value.split(maxsplit=2)
        check((name,int(n),json.loads(stats))==(r["name"],r["steps"],r["stats"]),
              "production step or clock")
    check(lines[-1]==f"Saved {len(rows)} records in {record('edge/packs')[label]['bytes']} bytes"
          and seconds>=sum(r["stats"]["cpu"] for r in rows),"production timer")
    return seconds


def audit():
    engine = c.digest(BASE/"cost/clean/engine.json")
    plan,next_plan = [record("edge/"+k) for k in ("before","after")]
    rows = record("edge/verified")
    stages = record("checkpoints-250000")["archive"]
    saves = {str(y//250):stages[f"results/to250000/t{y}.bin"] for y in range(200000,250001,250)}
    last = saves.pop("1000")
    check(rows["engine"]==plan["engine"]["signature"]==next_plan["engine"]["signature"]==engine
          and plan["checkpoints"]==saves and next_plan["checkpoints"]=={"1000":last}
          and rows["archive"]==last and
          (plan["grid"]["start"],plan["grid"]["stop"],plan["grid"]["jobs"])==
          (200000*T,END*T,[50000,3125,196,13,1]) and
          (next_plan["grid"]["start"],next_plan["grid"]["stop"])==(END*T,(END+1)*T),
          "production and one-year plans")
    before = c.digest(ROOT/"before.json")
    leaves,j,next_year = rows["annual"],rows["join"],rows["next_year"]
    blocks.annual(leaves,before,START,25)
    blocks.annual([next_year],c.digest(ROOT/"after.json"),END,1)
    check(j["plan"]==before and j["name"]==blocks.module(END-16,16) and
          j["children"]==[r["name"] for r in leaves[9:]] and
          j["steps"]==sum(r["steps"] for r in leaves[9:]) and
          j["artifacts"]["left.txt"]==leaves[9]["artifacts"]["left.txt"] and
          j["artifacts"]["right.txt"]==leaves[-1]["artifacts"]["right.txt"],
          "stage 4 join")
    serial = c.read(BASE/"cost/generator/trials.json")[0]
    check(serial["result"]==last and
          serial["right"]==j["artifacts"]["right.txt"]==next_year["artifacts"]["left.txt"]==
          rows["bridge"] and sum(r["steps"] for r in leaves)==3200 and
          rows["steps"]==3200+next_year["steps"],"common endpoint")
    group = record("edge/composition")
    parts = leaves[:9]+[j,next_year]
    dates = [*range(START,START+10),END,END+1]
    expected = [dict(first=a*T,last=b*T,steps=r["steps"],olean=r["artifacts"][r["name"]+".olean"])
                for r,a,b in zip(parts,dates[:-1],dates[1:],strict=True)]
    src = group["artifacts"]
    check(group["inputs"]==dict(children=expected,signature=engine) and
          src["left.txt"]==leaves[0]["artifacts"]["left.txt"] and
          src["right.txt"]==next_year["artifacts"]["right.txt"],"26-year composition")
    label = blocks.module(START,26)
    proof = record("edge/proof")
    files = proof["artifacts"]
    body = ROOT/"statement.txt"
    log = ROOT/"assumptions.txt"
    targets = blocks.assumptions(log.read_text(),"LocalCertified",True,START,26)
    check(proof["root"]==dict(first=START*T,last=(END+1)*T,steps=rows["steps"],olean=src[label+".olean"])
          and files["LocalCertified.lean"]==c.digest(body)
          and all(s in body.read_text() for s in ("Size.Detailed x₀ 26","Size.Detailed origin 26",
                  "1/10^32",label)) and files["left.txt"]==src["left.txt"]
          and files["LocalCertified.log"]==rows["axioms"]==c.digest(log)
          and files["LocalCertified.olean"]==rows["olean"] and targets==rows["imported"],
          "local proof and imported assumptions")
    times = dict(worker=work("worker",leaves,0,1999),join=work("join",[j],1,3124),
                 advance=clock("advance","prepare 250250"),
                 reuse=clock("reuse","work 4 0 1999 --compact"),
                 resume=clock("resume","prepare 250250"))
    replay = (ROOT/"reuse.txt").read_text().splitlines()
    advance = (ROOT/"advance.txt").read_text().splitlines()
    fresh = record("edge/next")
    check(replay==[(ROOT/"worker.txt").read_text().splitlines()[0],"Reused slot01999.xz"] and
          (ROOT/"resume.txt").read_text().splitlines()==advance[1:] and
          len(advance)==2 and json.loads(advance[0])==fresh and
          fresh["source"]==last and fresh["generator"]==serial["generator"] and
          (fresh["first"],fresh["through"])==(END,END+250) and
          fresh["log"]==c.digest(ROOT/"run.txt") and fresh["timing"]==c.digest(ROOT/"timing.txt")
          and fresh["steps"]==sum(steps.counts((ROOT/"run.txt").read_bytes(),END,END+250))
          and 0<fresh["cpu"]<=times["advance"] and
          (ROOT/"pending.txt").read_text().strip().endswith("generate missing input with ./run prepare 300000"),
          "generator and restart tests")
    print(f"PASS  production slot took {times['worker']:.2f} CPU-seconds including 225 replay years, "
          "local proof over 26 years")
    return times


if __name__=="__main__":
    print(json.dumps(audit(),indent=2))
