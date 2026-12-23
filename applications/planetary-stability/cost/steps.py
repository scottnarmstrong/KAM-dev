"""Audit the 25-year step counts and the sensitivity of the proof term only."""
from collections import Counter
import hashlib
import json
import lzma

if __package__:
    from . import estimate as c
else:
    import estimate as c

REPORTS = c.BASE.parent/"reports"


def counts(raw,a,b):
    lines = raw.splitlines()
    c.require((b-a)%25==0 and len(lines)==2+(b-a)//25*4 and
              lines[-1]==f"END {128*b}".encode(),"25-year log length")
    result = []
    for y,line in zip(range(a,b,25),lines[1:-1:4],strict=True):
        tag,i,j,n,h,*rest = line.split()
        c.require(tag==b"BLOCK" and len(rest)==3 and (int(i),int(j))==(128*y,128*(y+25))
                  and 0<=int(h)<=6400 and 2*int(n)==6400+int(h),"tick and half-step totals")
        result.append(int(n))
    return result


def annual(rows,a):
    c.require(len(rows)%25==0 and all(r["name"]==f"LongFrom{y*128}To{(y+1)*128}" for
              y,r in enumerate(rows,a)),"Lean dates")
    return [sum(r["steps"] for r in rows[i:i+25]) for i in range(0,len(rows),25)]


def compare():
    """Obtain the distribution from the raw external logs. No timing is inferred by Lean."""
    meta = c.read(REPORTS/"integration-250000.json")
    blocks,files = [],[]
    for section in meta["files"]:
        a,b = section["start"],section["through"]
        path = REPORTS/"ledger/logs"/(section["path"]+".txt.xz")
        raw = lzma.decompress(path.read_bytes())
        c.require(hashlib.sha256(raw).hexdigest()==section["digest"] and
                  a==len(blocks)*25 and section["complete"],"external archive identity")
        group = counts(raw,a,b)
        files.append(dict(first=a,last=b,slots=len(group),steps=sum(group),
                          minimum=min(group),maximum=max(group)))
        blocks.extend(group)
    c.require(len(blocks)==10000 and sum(blocks)==32163699,"external count")
    pilot = annual(c.read(c.DATA/"annual.json"),0)
    front = c.read(c.BASE/"early/annual.json")+c.read(REPORTS/"boundary/annual.json")
    c.require(annual(front,0)==blocks[:11] and pilot==blocks[:1],"275 years of matching counts")
    edge = annual(c.read(REPORTS/"edge/verified.json")["annual"],249975)
    c.require(edge==blocks[-1:]==[3200],"last worker covered by external records")
    late = counts((c.BASE/"generator/999750-run.txt").read_bytes(),999750,1000000)
    c.require(annual(c.read(c.BASE/"late/annual.json"),999750)==late,
              "last 250 local years of matching counts")

    n, = pilot
    budget = c.estimate(c.measurements())
    hours = budget["cpu_by_component"]["prove"]
    jobs = budget["stages"]*budget["slots_per_stage"]
    excess = sum(blocks)-n*len(blocks)
    # Price only the observed prefix using its own counts. Keep all other years at n.
    adjusted = budget["cpu_hours"]+hours*excess/(n*jobs)
    return dict(pilot=n,external_files=files,
                external_histogram={str(j):k for j,k in sorted(Counter(blocks).items())},
                average=sum(blocks)/len(blocks),above=sum(v>n for v in blocks),
                maximum_at=[25*i for i,v in enumerate(blocks) if v==max(blocks)],
                lean_epoch=blocks[:11],lean_stage_four_end=edge,lean_independent=late,
                prefix_excess_steps=excess,original_hours=budget["cpu_hours"],
                proportional_first_250000_hours=adjusted,
                uniform_one_percent_change_hours=hours/100)


if __name__=="__main__":
    print(json.dumps(compare(),indent=2))
