"""Reconstruct the exact source texts of 400 groups without a large trajectory file.

Requires the Python standard library only. This is a digest comparison.
To generate the data and call Lean, run the separate yearly.py program.
"""
import hashlib
import json
import sys
import yearly
from yearly_assumptions import BASE, COUNT, ROOT, SIZE, need, groups

sys.path.insert(0,str(BASE))
from checks.anniversaries import verify


def check_sources(leaves):
    years = verify()
    counts = [0,0]
    for year in range(1,COUNT*SIZE+1):
        counts.append(counts[-1]+int(year in years))
    blocks = []
    for i,(name,record) in enumerate(zip(groups(),leaves,strict=True)):
        start = i*SIZE+int(i>0)
        stop = (i+1)*SIZE+1
        text,names = yearly.source(name,start,stop,counts)
        need(record["name"]==name and len(names)==text.count("by native_decide")==SIZE,
             "wrong number of compiled decisions "+name)
        need(hashlib.sha256(text.encode()).hexdigest()==record["files"][name+".lean"],
             "annual Lean source "+name)
        blocks.append((name,stop-start))
    name,source,targets = yearly.master(blocks,counts[-1])
    summary = json.loads((ROOT/"summary.json").read_bytes())
    need(name=="Yearly" and summary["targets"]==targets and source.encode()==
         (ROOT/"statement.txt").read_bytes(),"annual assembly")
    print("PASS  reproduced 400 Lean source digests and the exact annual assembly text")


if __name__=="__main__":
    check_sources(json.loads((ROOT/"default-leaves.json").read_bytes()))
