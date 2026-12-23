"""Separate the inverse entry limit in Rust from Lean's row sum test.

Read only the 9,400 saved survey witnesses produced by recovery.py. All
comparisons here use the signed entries scaled by 2^96. This is a diagnostic
on those inputs, not an enclosure of matrices at intervening dates.
"""
import argparse
import base64
import hashlib
import json
from pathlib import Path

N = 54
DEN = 1<<96
WIDTH = 1162
SIDE = N*WIDTH
ENTRY = 1<<29
ROW = 649995000
DIGITS = bytes.maketrans(bytes(range(48,112)),
    b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/")


def require(ok,msg):
    if not ok:
        raise ValueError(msg)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def rows(data):
    require(len(data)==2*SIDE,"matrix length")
    for start in range(SIDE,2*SIDE,WIDTH):
        require(data[start:start+2]==bytes((51,88)),"row length or sign")
        reverse = base64.b64decode(data[start+2:start+WIDTH].translate(DIGITS),validate=True)
        require(len(reverse)==870 and reverse[:6]==bytes(6),"carry beyond 54 words")
        raw = reverse[6:][::-1]
        yield [int.from_bytes(raw[i:i+16],"little")-(1<<127) for i in range(0,len(raw),16)]


def values(cases,proofs):
    summary = read(proofs/"summary.json")
    table = read(cases/"cases.json")
    points = sorted(table["rows"],key=lambda r:r["tick"])
    folder = proofs/"Recovery"
    settings = summary["coverage"]["numerical"]
    require(settings==dict(cases=sha(cases/"cases.json"),survey=table["survey"]) and
            len(points)==summary["points"]==9400 and summary["groupsize"]==128 and
            [points[i]["tick"] for i in (0,-1)]==[19200000,128000000] and
            len({p["tick"] for p in points})==len(points), "input grid")
    groups = []
    top = {}
    peaks = {"entry":-1,"row":-1}
    for lo in range(0,len(points),128):
        label = f"MatrixGroup{lo}"
        root = folder/label
        meta = read(root/"module.json")
        identity = summary["modules"][label]
        require(identity==meta["files"][label+".olean"],"different compiled group")
        block = points[lo:lo+128]
        score = dict(offset=lo,count=len(block),first=block[0]["tick"],last=block[-1]["tick"],
                     module=identity,entry=0,row=0)
        files = hashlib.sha256()
        for i,p in enumerate(block):
            raw = (root/f"s{i}").read_bytes()
            files.update(raw)
            for r,seq in enumerate(rows(raw)):
                mag = list(map(abs,seq))
                single,total = max(mag),sum(mag)
                require(single<ENTRY*DEN and total<=ROW*DEN,"inverse limits")
                for name,x in (("entry",single),("row",total)):
                    if x>score[name]:
                        score[name] = x
                    if x>peaks[name]:
                        peaks[name] = x
                        top[name] = dict(tick=p["tick"],index=lo+i,checkpoint=p["sha256"],
                                         witness=hashlib.sha256(raw).hexdigest(),
                                         row=r,column=mag.index(single),words=seq,
                                         entry=single,total=total)
        score["witnesses"] = files.hexdigest()
        groups.append(score)
        if len(groups)%10==0:
            print("groups",len(groups),flush=True)
    return dict(frames=len(points),denominator=DEN,entry_limit=ENTRY,row_limit=ROW,
                rows=N*len(points),entries=N*N*len(points),coverage=settings,
                recovery=sha(proofs/"summary.json"),program=sha(Path(__file__)),
                proposer=summary["proposer"],groups=groups,largest=top)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases",type=Path)
    parser.add_argument("proofs",type=Path)
    parser.add_argument("output",type=Path)
    opts = parser.parse_args()
    out = values(opts.cases,opts.proofs)
    with opts.output.open("x") as f:
        json.dump(out,f,indent=2,sort_keys=True)
        f.write("\n")
    for key in ["entry","row"]:
        r = out["largest"][key]
        print(key,r["tick"]/128,r["row"],r["column"],r["entry"]/DEN,r["total"]/DEN)
