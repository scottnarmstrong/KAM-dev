"""Audit the two distinct inverse limits. Pass --rust to replay the extreme samples."""
import argparse
import hashlib
import lzma
from pathlib import Path
import subprocess
from .common import BASE, DATA, PILOTS, check, c, record
from formal.million.pilots import entries as e


def replay(encoder,node,wire):
    h = node[8:16]
    run = subprocess.run([encoder,"--framed"],input=b"SS9P"+node[8:]+bytes(1)+h,
                         check=True,capture_output=True)
    raw = run.stdout
    check(raw[:16]==b"SS9H"+h+(len(raw)-36).to_bytes(4,"little") and
          raw[-20:]==bytes(4)+h+bytes(8) and raw[16:-20].endswith(wire),"changed Rust proposal")


def audit(encoder=None):
    base = DATA/"survey/recovery"
    m = c.read(base/"entries.json")
    proof = c.read(base/"summary.json")
    points = sorted((p for p in record("trials/manifest")["points"] if p["lo"]>=19200000),
                    key=lambda p:p["lo"])
    check(m["program"]==c.digest(PILOTS/"entries.py") and
          m["coverage"]==proof["coverage"]["numerical"] and m["recovery"]==c.digest(base/"summary.json")
          and m["proposer"]==proof["proposer"] and
          m["frames"]==len(points)==proof["points"]==9400 and
          (m["denominator"],m["entry_limit"],m["row_limit"])==(e.DEN,1<<29,649995000) and
          (m["entries"],m["rows"],len(m["groups"]))==(27410400,507600,74),
          "Rust survey inputs")
    if encoder:
        check(c.digest(encoder)==m["proposer"],"replay requires the surveyed Rust binary")
    for start,g in zip(range(0,len(points),128),m["groups"],strict=True):
        group = points[start:start+128]
        check((g["offset"],g["count"],g["first"],g["last"])==
              (start,len(group),group[0]["lo"],group[-1]["lo"]) and
              g["module"]==proof["modules"][f"MatrixGroup{start}"] and
              0<g["entry"]<e.ENTRY*e.DEN and g["entry"]<=g["row"]<=e.ROW*e.DEN,
              "matrix group maxima")
    state = c.read(base/"positions.json")
    for name,key,tick in [("entry","entry",126208000),("row","total",123327526)]:
        moment = m["largest"][name]
        idx = moment["index"]
        wire = lzma.decompress((base/(name+".txt.xz")).read_bytes())
        check(hashlib.sha256(wire).hexdigest()==moment["witness"] and
              tick==moment["tick"]==points[idx]["lo"] and
              len(state[name])==54,"selected witness")
        # entries.rows reads the second of a pair of matrices.
        first = list(e.rows(wire[e.SIDE:]+wire[:e.SIDE]))
        inverse = list(e.rows(wire))
        data = (b"SS901"+bytes(3)+tick.to_bytes(8,"little")+
                b"".join(v.to_bytes(24,"little",signed=True) for v in state[name])+
                b"".join(v.to_bytes(16,"little",signed=True) for row in first for v in row))
        check(hashlib.sha256(data).hexdigest()==moment["checkpoint"]==points[idx]["sha256"],
              "selected dyadic input")
        if encoder:
            replay(encoder,data,wire)
        row = inverse[moment["row"]]
        values = [max(map(abs,a)) if name=="entry" else sum(map(abs,a)) for a in inverse]
        check(row==moment["words"] and max(map(abs,row))==moment["entry"]==abs(row[moment["column"]])
              and sum(map(abs,row))==moment["total"] and
              max(values)==moment[key]==m["groups"][idx//128][name]==max(g[name] for g in m["groups"]),
              "individual entry versus row sum")
    print("PASS  inverse entry and row sum maxima across 74 recorded groups" +
          (", both extreme Rust proposals reproduced" if encoder else ""))


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rust",type=Path,help="trusted propose executable from the original build")
    cli = parser.parse_args()
    audit(cli.rust.resolve() if cli.rust else None)
