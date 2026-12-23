"""Direct rational test of the localized Neptune-Pluto minimum.

Uses the external trajectory, time localization and error bounds as given.
Only fractions and integer comparisons enter the arithmetic. In particular
this calculation has no dependency on the solver's interval library.
"""
from fractions import Fraction as R
import hashlib
import lzma
import math
import struct
from .common import DATA, check, c, record

ROOT = DATA/"external/minimum"
NAME = "pieces-237000-237250"
YEAR = 237190
TICKS = 128
SCALE = 2**160


def times(a,b):
    v = [x*y for x in a for y in b]
    return min(v),max(v)


def dot(a,b):
    pairs = [times(x,y) for x,y in zip(a,b,strict=True)]
    return tuple(map(sum,zip(*pairs)))


def polynomial(seq,span,error):
    a = z = seq[-1]
    for v in reversed(seq[:-1]):
        left,right = times((a,z),span)
        a,z = left+v,right+v
    return R(a,SCALE)-error,R(z,SCALE)+error


def enclose(row,lo,hi,errors):
    """Enclose squared separation and its first two scaled-time derivatives."""
    tick,exponent,*coefs = row
    x = lo*TICKS-tick,hi*TICKS-tick
    check(0<=x[0]<=x[1]<=1 and exponent==2,"position outside piece")
    jets = []
    for order in range(3):
        vec = []
        for j in range(3):
            values = coefs[j::3]
            for _ in range(order):
                # Each polynomial has parameter length 1 and scaled duration 1/4.
                values = [4*n*v for n,v in enumerate(values) if n]
            vec.append(polynomial(values,x,errors[order]))
        jets.append(vec)
    q,v,a = jets
    return (dot(q,q),tuple(2*t for t in dot(q,v)),
            tuple(2*(w+z) for w,z in zip(dot(v,v),dot(q,a))))


def read_polynomials(data,meta):
    """Check all ticks and reconstruct the exact byte stream emitted by the trace."""
    rows = [list(map(int,line.split())) for line in data.splitlines()]
    check(len(rows)==TICKS,"minimizing year")
    raw = hashlib.sha256()
    for i,(t,e,*coef) in enumerate(rows):
        check((t,e,len(coef))==(TICKS*YEAR+i,2,207),"trace order or length")
        raw.update(struct.pack("<QQ",t,e))
        for x in coef:
            raw.update(x.to_bytes(24,"little",signed=True))
    check(raw.hexdigest()==meta["sha256"],"changed polynomial")
    return rows


def extraction(result):
    tag = "external/minimum/"+NAME
    meta = record(tag)
    stamps = record("checkpoints-250000")["archive"]
    p = "results/to250000/"
    check(result["extractions"]==[meta] and meta["type"]=="identical segment" and
          meta["run"]=="to250000" and meta["years"]==[YEAR] and
          [meta[k] for k in ("start","end","blocks","steps")]==[237000,237250,10,32000]
          and meta["left"]==stamps[p+"t237000.bin"] and meta["right"]==stamps[p+"t237250.bin"],
          "source of polynomials")
    digests = {key:value for value,key in
               [s.split("  ",1) for s in (ROOT/"sources.sha256").read_text().splitlines()]}
    loc = "audit/pieces250000/"+NAME
    check(meta["sha256"]==digests[loc+".bin"] and
          c.digest(DATA/(tag+".json"))==digests[loc+".json"] and
          c.digest(DATA.parent/"tests/trace.inc")==digests["tests/trace.inc"], "trace hashes")
    raw = lzma.decompress((DATA/"ledger/logs/to250000.txt.xz").read_bytes())
    logs = raw.splitlines(keepends=True)
    offset = 1+4*((meta["start"]-200000)//25)
    check(int(logs[offset].split()[1])==meta["start"]*TICKS and
          hashlib.sha256(b"".join(logs[offset:offset+40])).hexdigest()==meta["summaries"],
          "ten replayed blocks")
    return read_polynomials(lzma.decompress((ROOT/(NAME+".txt.xz")).read_bytes()),meta)


def tolerances(report):
    """Reconstruct outward rounding of the external component error estimates."""
    pos = R(report["comparison"]["position"])
    acc = 8*pos+R("3e-37")
    vel = R(report["comparison"]["vertex"])+R(8,SCALE)+acc/4
    return [R(math.ceil(2*x*2**88),2**88) for x in (pos,vel,acc)]


def verify(result,rows,report):
    preliminary = result["annual_test"]
    check(preliminary==record("external/exact/report-250000-approach") and
          preliminary["files"]==report["files"] and result["years"]==report["years"]==250000 and
          result["rho"]==report["rho"] and result["method"]==report["method"]=="mean" and
          preliminary["possible_years"]==[YEAR] and result["minimum_unique"] and result["interior"],
          "source localization")
    errors = tolerances(report)
    check(errors==list(map(R,result["relative_coordinate_slacks"])),"outward rounding")
    window, = preliminary["time_intervals_years"]
    start,stop = map(R,window)
    left,right = map(R,result["time_years"])
    check(YEAR<start<left<right<stop<YEAR+1 and
          (right-left)*31557600<=R(result["time_width_seconds"])<R("0.000115"),
          "incorrect time bracket")
    # Prove strict convexity throughout the preliminary window, including every join.
    cursor = start
    lower = []
    for row in rows:
        a,z = max(start,R(row[0],TICKS)),min(stop,R(row[0]+1,TICKS))
        if a<z:
            check(a==cursor,"uncovered time")
            lower.append(enclose(row,a,z,errors)[2][0])
            cursor = z
    check(cursor==stop and lower and min(lower)>0,"convexity of squared distance")
    # No root finder. Test the final published endpoints directly.
    row, = [v for v in rows if v[0]<=TICKS*left<TICKS*right<=v[0]+1]
    check(enclose(row,left,left,errors)[1][1]<0<enclose(row,right,right,errors)[1][0],
          "derivative signs")
    _,slope,curve = enclose(row,left,right,errors)
    check(curve[0]>=R(result["squared_distance_curvature_scaled_lower"])>0,
          "curvature at the minimum")
    a,z = map(R,result["distance_min_AU"])
    mid = (left+right)/2
    low,high = enclose(row,mid,mid,errors)[0]
    # At most 16*(right-left) scaled-time units to the minimum from the midpoint.
    change = 16*(right-left)*max(map(abs,slope))
    check(R("17.25942213226482")<a<=z<R("17.25942213226483") and
          a*a<=low-change<=high<=z*z, "minimum distance bracket")
    return len(lower)


def audit():
    result = record("closest-250000")
    count = verify(result,extraction(result),record("external/exact/report-250000-integration"))
    print(f"PASS  Neptune-Pluto minimum, positive curvature on {count} pieces and opposite endpoint signs")


if __name__=="__main__":
    audit()
