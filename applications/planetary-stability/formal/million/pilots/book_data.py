"""Read the integer block records exactly as written by the two solvers.

This file handles a lossless change of representation. All block words,
including the interval endpoints, enter the Lean reduction. A text round
trip checks our translation against each published integration digest.
"""
from functools import lru_cache
import hashlib
import json
import lzma
from math import isqrt
from pathlib import Path


APP = Path(__file__).resolve().parents[3]
REPORTS = APP/"reports"
SOURCES = REPORTS/"ledger/logs"
FIELDS = (("BLOCK",7),("SQUARE",90),("NODES",54),("TAIL",31))
GRID = 2**48
BIAS = 16*GRID
YEAR = 128
LENGTH = 25
VOLUME = 10000//LENGTH
SPLIT = 150000


def need(test, message):
    if not test:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def pack(series, bits=64, bias=0):
    """The first recorded integer occupies the low bits."""
    need(all(0 <= x+bias < 1<<bits for x in series),"field overflow")
    return sum((x+bias)<<(i*bits) for i,x in enumerate(series))


def unpack(value, width, bits=64, bias=0):
    need(0 <= value < 1<<(width*bits),"packed integer overflow")
    return [((value>>(j*bits)) & ((1<<bits)-1))-bias for j in range(width)]


def band(scale, squares, nodes, powers):
    return [*scale,pack(squares[::2]),pack(squares[1::2]),
            pack(nodes[::2],64,BIAS),pack(nodes[1::2],64,BIAS),pack(powers,10,500)]


def unzip_words(a,b,n,offset):
    return [v for u in zip(unpack(a,n,64,offset),unpack(b,n,64,offset),strict=True) for v in u]


def original(row):
    _,t,u,v,split,b,c,d,lo,hi,n,m,e = row
    raw = ([t,u,v,split,b,c,d],unzip_words(lo,hi,45,0),unzip_words(n,m,27,BIAS),unpack(e,31,10,500))
    return "".join(tag+" "+" ".join(map(str,words))+"\n" for (tag,_),words in zip(FIELDS,raw,strict=True))


@lru_cache(maxsize=4)
def log(name):
    with lzma.open(SOURCES/(name+".txt.xz")) as f:
        return f.read()


def decode(raw,meta,initial):
    first,last = meta["start"],meta["through"]
    head = f"{meta['scheme']} 1 128 66 36 {first*YEAR} {meta['target']*YEAR}\n"
    end = f"END {last*YEAR}\n" if meta["complete"] else ""
    n = (last-first)//LENGTH
    text = raw if end else b"".join(raw.splitlines(keepends=True)[:1+4*n])
    need(digest(text)==meta["digest"],"wrong log or prefix")
    need(initial[0]==first*YEAR and first<last and first+n*LENGTH==last,"log boundary")
    lines = text.decode("ascii").splitlines()
    need(len(lines)==1+4*n+bool(end) and lines[0]+"\n"==head,"header or row count")
    rows = []
    times = [initial]
    for i in range(n):
        fields = []
        for j,(tag,w) in enumerate(FIELDS):
            label,*values = lines[1+4*i+j].split()
            need(label==tag and len(values)==w,"wrong field or number of columns")
            fields.append(list(map(int,values)))
        basic,sq,node,tail = fields
        a,b,count,halves = basic[:4]
        tick,index,split = times[-1]
        need(all(x>=0 for x in basic) and tick==a and b==a+LENGTH*YEAR and
             halves<=count and 2*count==2*(b-a)+halves,"time or step count")
        rows.append([index,a,b,count,halves,*band(basic[4:],sq,node,tail)])
        times.append((b,index+count,split+halves))
    encoded = head+"".join(map(original,rows))+end
    need(text==encoded.encode("ascii"),"round trip failed")
    return rows,times


def blocks(years):
    need(years in (170000,200000,250000),"unsupported date")
    files = read(REPORTS/f"integration-{years}.json")
    names = ["main","to150000","to200000"] + (["to250000"] if years>200000 else [])
    need(files["years"]==years and [x["path"] for x in files["files"]]==
         (names if years!=170000 else names[:2]+["at170000"]), "unrecognized segment")
    rows, times = [], [(0,0,0)]
    for name,item in zip(names,files["files"],strict=True):
        extra,marks = decode(log(name),item,times[-1])
        rows.extend(extra)
        times.extend(marks[1:])
    need(times[-1]==(years*YEAR,files["steps"],files["half_steps"]) and
         len(rows)*LENGTH==years and len(rows)==files["blocks"],"duration or totals")
    return rows,times


def aggregate(rows):
    def column(k):
        return [r[k] for r in rows]

    def bound(k,cmp,n,bits=64):
        fields = (unpack(x,n,bits) for x in column(k))
        return pack([cmp(v) for v in zip(*fields,strict=True)],bits)
    return [*(max(column(k)) for k in (5,6,7)),bound(8,min,45),bound(9,max,45),
            bound(10,min,27),bound(11,max,27),bound(12,max,31,10)]


def ranges(p):
    """Return integer millionths of an AU with the rounding allowance on both sides."""
    lo = [(isqrt((x-1)*10**18//GRID)-1)//1000 for x in unpack(p[3],45)]
    hi = [(isqrt((x+2)*10**18//GRID)+1001)//1000 for x in unpack(p[4],45)]
    need(all((a*1000+1)**2*GRID+10**18<=x*10**18 for a,x in
             zip(lo,unpack(p[3],45),strict=True)),"lower endpoint")
    need(all((b*1000-1)**2*GRID>=(x+2)*10**18 for b,x in
             zip(hi,unpack(p[4],45),strict=True)),"upper endpoint")
    return lo,hi
