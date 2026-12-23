"""Join the final 25-year slot of stage 4 to a year started at its archived endpoint.

This produces LocalCertified from a nonzero starting date. No proof for
stages 0 to 3, or for the earlier part of stage 4, is assumed or inferred.
"""
from pathlib import Path
import argparse
import shutil
import sys
import tempfile

sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from cost import estimate as c
from cost.generator import node

T = 128
START,END = 249975,250000
require = c.require


def local_proof(kit,out,part,audit):
    b,g = kit.b,kit.g
    label = "LocalCertified"
    proof = out/label
    grid = g.layout(START*T,(END+1)*T,T,16)
    require((part.first,part.last)==(grid.lo,grid.hi) and len(part.leaves)==26,"date range")
    code = g.local_source(grid,None)
    lean = b.toolchain()[0]
    targets = [label+".nearby",label+".at_origin"]
    files = [label+s for s in (".lean",".log",".olean")]+["left.txt"]
    if not audit and not proof.exists():
        with kit.publish(proof) as folder:
            shutil.copyfile(part.folder/"left.txt",folder/"left.txt")
            log,stats = b.compile_module(lean,folder,label,code,{part.name:part.obj},False)
            b.check_log(log,targets,part.leaves)
            (folder/"setup.json").unlink()
            b.dump(folder/"record.json",dict(root=part.describe(),stats=stats,
                   artifacts={f:c.digest(folder/f) for f in files}))
    r = c.read(proof/"record.json")
    require((proof/(label+".lean")).read_text()==code and
            r["root"]==part.describe() and r["artifacts"]=={f:c.digest(proof/f) for f in files}
            and c.digest(part.folder/"left.txt")==r["artifacts"]["left.txt"],"local proof files")
    b.check_log((proof/(label+".log")).read_text(),targets,part.leaves)
    fresh = """module
import LocalCertified
open SS9 SS9L
example (x : State 3) (box : ‖x - LocalCertified.origin‖ ≤ 1/10^32) :
    Size.Detailed x 26 := LocalCertified.nearby x box
example : Size.Detailed LocalCertified.origin 26 := LocalCertified.at_origin
#print axioms LocalCertified.nearby
#print axioms LocalCertified.at_origin
"""
    with tempfile.TemporaryDirectory() as work:
        log,stats = b.compile_module(lean,Path(work),"ReadLocal",fresh,
                                    {label:proof/(label+".olean")},False)
        b.check_log(log,targets,part.leaves)
    return dict(imported=targets,axioms=b.digest(log.encode()),olean=r["artifacts"][label+".olean"])


def run(kit,folder,audit):
    sys.path.insert(0,str(kit/"tools"))
    import compact as k
    from conclusion import combine, Segment
    g = k.g
    require(k.KIT==kit and (k.TICK,k.SPAN,k.LEAVES,k.SAVE,k.WIDTH)==(T,50000,25,250,16)
            and not k.read(k.DATA/"identity.json")["pilot"],"need the production kit")
    engine = g.pin.verify()
    _,later = k.seeds(END)
    f = later[END]
    expected = c.read(c.BASE.parent/"reports/checkpoints-250000.json")["archive"]
    require(c.digest(f)==expected[f"results/to250000/t{END}.bin"],"archived endpoint")
    w = k.worker(4,True)
    spans = [s for s,_ in k.group(w.grid,0,1999)]
    (joined,kids), = k.group(w.grid,1,3124)
    require(spans==[(y*T,(y+1)*T) for y in range(START,END)] and list(kids)==spans[9:],
            "last worker slot and join")
    require(all(k.packed(w.home/"compact",x).is_file() for x in [(0,1999),(1,3124)]),
            "complete stage 4 slots 0/1999 and 1/3124 first")
    extra = folder/"next"
    if not extra.exists() and not audit:
        g.plan(extra,END*T,(END+1)*T,T,16,[f.parent])
    other = g.worker(extra,full=True)
    s = END*T,(END+1)*T
    require((other.grid.lo,other.grid.hi)==s and
            other.plan["checkpoints"]=={str(END//250):c.digest(f)},"next annual input")
    if not audit:
        other.run(0,0,1)
    more = other.verify(s,[])
    bridge = node(kit/"engine/formal/build/million/propose",f,END*T)
    with k.access(w):
        rows = [w.verify(part,[]) for part in spans]
        w.connection(None,spans)
        group = w.verify(joined,kids)
        edges = w.connection(joined,kids)
        require(all(k.b.digest(b)==group["artifacts"][key] for key,b in edges.items())
                and group["steps"]==sum(r["steps"] for r in rows[9:]),"last complete join")
        require(bridge==rows[-1]["artifacts"]["right.txt"]==more["artifacts"]["left.txt"],
                "different encoded checkpoint")
        parts = [Segment(*a,r["steps"],w.path(a),w.grid.leaves(*a),None)
                 for a,r in zip(spans[:9]+[joined],rows[:9]+[group],strict=True)]
        parts.append(Segment(*s,more["steps"],other.path(s),other.grid.leaves(*s),None))
        combined = combine(folder,parts,check=audit)
        check = local_proof(k,folder,combined,audit)
    report = dict(engine=engine,annual=rows,join=group,next_year=more,bridge=bridge,
                  archive=c.digest(f),steps=combined.steps,**check)
    require(g.pin.verify()==engine and combined.steps==sum(r["steps"] for r in rows+[more]),
            "calculation changed")
    for src,key in [(w.home/"plan.json","before.json"),(extra/"plan.json","after.json")]:
        if not audit:
            shutil.copyfile(src,folder/key)
        require(c.digest(src)==c.digest(folder/key),"saved plan")
    record = folder/"verified.json"
    if not audit:
        k.b.dump(record,report)
    require(report==c.read(record),"changed imported result")
    print("PASS  local years 249975 to 250001",combined.steps,check,flush=True)


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("kit",type=Path)
    p.add_argument("out",type=Path)
    p.add_argument("--audit",action="store_true")
    args = p.parse_args()
    base = args.out.resolve()
    if not args.audit:
        base.mkdir(exist_ok=True)
    run(args.kit.resolve(strict=True),base,args.audit)
