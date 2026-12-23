"""Cross-check the calculator and plotted extrema against the published records.

With --runs, also rederive each point on the six curves from raw numerical output.
"""
from pathlib import Path
import argparse
import json
import math
import sys

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[1]
sys.path.insert(0,str(BASE))
from cost import calibrate as z
from cost.estimate import read, digest, require

DATA = BASE/"reports"
CLOCKS = [("Original","measurements"),("First repeat","rebuild"),("Clean rebuild","clean")]


def payload():
    source = (HERE/"million.html").read_text()
    marker = '<script id="data" type="application/json">'
    require(source.count(marker)==1,"one embedded record")
    return json.loads(source.split(marker)[1].split("</script>")[0])


def timers():
    result = []
    for label, name in CLOCKS:
        path = BASE/"cost"/name
        m = z.c.measurements() if name=="measurements" else z.validate(path)
        keys = ("worker","prepare","join")
        result.append(dict(label=label,cpu={k:m[k] for k in keys},
                           wall={k:z.elapsed(path/(k+".time")) for k in keys}))
    return result


def identifiers():
    files = [BASE/"cost"/name/(t+".time") for _,name in CLOCKS
             for t in ("worker","prepare","join")]
    files += [z.c.DATA/k for k in ["verified.json","compressed.json","advance.json",
                                   "environment.json"]]
    files += [DATA/f"external-{k}.json" for k in (200000,250000)]
    return {f.relative_to(BASE).as_posix():digest(f) for f in files}


def proof_records():
    result = {}
    for key,f,n in [("early",DATA/"boundary/record.json",275),
                    ("late",BASE/"cost/late/record.json",250)]:
        row = read(f)["identity"]
        require(row["years"]==row["native_decisions"]==n,key+" horizon")
        result[key] = dict(years=row["years"],steps=row["steps"],digest=digest(f))
    s = DATA/"trials/summary.json"
    u = read(s)
    require(not u["connected"] and u["groups"][0]["regular_grid"],"trial scope")
    result["trials"] = dict(count=u["tests"],grid=u["groups"][0]["tests"],digest=digest(s))
    return result


def cheap():
    d = payload()
    original = z.c.measurements()
    u = read(z.c.DATA/"verified.json")
    stages, levels, offsets = z.c.layout()
    plan = dict(ready=original["ready"],annual=original["worker"]/z.c.SLOT,
                join=original["join"],prepare=original["prepare"]/z.c.SAVE,
                packed=original["bytes_slot"],packedJoin=original["bytes_join"],stages=stages,
                levels=[len(offsets)]+levels,span=z.c.STAGE,save=z.c.SAVE,slot=z.c.SLOT,
                minimum=z.c.MINIMUM_KIT_YEARS,
                engine=u["engine"],digests=identifiers())
    require(d["plan"]==plan and d["clocks"]==timers(),"pilot rates or plan")
    require(d["verified"]==read(DATA/"external-250000.json")["years"]==250000 and
            all(d[k]==v for k,v in proof_records().items()),"displayed proof horizons")
    a,b = d["direct"],d["survey"]
    x,y = read(DATA/"observations.json"),read(DATA/"geometry.json")
    cross = read(DATA/"comparison.json")
    cross.pop("components")
    require(d["comparison"]==cross and a["digest"]==x["source"]==cross["source"]
            and b["digest"]==y["result"]==cross["reference"],"numerical sources")
    require(a["start"]==0 and b["start"]==150000 and a["end"]==b["end"]==1000000
            and a["width"]==b["width"]==1000 and not d["calibration"],"date ranges")
    for run,n in [(a,4),(b,2)]:
        k = run["width"]
        require(len(run["points"])*k==run["end"]-run["start"],"number of blocks")
        for i,row in enumerate(run["points"]):
            first = run["start"]+i*k
            require(all(first<=t<=first+k and math.isfinite(v) and type(j) is int
                        for v,j,t in row[:n]),"time or value outside block")
    require(sum(row[4] for row in a["points"])==a["changes"]==x["radial_switches"] and
            b["changes"]==y["order_switches"],"crossing counts")
    for j,key in enumerate(["maximum_reference_over_axis_deviation","margin_AU","min_pair_AU",
                            "np_min_AU"]):
        best = min if j else max
        v = best(row[j][0] for row in a["points"])
        require(math.isclose(v,x[key]*(1 if j else 100),rel_tol=1e-13),key)
    for j,key in enumerate(["inverse","forward"]):
        v,_,t = max((row[j] for row in b["points"]),key=lambda x:x[0])
        entry = y["frame"][key]
        require(v==entry["value"] and t==entry["year"],key+" norm")
    require(len(a["bodies"])==len(x["axis_tests"])==9,"axis rows")
    for row,entry in zip(a["bodies"],x["axis_tests"]):
        require(row[:4]==[entry[k] for k in ["body","reference_AU","minimum_AU","maximum_AU"]]
                and row[4]==x["records"]["eccentricity "+row[0]]["high"],
                "axis row")
    print("PASS  offline calculator rates, file digests, proof horizons and numerical extrema")
    return d


def curves(p,d):
    sys.path[0:0] = [str(BASE/"million/collocation"),str(BASE/"million")]
    for name,pairs in [("direct",(p/"full",p/"full.json")),
                       ("survey",(p/"long",p/"long-geometry.json"))]:
        fresh = (direct if name=="direct" else survey)(*pairs,1000)
        ref = dict(d[name])
        # Each new run records its own timer, command and source hashes.
        # Compare recorded results and extrema independently of these identifiers.
        for item in (fresh,ref):
            del item["digest"]
        require(fresh==ref,name+" series differs")
        print(f"PASS  {len(fresh['points'])} complete {name} blocks including sample dates")


def close(x,y):
    require(math.isclose(float(x),float(y),abs_tol=1e-14,rel_tol=1e-13),"summary mismatch")



def direct(run,summary,bins):
    import numpy as np
    import review
    report=read(summary)
    src,_,_,table,events=review.load(run)
    require(report['source']==digest(run/'result.json') and
         report['diagnostic']==digest(BASE/'million/collocation/review.py') and
         src['years']==report['through'] and src['resets']==0 and
         report['radial_switches']==len(events),'incorrect direct analysis')
    size=bins//25
    n=len(table)//size
    require(n*size==len(table) and size*25==bins,'bad grouping')
    lo,hi,lt,ht=np.split(table[:,2:],4,axis=1)
    lower=lo.reshape(n,size,74).min(axis=1)
    upper=hi.reshape(n,size,74).max(axis=1)
    radii=np.sqrt(lower[:,:45])
    far=np.sqrt(upper[:,:45])
    headroom=np.column_stack((radii-review.FLOOR,review.CAP-far))
    axes=100*np.maximum(upper[:,45:54]-1,1-lower[:,45:54])
    pair=radii[:,9:]
    near=pair.min(axis=1)
    winners=pair.argmin(axis=1)+9
    signs=table[:,1].reshape(n,size).sum(axis=1)
    close(near.min(),report['min_pair_AU'])
    close(headroom.min(),report['margin_AU'])
    close(radii[:,44].min(),report['np_min_AU'])
    close(axes.max(),100*report['maximum_reference_over_axis_deviation'])
    require(int(signs.sum())==len(events),'events not accounted for')
    labels=list(review.LABELS[:45])
    require(labels[int(winners[near.argmin()])]==report['nearest_pair'],'wrong pair')
    points=[]
    for i in range(n):
        k=int(np.argmin(headroom[i]))
        p=int(np.argmax(axes[i]))
        j=int(winners[i])
        # Each plotted value is a block statistic. Preserve the actual time
        # of its winning recorded sample separately for display.
        sl=slice(i*size,(i+1)*size)
        def best(col,large):
            t,x=(ht,hi) if large else (lt,lo)
            f=np.argmax if large else np.argmin
            return float(t[sl,col][f(x[sl,col])]/256)
        high=upper[i,45+p]-1>1-lower[i,45+p]
        points.append([
            [float(axes[i,p]),p,best(45+p,high)],
            [float(headroom[i,k]),k,best(k%45,k>=45)],
            [float(near[i]),j,best(j,False)],
            [float(radii[i,44]),44,best(44,False)],
            int(signs[i])])
    bodies=[]
    for j,item in enumerate(report['axis_tests']):
        name=review.NAMES[j+1]
        require(item['body']==name,'body list')
        ref=review.REFERENCES[j]
        v=lower[:,45+j].min()
        w=upper[:,45+j].max()
        close(item['reference_AU'],ref)
        close(item['minimum_AU'],ref/w)
        close(item['maximum_AU'],ref/v)
        close(report['records']['eccentricity '+name]['high'],math.sqrt(upper[:,54+j].max()))
        bodies.append([name,item['reference_AU'],item['minimum_AU'],item['maximum_AU'],
                       float(np.sqrt(upper[:,54+j].max()))])
    return dict(start=0,end=report['through'],width=bins,digest=report['source'],
                labels=labels,points=points,bodies=bodies,changes=len(events),
                ticks=report['ticks'],energy=report['all_energies_in_test_range'],
                distances=report['all_radii_in_bands'],prograde=report['all_prograde'])


def survey(run,summary,bins):
    import geometry
    import numpy as np
    doc=read(summary)
    (meta,_,_,blocks,_),(_,_,events,_,_)=geometry.audit(run)
    require(doc['result']==digest(run/'result.json') and meta['inverse_stride']==1 and
         meta['frequency']==128 and doc['order_switches']==len(events),'incorrect survey analysis')
    size=bins//25
    n=len(blocks)//size
    require(n*size==len(blocks) and size*25==bins,'bad time grouping')
    points=[]
    for i in range(n):
        chunk=blocks[size*i:size*(i+1)]
        def extreme(k):
            j=int(chunk[:,k].argmax())
            return [float(chunk[j,k]),k,float(chunk[j,k+7]/128)]
        points.append([extreme(2),extreme(1)])
    for k,key in enumerate(['inverse','forward']):
        row=max(points,key=lambda x:x[k][0])[k]
        close(row[0],doc['frame'][key]['value'])
        close(row[2],doc['frame'][key]['year'])
    return dict(start=meta['start'],end=meta['through'],width=bins,digest=doc['result'],
                changes=len(events),ticks=doc['times_examined']-1,points=points)

if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs",type=Path,help="optional output directory of both numerical runs")
    args = parser.parse_args()
    data = cheap()
    if args.runs:
        curves(args.runs,data)
