"""Reproduce local test cases from a finished numerical orbit.

Keep exact survey clocks on disk. A grid checkpoint can seed a contiguous
proof starting at that value. Off-grid events serve only as independent
inputs to the autonomous step predicate. No two such points are joined.
"""
import math
from geometry import audit,LABELS
from survey import *
import struct,itertools

def encode(row):
    t=int(row[0])
    check(row[0]==t and 0<=t<=128000000,'absolute tick')
    def array(a,size,bits):
        return b''.join(round(math.ldexp(x,bits)).to_bytes(size,'little',signed=True) for x in a)
    return (b'SS901'+bytes(3)+struct.pack('<Q',t)+array(row[1:N+1],24,160)+array(row[N+1:],16,96))


def cases(d):
    (meta,grid,knots,blocks,events),(_,critical,sw,lo,hi)=audit(d)
    f=meta['frequency']
    check(f==128 and meta['inverse_stride']==1 and meta['start']>=150000 and
          meta['start']%250==meta['through']%250==0 and meta['through']<=1000000,'expected survey grid')
    stop=f*meta['through']
    items={}
    def add(row,kind,key):
        tick=int(row[0])
        if tick in items:
            existing,labels=items[tick]
            check(np.array_equal(existing,row),'same clock with different frame')
        else:
            labels=[]
            items[tick]=(row,labels)
        labels.append([kind,key])
    for row in knots:add(row,'checkpoint',int(row[0])//128)
    for k,row in enumerate(events):add(row,'window',METRICS[k%len(METRICS)])
    for name,rows in zip(('min','max'),critical,strict=True):
        for label,row in zip(LABELS,rows,strict=True):
            add(row,'global '+name,label)
    check(int(knots[-1,0])==stop,'missing terminal point')
    for t,(row,labels) in sorted(items.items()):
        path=f'events/at{t}.bin' if t%32000 else f'knots/t{t//128}.bin'
        yield dict(tick=t,year=t/128,file=path,labels=labels,terminal=t==stop),encode(row)


def meta_case(rec,raw):
    return dict(**rec,sha256=hashlib.sha256(raw).hexdigest())


def package(d,out,existing=False):
    if not existing:
        out.mkdir(exist_ok=False,parents=True)
        for group in ['knots','events']:(out/group).mkdir()
    rows=[]
    for r,raw in cases(d):
        file=out/r['file']
        if existing:check(file.read_bytes()==raw,'different dyadic seed '+r['file'])
        else:
            with file.open('xb') as f:f.write(raw)
        rows.append(meta_case(r,raw))
    doc=dict(type='independent dyadic initial conditions from numerical survey',survey=sha(d/'result.json'),
             representative_count=len(rows),interval_count=len(rows)-1,rows=rows)
    if existing:
        check(json.loads((out/'cases.json').read_text())==doc,'selection changed')
        check(set(out.rglob('*.bin'))=={out/r['file'] for r in rows},'extra cases')
    else:save(out/'cases.json',doc)
    print({k:v for k,v in doc.items() if k!='rows'})
    return doc


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('survey',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--recheck',action='store_true')
    a=p.parse_args()
    package(a.survey,a.out,a.recheck)

if __name__=='__main__':main()
