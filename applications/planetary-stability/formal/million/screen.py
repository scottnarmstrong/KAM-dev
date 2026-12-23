"""Exercise the compiled pointwise predicates on disjoint sample intervals.

A positive result checks only the intervals in the list. This program emits
no claim about the intervening times. Contiguous proofs use grid.py instead.
"""
from paths import *
import argparse,hashlib,json,time,re

def data_row(file,ticks,trim):
    with tempfile.TemporaryDirectory() as work:
        d=Path(work)
        h=sha(file)
        with file.open('rb') as f:raw=f.read(16)
        lo=int.from_bytes(raw[8:],'little',signed=False)
        need(raw[:8]==b'SS901'+bytes(3) and 0<=lo<lo+ticks<=LIMIT,'invalid checkpoint date')
        seed,clock=file,lo
        if lo%STRIDE:
            # The C++ replay expects a checkpoint on a 250-year boundary.
            # Sample.richer uses relative time in an autonomous ODE. Relabel
            # only this disposable input, preserving the real event time.
            need(file.name==f'at{lo}.bin' and lo>SEAM,'unaligned archive checkpoint')
            seed,clock=d/'local.bin',lo//STRIDE*STRIDE
            seed.write_bytes(raw[:8]+clock.to_bytes(8,'little')+file.read_bytes()[16:])
        with propose(seed,clock,clock+ticks,d/'report',trim) as stream:
            v,w,n=stream.take(clock+ticks,d/'input')
        need(h==sha(file),'checkpoint changed')
        val=(d/'input').read_bytes()
        meta=dict(file=file.name,sha256=h,lo=lo,duration=ticks,count=n,
                  hint=hashlib.sha256(val).hexdigest(),trim=trim)
        if lo!=clock:meta['local_clock']=clock
        return meta,val


def frame(p,year):
    need(p is not None, "pass a checkpoint directory with --source")
    f=Path(p)
    file=f/f't{year}.bin'
    need(file.is_file(),'missing '+str(file))
    return file


def code(mod,records):
    inputs=',\n  '.join(f'({a["count"]},{a["duration"]},include_str "p{i}.txt")'
                         for i,a in enumerate(records))
    return f'''module
public import SS9L.Samples
public meta import SS9L.Samples
public section
namespace {mod}

private def cases : List (Nat × Nat × String) := [
  {inputs}]

private theorem passed : cases.all (fun r ↦ SS9L.Sample.richer r.1 r.2.1 r.2.2.toUTF8) = true := by
  native_decide

#print axioms passed
end {mod}
end
'''


def verify(lean,items,path):
    path.mkdir(exist_ok=True,parents=True)
    records=[a for a,_ in items]
    mod='Screen'+hashlib.sha256(json.dumps(records,sort_keys=True).encode()).hexdigest()[:16]
    with tempfile.TemporaryDirectory(dir=path) as work:
        d=Path(work)
        for i,(_,s) in enumerate(items):(d/f'p{i}.txt').write_bytes(s)
        src=code(mod,records)
        try:
            log,stats=b.compile_module(lean,d,mod,src,{},True)
        except ValueError as e:
            s=(d/(mod+'.log')).read_text()
            if 'evaluated to false' in s or 'evaluates to false' in s or 'is false' in s:
                return False
            raise
        need('warning' not in log and 'error' not in log and 'sorryAx' not in log,'unexpected output')
        m=re.fullmatch(r"'(?:[\w.]+\.)?passed' depends on axioms:\s*\[([^\]]*)\]\s*",log)
        need(m and sorted(map(str.strip,m[1].split(',')))==sorted([*b.STANDARD,b.SUFFIX]),log[:500])
        (path/(mod+'.lean')).write_text(src)
        (path/(mod+'.log')).write_text(log)
        b.dump(path/(mod+'.json'),dict(samples=records,stats=stats,log=sha(path/(mod+'.log')),
                                      source=sha(path/(mod+'.lean'))))
        print(mod,len(records),'windows',sum(r['count'] for r in records),'steps',stats,flush=True)
    return True


def test(lean,items,path,full_by_file):
    if verify(lean,items,path):return [],[]
    if len(items)>1:
        a,b1=test(lean,items[:len(items)//2],path,full_by_file)
        c,d=test(lean,items[len(items)//2:],path,full_by_file)
        return a+c,b1+d
    row,_=items[0]
    print('Rejected',row['file'],row['lo'],row['trim'],flush=True)
    if row['trim']:
        proposal=data_row(full_by_file[row['sha256']],row['duration'],False)
        if verify(lean,[proposal],path):return [row],[]
    failure=path/('failed-'+row['sha256'][:16])
    failure.mkdir(exist_ok=False)
    metadata,v=data_row(full_by_file[row['sha256']],row['duration'],False)
    (failure/'proposal.txt').write_bytes(v)
    b.dump(failure/'rejected.json',metadata)
    return [],[metadata]


def run(files,out,ticks,group,trim):
    start=b.usage()
    lean,version=b.toolchain()
    out.mkdir(exist_ok=False,parents=True)
    need(files and 1<=ticks<=128 and 1<=group and group*ticks<=128,'batch size')
    total=0;retry=[];fail=[];initial=[]
    for i in range(0,len(files),group):
        current=files[i:i+group]
        z=[data_row(x,ticks,trim) for x in current]
        initial.extend(m for m,_ in z)
        total+=sum(m['count'] for m,_ in z)
        repeated,denied=test(lean,z,out,{m['sha256']:x for (m,_),x in zip(z,current,strict=True)})
        retry.extend(repeated);fail.extend(denied)
    values=dict(type='separate native decisions, no implication across omitted intervals',
                windows=len(files),ticks=ticks*len(files),steps=total,failed=fail,recovered=retry,
                cpu=round(b.usage()-start,3),version=version,library=sha(b.LIB),
                adaptive=sha(OUT/'adaptive/emit'),fixed=sha(OUT/'fixed/emit'),rust=sha(OUT/'propose'))
    b.dump(out/'inputs.json',initial)
    b.dump(out/'result.json',values)
    print({k:v if not isinstance(v,list) else len(v) for k,v in values.items() if k not in
           ['type','version','library','adaptive','fixed','rust']},flush=True)
    need(not fail,'one or more failing windows')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('out',type=Path)
    p.add_argument('--start',type=int,default=0,help='first year')
    p.add_argument('--end',type=int,default=170000,help='last sampled starting year')
    p.add_argument('--source',type=Path)
    p.add_argument('--group',type=int,default=64)
    p.add_argument('--ticks',type=int,default=1)
    p.add_argument('--full',action='store_true')
    a=p.parse_args()
    need(a.start%250==0 and a.end%250==0,'use whole checkpoint years')
    files=[frame(a.source,y) for y in range(a.start,a.end+1,250)]
    run(files,a.out,a.ticks,a.group,not a.full)
