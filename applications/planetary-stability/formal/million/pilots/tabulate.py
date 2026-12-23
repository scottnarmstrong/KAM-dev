"""Audit the recorded extrema of the direct integration in Lean.

This checks the numeric contents, including the total number of reported
sign changes. It makes no claim that these are true bounds on the flow.
"""
from pathlib import Path
import argparse,sys,os,time,json,tempfile
from pilots import engine, Trials, publish, PROJECT, HERE

def encode(data):
    import numpy as np
    v = np.frombuffer(data,dtype='<u8')
    chars=np.empty((len(v),11),dtype='uint8')
    for j in range(11):chars[:,j]=48+((v>>(60-6*j))&63)
    return chars.tobytes()


def leaf(mod,k,n,c):
    return f'''module
public import Tabulated
public meta import Tabulated
public section
namespace {mod}
open SS9L.Recorded
@[expose] def input : ByteArray := (include_str "s0").toUTF8
@[expose] def rows := read input
private theorem passed : check input {k} {n} {c} = true := by native_decide
theorem valid : Summary rows {k} {n} {c} := correct passed
#print axioms valid
end {mod}
end
'''


def combine(groups):
    if len(groups)==1:
        m,k,n,c=groups[0]
        return m+'.rows',m+'.valid',n,c
    p=len(groups)//2
    a,l,m,c=combine(groups[:p])
    b,r,n,d=combine(groups[p:])
    return f'(stack {a} {b} {m})',f'(Summary.join {l} {r})',m+n,c+d


def master(groups):
    mod='NumericalRecord'
    inputs,proof,n,c=combine(groups)
    imports='\n'.join('public import '+m for m,k,w,s in groups)
    goals=['valid','total','distance','axis']
    audit='\n'.join('#print axioms '+t for t in goals)
    return mod,f'''module
{imports}
public section
namespace {mod}
open SS9L.Recorded SS9.Bands

@[expose] def rows : Table := {inputs}

theorem valid : Summary rows 0 {n} {c} :=
  {proof}

theorem total : changes rows {n} = {c} := valid.total

theorem distance (i k : Nat) (hi : i < {n}) (hk : k < 45) :
    (low k:Rat)^2 < lower (rows i) k * 10^12 ∧ upper (rows i) k * 10^12 < (high k:Rat)^2 :=
  valid.toValid.distance i k hi hk

theorem axis (i k : Nat) (hi : i < {n}) (hk : k < 9) :
    98/100 ≤ lower (rows i) (45+k) ∧ upper (rows i) (45+k) ≤ 102/100 :=
  valid.toValid.axis i k hi hk

{audit}
end {mod}
end
''',[mod+'.'+g for g in goals]


def controls(z,t,sample):
    """Check that the code reads each field and rejects bad bit patterns."""
    from struct import pack,unpack
    values=unpack('<298d',sample)
    count=int(values[1])
    other=pack('<298d',*values)
    z.need(other==sample,'test row')
    with tempfile.TemporaryDirectory() as temp:
        d=Path(temp)
        rows=[sample]
        for j,x in [(0,6399.),(1,.5),(1,count+1.),(2,0.),(76,500.),
                    (2+45,.97),(76+45,1.03),(2+54,-1.e-305),(76+54,1.),
                    (2+63,0.),(2+72,float('-inf')),(76+72,float('nan')),
                    (76+73,1.),(150,-1.),(224,6401.)]:
            rows.append(sample[:8*j]+pack('<d',x)+sample[8*j+8:])
        wires=list(map(encode,rows))
        wires+=[wires[0][:-1],wires[0][:-1]+b'!',b'o'+wires[0][1:]]
        for k,r in enumerate(wires):(d/f's{k}').write_bytes(r)
        # Exact rationals include the least subnormal, signed zero, and the maximum finite word.
        checks=['value 1 == (1:Rat) / (2^1074)', 'value (2^63) == 0',
                'value (2^63+1) == (-1:Rat) / (2^1074)',
                'value (2047*2^52-1) == ((2:Rat)^53-1)*2^971',
                'value 4609434218613702656 == (3:Rat)/2',
                f'! check (include_str "s0").toUTF8 1 1 {count}',
                f'! check (include_str "s0").toUTF8 0 1 {count+1}']
        for k in range(len(wires)):
            checks.append(('! ' if k else '')+f'check (include_str "s{k}").toUTF8 0 1 {count}')
        expr=' &&\n    '.join('('+x+')' for x in checks)
        src=f'''module
import Tabulated
meta import Tabulated
open SS9L.Recorded
example : ({expr}) = true := by native_decide
'''
        log,stats=t.b.compile_module(t.lean,d,'TabulatedTests',src,{},True)
        z.need(not log.strip(),'test diagnostics '+log[:180])
        print('controls',len(checks),stats,flush=True)


class Record(Trials):
    def __init__(self,z,folder,identifier,audit,label='Tabulated'):
        self.z=z
        self.b=z.b
        self.root=folder.resolve()
        self.verify=audit
        self.lean=z.b.toolchain()[0]
        self.start=z.b.usage()
        self.wall=time.monotonic()
        self.arts={}
        self.need=z.need
        rules=HERE/(label+'.lean')
        setup=dict(engine=z.pin.verify(),driver=z.sha(Path(__file__)),rules=z.sha(rules),
                   tools=z.sha(HERE/'pilots.py'),**identifier)
        if not self.root.exists() and not audit:
            self.root.mkdir(parents=True)
            z.b.dump(self.root/'manifest.json',setup)
        z.need(json.loads((self.root/'manifest.json').read_bytes())==setup,
               'test definition or files changed')
        self.base=self.root/'rules'
        prior=z.b.lean_path
        z.b.lean_path=lambda:str(self.base)+os.pathsep+prior()
        src=rules.read_text()
        if not self.base.exists() and not self.verify:
            with publish(self.base) as d:
                log,_=self.b.compile_module(self.lean,d,label,src,{},False)
                self.need(not log.strip(),'unexpected diagnostic '+log[:200])
                (d/'setup.json').unlink()
                self.b.dump(d/'index.json',{p.name:self.z.sha(p) for p in d.iterdir()})
        self.need((self.base/(label+'.lean')).read_text()==src,'different proof source')
        self.need(json.loads((self.base/'index.json').read_bytes())==
            {p.name:self.z.sha(p) for p in self.base.iterdir() if p.name!='index.json'},
            'changed proof rules')

def run(a):
    import importlib.util
    directory=PROJECT/'million/collocation'
    sys.path.insert(0,str(directory))
    spec=importlib.util.spec_from_file_location('direct_review',directory/'review.py')
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    src,_,_,table,events=module.load(a.run)
    z=engine(a.engine)
    z.need(0<a.group<=2000,'bad group size')
    who=dict(rows=len(table),years=src['years'],raw=z.sha(a.run/'extrema.f64'),
             run=z.sha(a.run/'result.json'),group=a.group)
    t=Record(z,a.out,who,a.audit)
    b=t.b
    if a.controls:controls(z,t,table[0].tobytes())
    labels,groups=[],[]
    for k in range(0,len(table),a.group):
        chunk=table[k:k+a.group]
        data=encode(chunk.tobytes())
        mod='RowsAt'+str(k)
        n=len(chunk)
        c=sum(map(int,chunk[:,1]))
        text=leaf(mod,k,n,c)
        record=t.check_module(mod,text,[mod+'.valid'],[mod],True,
                              lambda d:(d/'s0').write_bytes(data))
        z.need((t.root/mod/'s0').read_bytes()==data,'reported binary64 words differ')
        labels.append(mod)
        groups.append((mod,k,n,c))
        if not a.audit:print(k,n,c,record['stats'],flush=True)
    name,source,targets=master(groups)
    n=sum(row[2] for row in groups)
    c=sum(row[3] for row in groups)
    z.need(n*25==src['years'] and c==len(events),'lost data')
    t.check_module(name,source,targets,labels,False,None)
    check=f'''module
import {name}
open SS9L.Recorded
example : Summary {name}.rows 0 {n} {c} := {name}.valid
example : changes {name}.rows {n} = {c} := {name}.total
'''+''.join('#print axioms '+q+'\n' for q in targets)
    with tempfile.TemporaryDirectory() as work:
        log,stats=b.compile_module(t.lean,Path(work),'RecordAudit',check,t.arts,False)
        b.check_log(log,targets,labels)
    result=dict(type='recorded binary64 extrema, without a bound on the error in the trajectory',
                manifest=z.sha(t.root/'manifest.json'),engine=z.pin.verify(),
                sign_changes=c,targets=targets,decision_groups=len(labels),
                modules={m:z.sha(f) for m,f in t.arts.items()},audit=b.digest(log.encode()),**who)
    f=t.root/'summary.json'
    if f.exists() or a.audit:
        z.need(json.loads(f.read_bytes())==result,'changed result')
    else:b.dump(f,result)
    print(dict(years=src['years'],records=n,changes=c,cpu=round(b.usage()-t.start,3),
               wall=round(time.monotonic()-t.wall,3),audit=a.audit),flush=True)


if __name__=='__main__':
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('engine',type=Path)
    p.add_argument('run',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--group',type=int,default=1000)
    p.add_argument('--audit',action='store_true')
    p.add_argument('--controls',action='store_true')
    run(p.parse_args())
