"""Join the stored annual integrations to the radial census from the epoch.

The inputs are the frozen engine in an unpacked kit, a compact proof of
the prefix, and annual observations from the direct integration. Every
annual ODE proof and every observational block is used in the theorem.
"""
from pathlib import Path
import argparse,sys,os,json,tempfile,shutil,re
from pilots import engine,HERE,publish
from census import RULES,raw,supply
from attachment import EXTRA,record
from tabulate import Record


def prepare(z,a):
    # Either import the existing source-matched proofs or build the rules.
    for rule in RULES+EXTRA:
        if not a.rules:
            Record(z,a.out/rule,{},a.audit,rule)
            continue
        d=a.rules[0 if rule in RULES else 1]/('proofs' if rule=='YearTable' else rule)
        man=json.loads((d/'manifest.json').read_bytes())
        setup={k:v for k,v in man.items() if k not in ('driver','rules','tools','engine')}
        Record(z,d,setup,True,rule)
    who=dict(driver_sha=z.sha(Path(__file__)),rules_sha={
        r:z.sha(HERE/(r+'.lean')) for r in RULES+EXTRA},years=a.years,
        source=z.sha(a.direct/'result.json'),year_data=z.sha(a.direct/'annual.f64'),
        archive={f.name:z.sha(f) for f in (a.starter/'pack/level0').glob('*.xz')},
        verified=z.sha(a.starter/'verified.json'))
    return Record(z,a.out/'YearBlock',who,a.audit,'YearBlock')


def block(z,k,n,c,parts):
    mod=f'ObservedFrom{k}To{k+n}'
    names=[z.grid.module(*p) for p in parts]
    imports=''.join('import '+m+'\n' for m in names)
    nodes=[]
    obs=[]
    for i in range(n+1):
        vis='@[expose]' if i in (0,n) else 'private'
        inp=z.grid.side('n'+str(i),128*(k+i),None)
        nodes.append(f'{vis} def x{i} : Node := {inp}')
        obs.append(f'fits (rows {i}) x{i}')
    checks=[f'cached rows {k} {n} {c}']+obs
    expr=' && (\n    '.join(checks)+')'*(len(checks)-1)
    ids=', '.join(['count']+[f'h{i}' for i in range(n+1)])
    ps=[]
    for i,m in enumerate(names):
        p=f'History.one {m}.valid' if i==0 else f'p{i}.last h{i} {m}.valid'
        rest=' h0 h1' if i==0 else f' h{i+1}'
        ps.append(f'  have p{i+1} : History rows {k} {i+1} x0 x{i+1} := {p}{rest}')
    nodes='\n'.join(nodes)
    steps='\n'.join(ps)
    src=f'''module
public import YearBlock
public meta import YearBlock
{imports}
public section
namespace {mod}
open SS9L SS9L.Census
open SS9.Wide (Node)

@[expose] def rows := read {n} (include_str "s0").toUTF8
  (include_str "s1").toUTF8 (include_str "s2").toUTF8
{nodes}
private theorem passed : ({expr}) = true := by native_decide

theorem valid : Block rows {k} {n} {c} x0 x{n} := by
  have E := passed
  simp only [Bool.and_eq_true] at E
  obtain ⟨{ids}⟩ := E
{steps}
  exact ⟨cached_correct count, p{n}⟩

#print axioms valid
end {mod}
end
'''
    return mod,src,names


def compile_block(t,w,parts,rows,k,n,c,arts):
    z=t.z
    mod,src,names=block(z,k,n,c,parts)
    dest=t.root/mod
    endpoints=[(w.path(p)/'left.txt').read_bytes() for p in parts]
    endpoints.append((w.path(parts[-1])/'right.txt').read_bytes())
    lines=raw(rows[k:k+n+1])
    b=t.b
    def audit(log):
        # The new decision has a local name until the block is imported.
        local=b.decide_name(mod)
        t.need(b.SUFFIX in log,'missing evaluation')
        renamed=re.sub(r'(?<![.\w])'+re.escape(b.SUFFIX)+r'(?=,|\])',local,log)
        t.need(renamed!=log,'missing local decision')
        b.check_log(renamed,[mod+'.valid'],names+[mod])
    if not t.verify and not dest.exists():
        with publish(dest) as out,tempfile.TemporaryDirectory() as work:
            d=Path(work)
            for i,buf in enumerate(endpoints):(d/f'n{i}.txt').write_bytes(buf)
            supply(d,lines)
            log,stats=b.compile_module(t.lean,d,mod,src,{m:arts[m] for m in names},True)
            audit(log)
            for ext in ('.lean','.olean','.log'):shutil.copyfile(d/(mod+ext),out/(mod+ext))
            for i,line in enumerate(lines):(out/f's{i}').write_bytes(line)
            b.dump(out/'index.json',{p.name:b.sha(p) for p in out.iterdir()})
            print(mod,n,c,stats,flush=True)
    t.need((dest/(mod+'.lean')).read_text()==src and
           {p.name:b.sha(p) for p in dest.iterdir() if p.name!='index.json'}==
           json.loads((dest/'index.json').read_bytes()) and
           all((dest/f's{i}').read_bytes()==line for i,line in enumerate(lines)),
           'changed block or numerical data')
    audit((dest/(mod+'.log')).read_text())
    arts[mod]=dest/(mod+'.olean')
    return mod,n,c

def finish(blocks):
    def tree(parts):
        if len(parts)==1:
            m,n,c=parts[0]
            return m+'.rows',m+'.valid',n,c
        j=len(parts)//2
        a,p,n,c=tree(parts[:j])
        b,q,m,d=tree(parts[j:])
        return f'(stack {a} {b} {n})',f'(Block.join {p} {q} rfl)',n+m,c+d
    cells,proof,n,c=tree(blocks)
    mod='ObservedOrbit'
    first,last=blocks[0][0]+'.x0',blocks[-1][0]+'.x'+str(blocks[-1][1])
    imports=''.join('import '+m+'\n' for m,l,d in blocks)
    src=f'''module
public import YearBlock
{imports}
public section
noncomputable section
namespace {mod}
open SS9 SS9L.Census
open SS9L.Recorded (stack)

private theorem tested : Block {cells} 0 {n} {c} {first} {last} :=
  {proof}

theorem nearby (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Outcome x₀ {n} {c} := tested.early (by decide) x₀ box

theorem epoch : Outcome initial {n} {c} := nearby initial (by simp)

#print axioms nearby
#print axioms epoch
end {mod}
end
end
'''
    check=f'''module
import {mod}
open SS9 SS9L.Census
example (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Outcome x₀ {n} {c} := {mod}.nearby x₀ box
example : Outcome initial {n} {c} := {mod}.epoch
#print axioms {mod}.nearby
#print axioms {mod}.epoch
'''
    return mod,src,check,[mod+'.nearby',mod+'.epoch']


def run(a):
    import numpy as np
    a.kit=a.kit.resolve()
    sys.path.insert(0,str(a.kit/'tools'))
    import compact
    z=engine(a.kit/'engine')
    w=compact.worker(0,True)
    stamp=json.loads((a.starter/'verified.json').read_bytes())
    y=a.years
    z.need(25<=y<=250 and y%25==0 and stamp['engine']==z.pin.verify() and
           stamp['years']==stamp['native_decisions']==y,'not the requested prefix')
    t=prepare(z,a)
    data=np.fromfile(a.direct/'annual.f64',dtype='<f8',count=(y+1)*55).reshape(y+1,55)
    rows=data[:,[0,*range(22,28),*range(49,55)]]
    z.need(np.array_equal(rows[:,0],np.arange(y+1)*256),'dates')
    q=((rows[:,1:4]**2).sum(axis=1)>(rows[:,4:7]**2).sum(axis=1))
    with compact.access(w,a.starter/'pack'):
        years=[w.grid.part(0,k) for k in range(y)]
        verified=[w.verify(s,[]) for s in years]
        w.connection(None,years)
        steps=sum(r['steps'] for r in verified)
        z.need(steps==stamp['steps'],'number of proved steps')
        arts={r['name']:w.path(s)/(r['name']+'.olean') for r,s in zip(verified,years,strict=True)}
        blocks=[]
        for k in range(0,y,25):
            c=int((q[k:k+25]!=q[k+1:k+26]).sum())
            blocks.append(compile_block(t,w,years[k:k+25],rows,k,25,c,arts))
        mod,src,check,targets=finish(blocks)
        info=record(t,arts,list(arts),mod,src,check,targets)
        result=dict(type='ten-body solution from the epoch and all transverse radial crossings',
                    **info,manifest=z.sha(t.root/'manifest.json'),engine=z.pin.verify(),
                    years=y,steps=steps,crossings=sum(c for _,_,c in blocks),
                    annual_decisions=y,observation_decisions=len(blocks),targets=targets,
                    modules={m:z.sha(f) for m,f in arts.items()})
        out=a.out/'summary.json'
        if a.audit or out.exists():z.need(result==json.loads(out.read_bytes()),'changed result')
        else:z.b.dump(out,result)
    print('Checked physical orbit',y,steps,result['crossings'],targets,len(arts),'native decisions')


if __name__=='__main__':
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('kit',type=Path,help='an unpacked kit with plan 0')
    p.add_argument('starter',type=Path,help='verified.json and pack folder')
    p.add_argument('direct',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--years',type=int,required=True)
    p.add_argument('--rules',type=Path,nargs=2,help='folders from census.py and attachment.py')
    p.add_argument('--audit',action='store_true')
    run(p.parse_args())
