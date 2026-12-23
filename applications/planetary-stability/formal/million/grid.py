"""Distributed arithmetic proof for either leg of the SS9 calculation.

Dates are integers in 1/128 Julian years. Each worker uses a single Lean
process at a time. Disjoint parts are independent. The final theorem
requires an initial part beginning at 0. A separate local conclusion
uses a new initial value without any claim about preceding history.
"""
from paths import *
import argparse,json,shutil,itertools
import pin


def segment():
    # Keep one set of module globals per plan when combining the two legs.
    c=fresh('cluster')
    c.name=module
    c.LIMIT=LIMIT
    c.check_log=b.check_log
    c.compile_module=b.compile_module
    c.inputs=lambda lean,version,full:dict(signature=pin.verify(full))
    return c


def filename(t):
    return 't'+str(t//STRIDE*250)+'.bin'


def indices(g):
    return range(g.lo//STRIDE,(g.hi-1)//STRIDE+1)


def check_clock(f,t):
    need(f.stat().st_size==16+54*24+16*54*54,'incorrect dimensions '+str(f))
    with f.open('rb') as fd:
        need(fd.read(8)==b'SS901'+bytes(3) and int.from_bytes(fd.read(8),'little')==t,
             'wrong date '+str(f))


def layout(lo,hi,unit,fanout):
    module(lo,hi)
    return segment().Grid(lo,hi,unit,fanout)


def plan(dest,lo,hi,unit,fanout,locations,center=None):
    g=layout(lo,hi,unit,fanout)
    identity=pin.verify()
    targets={i:filename(i*STRIDE) for i in indices(g)}
    if SEAM in (lo,hi):targets['handover']='common.bin'
    def find(k):
        if k=='handover' and center:return center
        date=SEAM if k=='handover' else k*STRIDE
        files=[p/filename(date) for p in locations if (p/filename(date)).is_file()]
        need(files,'missing checkpoint '+filename(date))
        for f in files:check_clock(f,date)
        if k=='handover':
            need(all(middle(f)==middle(files[0]) for f in files),'different centres at handover')
        elif len(files)>1:
            need(all(sha(f)==sha(files[0]) for f in files),
                 'distinct frames in input directories for '+filename(date))
        return files[0]
    origins={k:find(k) for k in targets}
    if 'handover' in targets:middle(origins['handover'])
    dest.parent.mkdir(parents=True,exist_ok=True)
    need(not dest.exists(),'destination exists')
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        tmp=Path(tmp)/'new'
        d=tmp/'checkpoints'
        d.mkdir(parents=True)
        hashes={}
        for k,name in targets.items():
            src=origins[k]
            dst=d/name
            h=sha(src)
            shutil.copyfile(src,dst)
            need(sha(dst)==h,'changed during copy')
            hashes[str(k)]=h
        b.dump(tmp/'plan.json',dict(grid=g.describe(),engine=dict(signature=identity),checkpoints=hashes))
        tmp.rename(dest)
    print(json.dumps(g.describe()),flush=True)


def worker(folder,scratch=None,full=False,trim=True):
    folder=folder.resolve()
    data=json.loads((folder/'plan.json').read_text())
    obj=data['grid']
    g=layout(*(obj[k] for k in ('start','stop','unit','fanout')))
    need(obj==g.describe(),'bad plan dimensions')
    expected={str(k) for k in indices(g)}
    center=None
    d=folder/'checkpoints'
    if SEAM in (g.lo,g.hi):
        f=d/'common.bin'
        need(data['checkpoints']['handover']==sha(f),'handover changed')
        center=middle(f)
        expected.add('handover')
    need(set(data['checkpoints'])==expected,'checkpoint list changed')
    c=segment()
    c.checkpoint=lambda lo:d/filename(lo)
    c.leaf=lambda lo,hi,n:source(lo,hi,n,center=center)
    c.join=lambda names,lo,hi,n:source(lo,hi,n,names,center)
    c.proposals=lambda lo,hi,log,trim:propose(c.checkpoint(lo),lo,hi,log,trim)
    w=c.Work(folder,scratch,full,trim)
    need(w.plan==data,'plan changed during setup')
    w.center=center
    return w


def audit(w):
    g=w.grid
    count=steps=scratch=peak=trimmed=0
    cpu=0.
    for level,size in enumerate(g.levels):
        for i in range(size):
            span=g.part(level,i)
            kids=g.children(level,i)
            if len(kids)==1:continue
            r=w.verify(span,kids)
            stats=r['stats']
            peak=max(peak,stats['worker_peak_KiB'])
            scratch=max(scratch,stats['scratch_bytes'])
            cpu+=stats['cpu']
            count+=1
            if kids:
                for key,val in w.connection(span,kids).items():
                    need(b.digest(val)==r['artifacts'][key],'incorrect outer endpoint')
                n=sum(json.loads((w.path(c)/'record.json').read_text())['steps'] for c in kids)
                need(n==r['steps'],'inconsistent number of steps')
            else:
                steps+=r['steps']
                trimmed+=r['trimmed']
    need(steps==w.verify((g.lo,g.hi))['steps'],'incorrect root')
    report=dict(**g.describe(),steps=steps,records=count,native_decisions=g.levels[0],
                shortened=trimmed,recorded_cpu=round(cpu,4),max_rss_KiB=peak,
                max_scratch_bytes=scratch,plan=w.signature)
    print(json.dumps(report),flush=True)
    return report


def local_source(g,center):
    root=module(g.lo,g.hi)
    need((g.hi-g.lo)%128==0 and g.hi-g.lo<=19200000,'whole local years required, at most 150000')
    years=(g.hi-g.lo)//128
    return f'''module
public import SS9L.SizeResult
public import SS9.Join150
import Mathlib.Tactic.NormNum
import {root}
public section
namespace LocalCertified
open SS9L SS9

@[expose] noncomputable def origin : State 3 := localInitial ({side('left',g.lo,center)})

theorem nearby (x₀ : State 3) (box : ‖x₀ - origin‖ ≤ 1/10^32) :
    Size.Detailed x₀ {years} := by
  have H := {root}.valid.local_start (by decide) x₀ box
  norm_num at H
  exact H

theorem at_origin : Size.Detailed origin {years} := nearby origin (by simp)

#print axioms nearby
#print axioms at_origin
end LocalCertified
end
'''


def assemble(dest,workers,local,scratch=None,verify_only=False):
    first=workers[0].grid
    last=workers[-1].grid
    if local:
        need(len(workers)==1 and first.lo>0,'a single local plan at a positive date is required')
        name='LocalCertified'
        point='LocalCertified.origin'
        thm='at_origin'
        code=local_source(first,workers[0].center)
    else:
        need(first.lo==0 and first.hi<=SEAM,'missing initial leg')
        if len(workers)==2:
            need(first.hi==last.lo==SEAM and workers[0].center==workers[1].center,
                 'legs have no common handover')
        else:need(len(workers)==1,'use one or two consecutive plans')
        name='LongCertified'
        point='initial'
        thm='epoch'
        code=finish(last.lo,last.hi)
    years=(last.hi-first.lo)//TICK
    targets=[name+'.nearby',name+'.'+thm]
    checks=[audit(w) for w in workers]
    leaves=[]
    arts={}
    for w in workers:
        g=w.grid
        label=module(g.lo,g.hi)
        leaves.extend(g.leaves(g.lo,g.hi))
        arts[label]=w.path((g.lo,g.hi))/(label+'.olean')
    lean=workers[0].lean
    files=[name+s for s in ('.lean','.olean','.log')]
    if local:files.append('left.txt')
    identity=dict(plans=[w.signature for w in workers],steps=sum(r['steps'] for r in checks),
                  start=first.lo,stop=last.hi,origin=point,years=years,native_decisions=len(leaves))
    if not verify_only:
        need(not dest.exists(),'final directory exists')
        dest.parent.mkdir(parents=True,exist_ok=True)
        with tempfile.TemporaryDirectory(dir=dest.parent) as stage:
            out=Path(stage)/'proof'
            out.mkdir()
            if local:
                shutil.copyfile(workers[0].path((first.lo,first.hi))/'left.txt',out/'left.txt')
            log,stats=b.compile_module(lean,out,name,code,arts,False)
            b.check_log(log,targets,leaves)
            (out/'setup.json').unlink()
            b.dump(out/'record.json',dict(identity=identity,stats=stats,
                       artifacts={f:sha(out/f) for f in files}))
            out.rename(dest)
    r=json.loads((dest/'record.json').read_text())
    need(r['identity']==identity and (dest/(name+'.lean')).read_text()==code,'changed conclusion')
    need({f:sha(dest/f) for f in files}==r['artifacts'],'changed final files')
    if local:
        need(sha(dest/'left.txt')==sha(workers[0].path((first.lo,first.hi))/'left.txt'),
             'different local initial value')
    b.check_log((dest/(name+'.log')).read_text(),targets,leaves)
    fresh_code=f'''module
import {name}
open SS9 SS9L

example (x : State 3) (box : ‖x - {point}‖ ≤ 1/10^32) :
    Size.Detailed x {years} := {name}.nearby x box

example : Size.Detailed {point} {years} := {name}.{thm}

#print axioms {targets[0]}
#print axioms {targets[1]}
'''
    with tempfile.TemporaryDirectory(dir=scratch) as work:
        log,stats=b.compile_module(lean,Path(work),'LongImport',fresh_code,
                                   {name:dest/(name+'.olean')},False)
        b.check_log(log,targets,leaves)
    report=dict(**identity,theorems=targets,import_stats=stats,axioms=b.digest(log.encode()),
                olean=r['artifacts'][name+'.olean'])
    print(json.dumps(report),flush=True)
    return report


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    modes=parser.add_subparsers(dest='action',required=True)
    for act in ('layout','plan','work','all','audit','conclude','check'):
        p=modes.add_parser(act)
        if act!='layout':p.add_argument('home',type=Path)
        if act in ('plan','layout'):
            p.add_argument('--start',type=int,default=0)
            p.add_argument('--stop',type=int,required=True)
            p.add_argument('--unit',type=int,default=128)
            p.add_argument('--fanout',type=int,default=16)
            if act=='plan':
                p.add_argument('--inputs',type=Path,nargs='+',required=True)
                p.add_argument('--center',type=Path)
        else:
            p.add_argument('--scratch',type=Path)
            if act in ('conclude','check'):
                p.add_argument('--second',type=Path)
                p.add_argument('--out',type=Path,required=True)
                p.add_argument('--local',action='store_true')
            if act in ('work','all'):
                p.add_argument('--full-coefficients',action='store_true')
            if act=='work':
                p.add_argument('--level',type=int,required=True)
                p.add_argument('--first',type=int,required=True)
                p.add_argument('--count',type=int,default=1)
    a=parser.parse_args()
    if a.action=='layout':
        print(json.dumps(layout(a.start,a.stop,a.unit,a.fanout).describe()))
    elif a.action=='plan':
        plan(a.home,a.start,a.stop,a.unit,a.fanout,a.inputs,a.center)
    else:
        w=worker(a.home,a.scratch,a.action!='work',not getattr(a,'full_coefficients',False))
        if a.action=='work':w.run(a.level,a.first,a.count)
        elif a.action in ('all','audit'):
            if a.action=='all':
                for level,count in enumerate(w.grid.levels):w.run(level,0,count)
            audit(w)
        else:
            plans=[w]+([worker(a.second,a.scratch,True)] if a.second else [])
            assemble(a.out,plans,a.local,a.scratch,a.action=='check')


if __name__=='__main__':
    os.umask(0o077)
    main()
