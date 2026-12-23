"""Compose adjacent stages and re-import their physical conclusion."""
from dataclasses import dataclass
from kit import *


@dataclass
class Segment:
    first:int
    last:int
    steps:int
    folder:Path
    leaves:list[str]
    center:str|None

    @property
    def name(self):
        return g.module(self.first,self.last)

    @property
    def obj(self):
        return self.folder/(self.name+'.olean')

    def describe(self):
        return dict(first=self.first,last=self.last,steps=self.steps,olean=sha(self.obj))


def segment(w):
    # This includes the actual checking of every record, source, join and list
    # of assumptions, including the frame change when a plan ends at it.
    info=g.audit(w)
    lo,hi=w.grid.lo,w.grid.hi
    return Segment(lo,hi,info['steps'],w.path((lo,hi)),w.grid.leaves(lo,hi),w.center)


def combine(folder,parts,check=False):
    """Produce a single arithmetic path on one side of the change of frame."""
    need(len(parts)>0,'no input paths')
    if len(parts)==1:return parts[0]
    first,last=parts[0],parts[-1]
    lo,hi=first.first,last.last
    for a,z in itertools.pairwise(parts):
        need(a.last==z.first and (a.folder/'right.txt').read_bytes()==(z.folder/'left.txt').read_bytes(),
             'disconnected stage at '+str(a.last))
    centers={x.center for x in parts if x.center is not None}
    need(len(centers)<=1 and (bool(centers)==(g.SEAM in (lo,hi))),'invalid frame change')
    center=next(iter(centers),None)
    label=g.module(lo,hi)
    dest=folder/label
    n=sum(x.steps for x in parts)
    steps=[name for x in parts for name in x.leaves]
    arts={x.name:x.obj for x in parts}
    code=g.source(lo,hi,n,list(arts),center)
    inputs=dict(children=[x.describe() for x in parts],signature=g.pin.verify(False))
    targets=[label+'.valid']
    files=[label+s for s in ('.lean','.olean','.log')]+['left.txt','right.txt']
    ends=[(first.folder/'left.txt','left.txt'),(last.folder/'right.txt','right.txt')]
    if not check and not dest.exists():
        with publish(dest) as out:
            for src,key in ends:shutil.copyfile(src,out/key)
            log,stats=b.compile_module(b.toolchain()[0],out,label,code,arts,False)
            b.check_log(log,targets,steps)
            (out/'setup.json').unlink()
            b.dump(out/'record.json',dict(inputs=inputs,stats=stats,
                                          artifacts={f:sha(out/f) for f in files}))
    r=read(dest/'record.json')
    need(r['inputs']==inputs and r['artifacts']=={f:sha(dest/f) for f in files},'changed group')
    need((dest/(label+'.lean')).read_text()==code and
         all(sha(src)==sha(dest/key) for src,key in ends),'changed group source')
    b.check_log((dest/(label+'.log')).read_text(),targets,steps)
    return Segment(lo,hi,n,dest,steps,center)


def physical(folder,parts,check=False):
    """Only this route can certify motion from the specified initial value."""
    need(parts and parts[0].first==0,'first stage does not start at the epoch')
    before=[x for x in parts if x.last<=g.SEAM]
    after=[x for x in parts if x.first>=g.SEAM]
    need(parts==before+after and before,'stage order or clock')
    need(all(x.last==y.first for x,y in itertools.pairwise(parts)),'nonconsecutive stages')
    stop=parts[-1].last
    need(stop%TICK==0 and 0<stop<=g.LIMIT,'target date')
    year=stop//TICK
    roots=[combine(folder,before,check)]
    if after:
        roots.append(combine(folder,after,check))
        need(roots[0].last==roots[1].first==g.SEAM and
             roots[0].center==roots[1].center and roots[1].center is not None,'frame interface')
    name='LongCertified'
    targets=[name+'.nearby',name+'.epoch']
    code=g.finish(roots[-1].first,stop)
    leaves=[s for x in roots for s in x.leaves]
    objects={x.name:x.obj for x in roots}
    need(len(leaves)==len(set(leaves)),'repeated decision')
    identity=dict(years=year,steps=sum(x.steps for x in roots),engine=g.pin.verify(),
                  native_decisions=len(leaves),roots=[x.describe() for x in roots])
    lean=b.toolchain()[0]
    dest=folder/name
    files=[name+s for s in ('.lean','.olean','.log')]
    if not check and not dest.exists():
        with publish(dest) as out:
            log,stats=b.compile_module(lean,out,name,code,objects,False)
            b.check_log(log,targets,leaves)
            (out/'setup.json').unlink()
            b.dump(out/'record.json',dict(identity=identity,stats=stats,
                                          artifacts={f:sha(out/f) for f in files}))
    r=read(dest/'record.json')
    need(r['identity']==identity and (dest/(name+'.lean')).read_text()==code,'changed conclusion')
    need(r['artifacts']=={f:sha(dest/f) for f in files},'changed final files')
    b.check_log((dest/(name+'.log')).read_text(),targets,leaves)
    # This new process loads the root alone, without the numerical evaluator.
    src=f'''module
import LongCertified
open SS9 SS9L
example : Size.Detailed initial {year} := LongCertified.epoch
example (x : State 3) (box : ‖x - initial‖ ≤ 1/10^32) :
    Size.Detailed x {year} := LongCertified.nearby x box
#print axioms LongCertified.nearby
#print axioms LongCertified.epoch
'''
    with tempfile.TemporaryDirectory() as work:
        log,stats=b.compile_module(lean,Path(work),'ImportLongProof',src,
                                   {name:dest/(name+'.olean')},False)
        b.check_log(log,targets,leaves)
    report=dict(**identity,theorems=targets,import_stats=stats,axioms=b.digest(log.encode()),
                olean=r['artifacts'][name+'.olean'])
    print(json.dumps(report),flush=True)
    return report


def conclude(year,check):
    need(0<year<=HORIZON and year%SPAN==0,'target is a multiple of 50000 years')
    reference=seeds(year)
    parts=[segment(worker(i,True,reference=reference)) for i in range(year//SPAN)]
    need(sum(len(p.leaves) for p in parts)==year,'missing annual decisions')
    return physical(WORK/f'certified{year}',parts,check)
