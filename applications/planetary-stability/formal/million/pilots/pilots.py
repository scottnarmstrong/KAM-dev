"""Closed local orbit proofs for independent cases of the ten-body test.

Every proposal has the ordinary positional, variational and frame tests,
the left energy test, and an additional match to the public initial data.
There is no composition in time between experiments.
"""
import argparse, contextlib, json, os, re, shutil, subprocess, sys, tempfile, time
from pathlib import Path


HERE=Path(__file__).resolve().parent
PROJECT=HERE.parents[2]


def engine(path):
    sys.path.insert(0,str(path.resolve()/'formal/million'))
    import challenge as z, pin, grid
    z.need(z.root==path.resolve() and pin.root==z.root,'mismatched engine')
    z.pin=pin
    z.grid=grid
    z.b.decide_name=lambda mod:f'_private.{mod}.0.{mod}.{z.b.SUFFIX}'
    return z


def collect(z,a):
    """The first list is the 250-year grid. Keep off-grid tests separate."""
    coverage={}
    aligned,other=[],[]
    def require_seed(f,y,sha):
        z.grid.check_clock(f,y*z.TICK)
        z.need(z.sha(f)==sha,'changed checkpoint '+str(f))
        aligned.append(f)
    if a.annual is not None:
        stop=a.annual
        sys.path.insert(0,str(PROJECT/'million'))
        import checkpoints as archive
        z.need(stop%250==0 and 0<=a.start<=stop<=archive.LAST,
               'choose a range of archived checkpoints')
        z.need(a.inputs is not None,'--annual needs --inputs pointing to restored checkpoints')
        coverage['checkpoint_archive']={'year':stop,'digest':z.sha(archive.REPORTS/'overlap.json')}
        last=archive.CHANGE if a.points else stop+archive.STEP
        z.need(not a.points or stop==archive.CHANGE,'numerical survey replaces later samples')
        for y in range(a.start,last,archive.STEP):
            side='early' if y<archive.CHANGE or stop==archive.CHANGE else 'later'
            f=archive.saved(a.inputs,side,y)
            require_seed(f,y,archive.checkpoint(side,y))
    if a.points:
        doc=json.loads((a.points/'cases.json').read_bytes())
        files=z.selected(a.points)
        z.need(doc['rows'][0]['tick']==z.SEAM,'expected the rebased numerical start')
        coverage['numerical']={'cases':z.sha(a.points/'cases.json'),'survey':doc['survey']}
        for f,r in zip(files,doc['rows'][:-1],strict=True):
            if r['tick']%z.STRIDE:other.append(f)
            else:aligned.append(f)
        end=doc['rows'][-1]
        z.need(end['tick']%z.STRIDE==0 and end['file']==f'knots/t{end["tick"]//z.TICK}.bin'
               and end['year']*z.TICK==end['tick'],'incorrect final date')
        require_seed(a.points/end['file'],end['tick']//z.TICK,end['sha256'])
    z.need(a.start%250==0 and a.start>=0 and aligned,'expected at least one full grid point')
    for f,h in zip(aligned,aligned[1:]):
        z.need(clock(h)==clock(f)+z.STRIDE,'missing grid sample')
    if a.points and not a.annual:
        z.need(a.start==0,'start only selects integer checkpoints')
    if a.annual is not None:z.need(clock(aligned[0])==a.start*z.TICK,'wrong first archived date')
    z.need(len(set(map(clock,aligned+other)))==len(aligned)+len(other),'duplicated time')
    return aligned,other,coverage


def clock(file):
    with file.open('rb') as f:return int.from_bytes(f.read(16)[8:],'little')


def point(file):
    raw=file.read_bytes()[16:16+54*24]
    parts=[]
    for i in range(54):
        x=int.from_bytes(raw[i*24:i*24+24],'little',signed=True)
        a=abs(x)
        n=(8*((a.bit_length()+7)//8)+59)//60
        parts.append(bytes([48+(n>>5),48+2*(n&31)+(x<0)]))
        parts.append(bytes(48+((a>>(6*k))&63) for k in reversed(range(n*10))))
    return b''.join(parts)


def proposal(z,file,trim):
    tick=clock(file)
    z.grid.check_clock(file,tick)
    if tick<z.LIMIT:
        meta,raw=z.data_row(file,1,trim)
    else:
        z.need(tick==z.LIMIT and file.name=='t1000000.bin','invalid terminal sample')
        # The step is autonomous. The public time label remains one million.
        # Only the disposable replay file uses an earlier clock.
        with tempfile.TemporaryDirectory() as work:
            temp=Path(work)/'local.bin'
            src=file.read_bytes()
            t=tick-z.STRIDE
            temp.write_bytes(src[:8]+t.to_bytes(8,'little')+src[16:])
            meta,raw=z.data_row(temp,1,trim)
            meta.update(file=file.name,sha256=z.sha(file),lo=tick,local_clock=t)
    data=point(file)
    z.need(raw.startswith(data) and meta['lo']==tick and meta['duration']==1 and
           1<=meta['count']<=2,'public state or count disagrees')
    return meta,data,raw


def code(mod,records,grid):
    first=records[0]['lo']
    n=len(records)
    entries=',\n  '.join(f'({r["lo"]},include_str "s{i}")' for i,r in enumerate(records))
    wires=',\n  '.join(f'({r["count"]},include_str "p{i}")' for i,r in enumerate(records))
    end=f'Grid rows {first} {n} := ⟨tested passed, rfl⟩' if grid else f'Tested rows {n} := tested passed'
    return f'''module
public import TrialPoints
public meta import TrialPoints
public section
namespace {mod}
open SS9L.Trial
@[expose] def rows : List Entry := [
  {entries}]
private def raw : List Witness := [
  {wires}]
private theorem passed : all rows raw = true := by native_decide
theorem valid : {end}
#print axioms valid
end {mod}
end
'''


def combine(labels,op):
    if len(labels)==1:return labels[0]
    k=len(labels)//2
    return '('+op+' '+combine(labels[:k],op)+' '+combine(labels[k:],op)+')'


def complete(mod,groups,grid):
    labels=[x[0] for x in groups]
    first=groups[0][1][0]['lo']
    n=sum(len(x[1]) for x in groups)
    inputs=combine([x+'.rows' for x in labels],'List.append')
    proof=combine([x+'.valid' for x in labels],'Grid.append' if grid else 'Tested.append')
    conclusion=f'Grid rows {first} {n}' if grid else f'Tested rows {n}'
    imports='\n'.join('public import '+m for m in labels)
    covers=f'''
theorem coverage (i : Nat) (hi : i < {n}) :
    ∃ a ∈ rows, a.1 = {first}+32000*i ∧ Safe a := valid.covers _ hi
''' if grid else ''
    target=['valid','nearby','nominal']+(['coverage'] if grid else [])
    audit='\n'.join('#print axioms '+t for t in target)
    prefix='valid.toTested' if grid else 'valid'
    text=f'''module
{imports}
public section
namespace {mod}
open SS9L.Trial

@[expose] def rows : List Entry := {inputs}

theorem valid : {conclusion} :=
  {proof}

theorem nearby (e : Entry) (he : e ∈ rows) : Safe e := {prefix}.orbit e he

theorem nominal (e : Entry) (he : e ∈ rows) :
    SS9L.Size.Detailed (initial e) (1/128) := {prefix}.nominal he
{covers}
{audit}
end {mod}
end
'''
    return text,[mod+'.'+t for t in target]


@contextlib.contextmanager
def publish(dest):
    if dest.exists():raise FileExistsError(dest)
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        d=Path(tmp)/'new'
        d.mkdir()
        yield d
        d.rename(dest)


class Trials:
    def __init__(self,z,folder,identifier,audit,replay):
        self.z=z
        self.b=z.b
        self.root=folder.resolve()
        self.verify=audit
        self.replay=replay
        self.lean=z.b.toolchain()[0]
        self.start=z.b.usage()
        self.wall=time.monotonic()
        self.arts={}
        self.need=z.need
        signature=z.pin.verify()
        setup=dict(engine=signature,driver=z.sha(Path(__file__)),rules=z.sha(HERE/'TrialPoints.lean'),
                   **identifier)
        if not self.root.exists() and not audit:
            self.root.mkdir(parents=True)
            z.b.dump(self.root/'manifest.json',setup)
        z.need(json.loads((self.root/'manifest.json').read_bytes())==setup,
               'test definition or files changed')
        self.base=self.root/'rules'
        prior=z.b.lean_path
        z.b.lean_path=lambda:str(self.base)+os.pathsep+prior()
        self.prepare()

    def prepare(self):
        src=(HERE/'TrialPoints.lean').read_text()
        label='TrialPoints'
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

    def check_module(self,mod,src,targets,labels,native,produce):
        dest=self.root/mod
        files=[mod+s for s in ('.lean','.olean','.log')]
        b=self.b
        if not dest.exists() and not self.verify:
            with publish(dest) as out,tempfile.TemporaryDirectory() as d:
                d=Path(d)
                if produce:produce(d)
                arts={} if native else {k:self.arts[k] for k in labels}
                log,stats=b.compile_module(self.lean,d,mod,src,arts,native)
                b.check_log(log,targets,labels,native)
                for f in files:shutil.copyfile(d/f,out/f)
                for f in d.glob("s[0-9]*"):shutil.copyfile(f,out/f.name)
                b.dump(out/'module.json',dict(stats=stats,files={f:b.sha(out/f) for f in files}))
        record=json.loads((dest/'module.json').read_bytes())
        self.need(record['files']=={f:b.sha(dest/f) for f in files} and
                  (dest/(mod+'.lean')).read_text()==src,'incorrect proof archive '+mod)
        b.check_log((dest/(mod+'.log')).read_text(),targets,labels,native)
        self.arts[mod]=dest/(mod+'.olean')
        return record


def key(f):return dict(file=f.name,sha256=hashfile(f),lo=clock(f))


def hashfile(f):
    import hashlib
    with f.open('rb') as fd:return hashlib.file_digest(fd,'sha256').hexdigest()

def group(trials,files,mod,grid):
    z=trials.z
    desc=trials.root/(mod+'.json')
    stored=desc.exists()
    data=[]
    if stored:
        records=json.loads(desc.read_bytes())
        retry=records['retry']
        points=records['points']
        z.need(type(retry) is bool and len(points)==len(files) and
               all(key(file)=={k:m[k] for k in ('file','sha256','lo')} and
                   m['duration']==1 and m['count'] in (1,2) and m['trim']==(not retry) and
                   re.fullmatch('[a-f0-9]{64}',m['hint']) for file,m in zip(files,points,strict=True)),
               'invalid test metadata')
        if trials.replay:
            for file,m in zip(files,points,strict=True):
                z.need(m==proposal(z,file,not retry)[0],'proposal changed')
    else:
        z.need(not trials.verify,'missing accepted batch')
        retry=False

    while True:
        if not stored:
            data=[proposal(z,f,not retry) for f in files]
            points=[s[0] for s in data]
        src=code(mod,points,grid)
        def generate(d):
            for i,(_,x,y) in enumerate(data):
                (d/f's{i}').write_bytes(x)
                (d/f'p{i}').write_bytes(y)
        try:
            stats=trials.check_module(mod,src,[mod+'.valid'],[mod],True,generate)
            break
        except ValueError as exc:
            if stored or retry or not re.search(r'(evaluated|evaluates) to false|is false',str(exc)):
                raise
            print('Retrying unshortened coefficients',mod,flush=True)
            data.clear()
            retry=True
    folder=trials.root/mod
    for i,f in enumerate(files):
        z.need((folder/f's{i}').read_bytes()==point(f),'public initial data changed')
    signed=dict(retry=retry,points=points,module=z.sha(folder/'module.json'))
    if stored:z.need(signed==records,'record changed '+mod)
    else:
        z.b.dump(desc,signed)
        print(mod,len(files),'cases',sum(m['count'] for m in points),'steps',stats['stats'],
              flush=True)
    return mod,points


def batch(trials,files,n,label,grid):
    groups=[]
    for i in range(0,len(files),n):
        mod=label+str(i//n)
        groups.append(group(trials,files[i:i+n],mod,grid))
    text,targets=complete(label,groups,grid)
    names=[q[0] for q in groups]
    trials.check_module(label,text,targets,names,False,None)
    return dict(tests=len(files),steps=sum(row['count'] for _,records in groups for row in records),
                first=clock(files[0]),last=clock(files[-1]),regular_grid=grid,
                unshortened_groups=[name for name,r in groups if not r[0]['trim']],
                modules=names,targets=targets,root=label,digest=trials.b.sha(trials.arts[label]))


def confirm(t,groups):
    src='module\n'+''.join('import '+x['root']+'\n' for x in groups)
    src+='open SS9L.Trial\n'
    names=[]
    for group in groups:
        root=group['root']
        src+=f'''
example (e : Entry) (he : e ∈ {root}.rows) : Safe e := {root}.nearby e he
example (e : Entry) (he : e ∈ {root}.rows) : SS9L.Size.Detailed (initial e) (1/128) :=
  {root}.nominal e he
'''
        if group['regular_grid']:
            src+=f'''
example (i : Nat) (hi : i < {group["tests"]}) :
    ∃ a ∈ {root}.rows, a.1 = {group["first"]}+32000*i ∧ Safe a := {root}.coverage i hi
'''
        names.extend(group['targets'])
    src+=''.join('#print axioms '+n+'\n' for n in names)
    with tempfile.TemporaryDirectory() as work:
        log,stats=t.b.compile_module(t.lean,Path(work),'TrialAudit',src,t.arts,False)
        parts=re.split(r"(?=^'[\w.]+?' depends on axioms:)",log,flags=re.M)
        t.need(len(parts)==len(names)+1 and not parts[0].strip(),'compiler output')
        i=1
        for g in groups:
            j=i+len(g['targets'])
            t.b.check_log(''.join(parts[i:j]),g['targets'],g['modules'])
            i=j
    return dict(source=t.b.digest(src.encode()),log=t.b.digest(log.encode()))


def run(a):
    z=engine(a.engine)
    z.need(0<a.group<=128,'use batches of at most 128 trials')
    first,rest,coverage=collect(z,a)
    plan=dict(group=a.group,coverage=coverage,points=[key(f) for f in first+rest])
    t=Trials(z,a.out,plan,a.audit,a.replay)
    groups=[batch(t,first,a.group,'RegularTrials',True)]
    if rest:groups.append(batch(t,rest,a.group,'EventTrials',False))
    fresh=confirm(t,groups)
    complete=dict(type='separate local solutions of duration 1/128 year per initial condition',
                  groups=groups,reimport=fresh,connected=False,
                  manifest=z.sha(t.root/'manifest.json'),engine=z.pin.verify(),
                  tests=sum(x['tests'] for x in groups),steps=sum(x['steps'] for x in groups),
                  compiled_decisions=sum(len(x['modules']) for x in groups))
    summary=t.root/'summary.json'
    if summary.exists() or a.audit:
        z.need(json.loads(summary.read_bytes())==complete,'changed test conclusions')
    else:
        z.b.dump(summary,complete)
    print(json.dumps({k:v for k,v in complete.items() if k!='groups'}|
                     dict(audit=a.audit,replay_existing=a.replay,cpu=round(z.b.usage()-t.start,3),
                          wall=round(time.monotonic()-t.wall,3))),flush=True)


def arguments():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('engine',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--annual',type=int,help='last archived checkpoint, in years')
    p.add_argument('--inputs',type=Path,help='directory restored by million/checkpoints.py')
    p.add_argument('--start',type=int,default=0,help='first integer archive sample, in years')
    p.add_argument('--points',type=Path,help='checked numerical survey test set')
    p.add_argument('--group',type=int,default=64)
    p.add_argument('--audit',action='store_true')
    p.add_argument('--replay',action='store_true')
    return p.parse_args()


if __name__=='__main__':
    os.umask(0o077)
    run(arguments())
