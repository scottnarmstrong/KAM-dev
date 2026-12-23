"""Two radial crossings within one year of a local ten-body solution.

The original seed is the numerical checkpoint labelled year 575000. Start a
new problem either at that seed (with a proved 130-year lead-in) or at the
integer generator's output 130 years later. Neither start is identified
with a state on the original solution from 1969.
"""
from pathlib import Path
import argparse, sys, os, json, shutil, tempfile
from pilots import engine, PROJECT, HERE
from tabulate import Record

SEED=575000
YEAR=575130
FIRST=YEAR*128
LENGTHS=(49,1,77,1)
SIGNS=(True,False,False,True)
RULES=('TwoForces','TwoChanges','TwoSamples','TwoOrbit')


def node_source(z,a,b,n,pos):
    src=z.grid.source(a,b,n)
    flag='true' if pos else 'false'
    decision=f'accept Size.test {a} {b} {n} left right raw.toUTF8'
    test=f'SS9L.Two.sign right {flag}'
    src=src.replace('public section','public import TwoSamples\npublic meta import TwoSamples\npublic section')
    src=src.replace('left.txt','s0').replace('right.txt','s1')
    src=src.replace(f'{decision} = true',f'({decision} && {test}) = true')
    src=src.replace('left right :=\n  Size.accepted passed',
        f'left right ∧ {test} = true :=\n  ⟨Size.accepted (Bool.and_eq_true_iff.mp passed).1,'
        '(Bool.and_eq_true_iff.mp passed).2⟩')
    z.need(src.count(test)==2 and src.count('native_decide')==1,'wrong check source')
    return src


def write_case(z,t,cuts,labels,inp,hints):
    """Repeat the real emitter, including the 130-year replay to reach the test year."""
    b=z.b
    with tempfile.TemporaryDirectory() as work:
        d=Path(work)
        saved=[]
        with z.grid.propose(inp,FIRST,FIRST+128,d/'log') as proposed:
            for j,(a,r,label,pos) in enumerate(zip(cuts,cuts[1:],labels,SIGNS)):
                wire=d/f'wire{j}'
                l,u,n=proposed.take(r,wire)
                case=dict(a=a,b=r,module=label,steps=n,positive=pos,raw=b.sha(wire),
                          first=b.digest(l),last=b.digest(u),size=wire.stat().st_size)
                if hints:z.need(case==hints[j],'changed proposals')
                if saved:z.need(saved[-1]['last']==case['first'],'different joining nodes')
                saved.append(case)
                def proposal(folder):
                    (folder/'s0').write_bytes(l)
                    (folder/'s1').write_bytes(u)
                    shutil.copyfile(wire,folder/'proposal.txt')
                text=node_source(z,a,r,n,pos)
                data=t.check_module(label,text,[label+'.valid'],[label],True,proposal)
                wire.unlink()
                z.need((t.root/label/'s0').read_bytes()==l and (t.root/label/'s1').read_bytes()==u,
                       'changed observed endpoints')
                print(label,n,'positive',pos,data['stats'],flush=True)
        return saved


def read_case(z,t,cuts,labels,hints):
    b=z.b
    z.need(len(hints)==len(labels),'wrong number of observations')
    for j,(a,r,label,pos) in enumerate(zip(cuts,cuts[1:],labels,SIGNS)):
        h=hints[j]
        z.need((h['a'],h['b'],h['positive'],h['module'])==(a,r,pos,label) and
               type(h['steps']) is int and r-a<=h['steps']<=2*(r-a),'wrong date or sign')
        text=node_source(z,a,r,h['steps'],pos)
        t.check_module(label,text,[label+'.valid'],[label],True,None)
        for k,key in enumerate(['first','last']):
            z.need(h[key]==b.sha(t.root/label/f's{k}'),'changed endpoint')
        if j:z.need(hints[j-1]['last']==h['first'],'different joining nodes')


def build_lead(z,a,workers):
    g=z.grid
    home=a.out/'lead'
    if not home.exists():
        z.need(a.build,'missing lead-in')
        g.plan(home,SEED*128,FIRST,128,16,[a.input.parent])
    w=g.worker(home,None,True)
    z.need(w.grid.lo==SEED*128 and w.grid.hi==FIRST and w.grid.unit==128 and
           w.plan['checkpoints']=={str(SEED//250):z.sha(a.input)},'wrong 130-year plan')
    if a.build:
        for i,k in enumerate(w.grid.levels):
            width=25 if i==0 else 1
            for j in range(0,k,width):w.run(i,j,min(k-j,width))
    stat=g.audit(w)
    z.need(stat['native_decisions']==130 and stat['start']==SEED*128 and
           stat['stop']==FIRST,'wrong prefix')
    v=(w.grid.lo,w.grid.hi)
    root=g.module(*v)
    obj=w.path(v)/(root+'.olean')
    workers[root]=obj
    return root,w.path(v),w.grid.leaves(*v),stat['steps']


def statement(z,labels,ahead):
    name='TwoAt575130' if not ahead else 'TwoFrom575000'
    imports=''.join('import '+s+'\n' for s in ([ahead] if ahead else [])+labels)
    left=labels[0]+'.valid.1'
    if ahead:left='('+ahead+'.valid.join '+left+')'
    other=' '.join(s+'.valid.1' for s in labels[1:])
    signs=' '.join(s+'.valid.2' for s in labels)
    first=(SEED if ahead else YEAR)*128
    years=YEAR-SEED if ahead else 0
    code=f'''module
public import TwoOrbit
{imports}
public section
namespace {name}
open SS9 SS9L
@[expose] noncomputable def origin : State 3 := localInitial (decode (include_str "left.txt"))

theorem nearby (x : State 3) (box : ‖x - origin‖ ≤ 1/10^32) : Two.Episode x {years} :=
  Two.episode (i := {first}) (y := {years})
    {left} {other} (by decide)
    {signs} x box

theorem nominal : Two.Episode origin {years} := nearby origin (by simp)

#print axioms nearby
#print axioms nominal
end {name}
end
'''
    return name,code,years


def final(z,a,t,labels):
    b=z.b
    g=z.grid
    arts=t.arts.copy()
    start=t.root/labels[0]/'s0'
    head=None
    prefix=[]
    steps=0
    if a.lead:
        head,d,prefix,steps=build_lead(z,a,arts)
        z.need((d/'right.txt').read_bytes()==start.read_bytes(),'missing link at 575130')
        start=d/'left.txt'
    total=steps+sum(h['steps'] for h in json.loads((t.root/'checks.json').read_bytes()))
    name,source,y=statement(z,labels,head)
    dest=a.out/name
    files=[name+s for s in ('.lean','.olean','.log')]+['left.txt']
    decisions=prefix+labels
    targets=[name+'.nearby',name+'.nominal']
    identity=dict(local_label=YEAR-y,elapsed=y+1,source=z.sha(a.input),proof_files={
        k:b.sha(v) for k,v in arts.items()},evaluation=b.sha(t.root/'checks.json'),
        engine=z.pin.verify(),steps=total,leaves=len(decisions))
    if not dest.exists() and not a.audit:
        from pilots import publish
        with publish(dest) as out:
            shutil.copyfile(start,out/'left.txt')
            log,stats=b.compile_module(t.lean,out,name,source,arts,False)
            b.check_log(log,targets,decisions)
            (out/'setup.json').unlink()
            b.dump(out/'metadata.json',dict(inputs=identity,stats=stats,files={f:b.sha(out/f) for f in files}))
    data=json.loads((dest/'metadata.json').read_bytes())
    z.need(data['inputs']==identity and data['files']=={f:b.sha(dest/f) for f in files}
           and (dest/(name+'.lean')).read_text()==source and b.sha(start)==b.sha(dest/'left.txt'),
           'different final result')
    b.check_log((dest/(name+'.log')).read_text(),targets,decisions)
    audit=f'''module
import {name}
open SS9 SS9L
example (x : State 3) (box : ‖x - {name}.origin‖ ≤ 1/10^32) :
    Two.Episode x {y} := {name}.nearby x box
example : Two.Episode {name}.origin {y} := {name}.nominal
#print axioms {name}.nearby
#print axioms {name}.nominal
'''
    with tempfile.TemporaryDirectory() as temp:
        log,stats=b.compile_module(t.lean,Path(temp),'ReviewPassage',audit,
                                   {name:dest/(name+'.olean')},False)
        b.check_log(log,targets,decisions)
    print(json.dumps(dict(first_label=YEAR-y,elapsed=y+1,steps=total,
          exact_changes_in_last_year=2,brackets_ticks=[[49,50],[127,128]],
          axes=targets,decisions=len(decisions),import_cpu=stats['cpu'],assumptions=b.digest(log.encode()))))


def run(a):
    z=engine(a.engine)
    g=z.grid
    b=z.b
    g.check_clock(a.input,SEED*128)
    z.need(a.input.name==g.filename(SEED*128) and (not a.build or a.lead and not a.audit),
           'wrong input or operation')
    cuts=[FIRST]
    for k in LENGTHS:cuts.append(cuts[-1]+k)
    labels=[g.module(x,y) for x,y in zip(cuts,cuts[1:])]
    driver=dict(version=z.sha(Path(__file__)),dependencies={f:z.sha(HERE/f) for f in [
        'tabulate.py',*(m+'.lean' for m in RULES)]},initial=z.sha(a.input),dates=cuts)
    for mod in RULES:
        t=Record(z,a.out/mod,driver,a.audit,mod)
    file=t.root/'checks.json'
    hints=json.loads(file.read_bytes()) if file.exists() else None
    if not hints or a.replay:
        z.need(hints or not a.audit,'missing checks')
        result=write_case(z,t,cuts,labels,a.input,hints)
        if not hints:b.dump(file,result)
        hints=result
    read_case(z,t,cuts,labels,hints)
    final(z,a,t,labels)


if __name__=='__main__':
    os.umask(0o077)
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('engine',type=Path)
    parser.add_argument('input',type=Path)
    parser.add_argument('out',type=Path)
    parser.add_argument('--audit',action='store_true')
    parser.add_argument('--replay',action='store_true')
    parser.add_argument('--lead',action='store_true')
    parser.add_argument('--build',action='store_true',help='check the full 130 preceding local years')
    run(parser.parse_args())
