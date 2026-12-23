"""Verify the four section counts and the five-body orbit by compiled Lean.

No new numerical routine is linked to Lean. The integer predicates are the
ones in Turn/Code.lean and K47N/Bulk.lean. Counts supplied here are guesses
until Lean accepts each slice, its connection to the epoch and the conclusion.
"""
from pathlib import Path
import argparse, json, os, shutil, tempfile, subprocess as sp, mmap, re
from specialize import FORMAL,OUT,HERE,check
import certify as base
from certify import b,STEPS

EXTRAS=OUT/'extras'
b.BUILD=OUT/'objects'
b.BIN=EXTRAS
b.LIB=EXTRAS/'libK47Turn.so'
MAX=250*STEPS
MODULE='K47Survey'
NAMES=['nearby','epoch','separated']
B_MASS=683325315348590
STAR_MASS=1914782520228699+B_MASS
D=STAR_MASS << 160

def name(lo,hi):
    return f'K47SurveyFrom{lo}To{hi}'

def vector(counts):
    check(len(counts)==4 and all(type(x) is int and x>=0 for x in counts),'bad counts')
    return '⟨'+','.join(map(str,counts))+'⟩'

def values(data,j,n,decode):
    row=[]
    for t in range(n):
        info=(data[j]-48)*64+data[j+1]-48
        check(0<=info<4096,'word tag')
        j+=2
        end=j+(info//2)*10
        if t<decode:
            num=0
            for k in range(j,end):
                digit=data[k]-48
                check(0<=digit<64,'state digit')
                num=num*64+digit
            row.append(-num if info%2 else num)
        j=end
    return row,j

def coords(node,i):
    return tuple(STAR_MASS*node[a+3*i]-(B_MASS if i else 0)*node[a] for a in (0,1,12,13))

def check_sample(p,i,at):
    x,y,vx,vy=p
    check(10**10*abs(y)>D,('height',i,at))
    check(100*max(abs(vx),abs(vy))<41*D,('speed',i,at))
    check(1000*abs(y)>150*D or 1000*x < -150*D or
          (1000*x>150*D and 1000*vy>(160 if not i else 101)*D),
          ('section',i,at,[z/D for z in p]))
    check(((76 if not i else 51)*(abs(x)+abs(y))+85*D)*D < 1000*(x*vy-y*vx),
          ('orientation',i,at,[z/D for z in p]))

def measure(path,n,lo,hi):
    with path.open('rb') as f,mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as data:
        counts=[0]*4
        j,at=0,2*lo
        prev=None
        for tick in range(n+1):
            node,j=values(data,j,72,24)
            points=[coords(node,i) for i in range(4)]
            for i,p in enumerate(points):
                check_sample(p,i,at)
                if prev and prev[i][0]>0 and prev[i][1]<0<p[1]:counts[i]+=1
            prev=points
            if tick<n:
                length=data[j]-48
                check(length in (1,2),'bad step length')
                at+=length
                _,j=values(data,j+1,370,0)
        check(at==2*hi and j==len(data),'incorrect proposal coverage')
        return counts

def source(lo,hi,n,counts,kids):
    mod=name(lo,hi)
    imports=''.join('import '+x+'\n' for x in kids) if kids else 'public meta import Turn.Code\n'
    code=f"""module
public import Turn.Code
{imports}
public section
namespace {mod}
open K47N K47N.Turn

@[expose] def left : K47.Packed.Node := decode (include_str "left.txt")
@[expose] def right : K47.Packed.Node := decode (include_str "right.txt")

"""
    def fold(items):
        if len(items)==1:return items[0]+'.valid'
        d=len(items)//2
        return '(Link.join '+fold(items[:d])+' '+fold(items[d:])+')'
    if kids:proof=fold(kids)
    else:
        code+=f"""private def raw : String := include_str "proposal.txt"

private theorem passed :
    acceptTurns Bulk.test {lo} {hi} {n} left right {vector(counts)} raw.toUTF8 = true := by
  native_decide

"""
        proof='Link.single passed'
    return code+f"""theorem valid : Link Bulk.test {lo} {hi} {n} left right {vector(counts)} :=
  {proof}

#print axioms valid
end {mod}
end
"""

def final(hi,counts):
    k=vector(counts)
    mod=name(0,hi)
    return f"""module
public import Turn.Result
import {mod}
import Mathlib.Tactic.NormNum

public section
namespace {MODULE}
open K47 K47N K47N.Turn

theorem nearby (x : State 3) (box : ‖x - Table7.state‖ ≤ 1/10^24) :
    Survey x ({hi}/1024) {k} :=
  {mod}.valid.counted.orbit (by decide) x box

theorem epoch : Survey Table7.state ({hi}/1024) {k} :=
  nearby Table7.state (by rw [sub_self,norm_zero]; norm_num)

theorem separated : FiveBodies Table7.state ({hi}/1024) :=
  epoch.stable.five

#print axioms nearby
#print axioms epoch
#print axioms separated
end {MODULE}
end
"""

def dependencies():
    before=base.dependencies()
    sp.run(['sha256sum','-c','--quiet',EXTRAS/'lib.sha256'],cwd=FORMAL,check=True)
    data=[HERE/'Table7.lean',HERE/'Shells.lean',*sorted((HERE/'Turn').glob('*.lean')),
          FORMAL/'build.py',Path(__file__),FORMAL/'native/blocks.py',b.LIB]
    for folder in (EXTRAS,EXTRAS/'Turn'):
        data.extend(folder.glob('*.olean*'))
        data.extend(folder.glob('*.ir'))
    table=(FORMAL.parent/'exoplanets/kepler47/table7.txt')
    vals=[x.lower() for row in table.read_text().splitlines() if row and row[0]!='#' for x in row.split()[1:]]
    check(len(vals)==35 and re.findall(r"-?\d\.\d+e-\d\d",(HERE/'Table7.lean').read_text())==vals,
          "Lean table and transcription")
    stamps={str(p.relative_to(FORMAL)):b.sha(p) for p in data}
    pkg=Path(os.environ.get('SS9_PACKAGES',FORMAL/'.lake/packages'))
    rev=sp.check_output(['git','-C',pkg/'mathlib','rev-parse','HEAD'],text=True).strip()
    check(rev=='56a005855ea17e0b0958f73ec801ae140b0a1679','Mathlib')
    lean,_=b.toolchain()
    return dict(base=before,extra=b.digest(json.dumps(stamps,sort_keys=True).encode()),
                table=b.sha(table),lean=b.sha(lean),mathlib=rev,
                library=b.sha(lean.parent.parent/'lib/lean/libleanshared.so'))

def total(parts):
    return [sum(r['counts'][i] for r in parts) for i in range(4)]

def expected(archive,lo,hi):
    if (lo%STEPS or hi%STEPS):return None
    lines=(archive/'run.log').read_text().splitlines()
    check(len(lines)==1252 and lines[-1]=='END 256000','external yearly data')
    ans=[0]*4
    for j in range(lo//STEPS,hi//STEPS):
        row=lines[1+5*j].split()
        check(row[:3]==['BLOCK',str(j*STEPS),str((j+1)*STEPS)],'external dates')
        row=lines[4+5*j].split()
        check(row[0]=='TURNS' and len(row)==5,'external counts')
        ans=[s+int(v) for s,v in zip(ans,row[1:])]
    return ans

def check_external(archive,lo,hi,counts):
    data=expected(archive,lo,hi)
    check(data is None or data==counts,('independent section counts disagree',lo,hi,data,counts))
    if (lo,hi)==(0,MAX):check(counts==[12259,1902,490,302],'unexpected 250-year counts')

def run(archive,out,start=0,stop=STEPS,unit=STEPS,*,full=False,audit=False,scratch=None):
    check(0<=start<stop<=MAX and 0<unit<=STEPS and STEPS%unit==0,'interval')
    lean,version=b.toolchain()
    out.mkdir(parents=True,exist_ok=True)
    spec=dict(start=start,stop=stop,unit=unit,engine=dependencies(),version=version,
              report=b.sha(archive/'run.log'),
              checkpoints={f't{i}':b.sha(archive/f't{i}.bin') for i in range(start//STEPS,(stop-1)//STEPS+1)})
    plan=out/'plan.json'
    if plan.exists():check(json.loads(plan.read_text())==spec,'plan mismatch')
    else:
        check(not audit,'missing plan')
        b.dump(plan,spec)
    identity=b.sha(plan)
    def step(lo,hi,parts=(),finish=False):
        mod=MODULE if finish else name(lo,hi)
        children=[p['module'] for p in parts]
        leaves=[l for p in parts for l in p['leaves']] if parts else [mod]
        targets=[mod+'.'+x for x in (NAMES if finish else ['valid'])]
        folder=out/mod
        def content(n,counts):
            return final(hi,counts) if finish else source(lo,hi,n,counts,children)
        files=[mod+'.lean',mod+'.olean',mod+'.log']+([] if finish else ['left.txt','right.txt'])
        if folder.is_dir():
            r=json.loads((folder/'record.json').read_text())
            check(r['module']==mod and r['leaves']==leaves and r['children']==children and
                  r['plan']==identity,'wrong ancestry')
            check(r['lo']==lo and r['hi']==hi and hi-lo<=r['n']<=2*(hi-lo),'wrong interval')
            if parts:
                check(r['n']==sum(p['n'] for p in parts) and r['counts']==total(parts),'totals')
            else:
                check(type(r['trimmed']) is bool and re.fullmatch('[0-9a-f]{64}',r['proposal']),
                      'missing proposal')
            check((folder/(mod+'.lean')).read_text()==content(r['n'],r['counts']),'wrong source')
            check(r['files']=={x:b.sha(folder/x) for x in files},'changed proof')
            if parts and not finish:
                for edge,p in [('left.txt',parts[0]),('right.txt',parts[-1])]:
                    check(r['files'][edge]==p['files'][edge],'join endpoint')
            base.check_axioms((folder/(mod+'.log')).read_text(),targets,leaves,not children)
            check_external(archive,lo,hi,r['counts'])
            return r
        check(not audit,'missing proof '+mod)
        init=b.usage()
        with tempfile.TemporaryDirectory(dir=scratch) as root:
            tmp=Path(root)
            if parts:
                n=sum(p['n'] for p in parts)
                counts=total(parts)
                if not finish:
                    for side,p in [('left.txt',parts[0]),('right.txt',parts[-1])]:
                        shutil.copyfile(out/p['module']/side,tmp/side)
            else:
                n=base.propose(archive,lo,hi,tmp,not full)
                counts=measure(tmp/'proposal.txt',n,lo,hi)
            check_external(archive,lo,hi,counts)
            imports={x:out/x/(x+'.olean') for x in children}
            log,timing=b.compile_module(lean,tmp,mod,content(n,counts),imports,not children)
            base.check_axioms(log,targets,leaves,not children)
            timing['with_input_cpu']=round(b.usage()-init,4)
            r=dict(module=mod,lo=lo,hi=hi,n=n,counts=counts,children=children,leaves=leaves,
                   files={x:b.sha(tmp/x) for x in files},time=timing,plan=identity)
            if not parts:
                r.update(proposal=b.sha(tmp/'proposal.txt'),trimmed=not full,
                         proposal_bytes=(tmp/'proposal.txt').stat().st_size)
            with tempfile.TemporaryDirectory(dir=out,prefix='.'+mod+'-') as parent:
                stage=Path(parent)/'stage'
                stage.mkdir()
                for file in files:shutil.copyfile(tmp/file,stage/file)
                b.dump(stage/'record.json',r)
                stage.rename(folder)
        print(mod,n,counts,timing,flush=True)
        return r
    results=[]
    a=start
    while a<stop:
        c=min(stop,(a//unit+1)*unit)
        results.append(step(a,c))
        a=c
    if start%STEPS==0:
        n=STEPS//unit
        for offset in range(0,len(results),n):
            part=results[offset:offset+n]
            check_external(archive,part[0]['lo'],part[-1]['hi'],total(part))
    while len(results)>1:
        next_level=[]
        for i in range(0,len(results),16):
            parts=results[i:i+16]
            for p,q in zip(parts,parts[1:]):
                check(p['hi']==q['lo'] and p['files']['right.txt']==q['files']['left.txt'],'adjacent steps')
            next_level.append(parts[0] if len(parts)==1 else step(parts[0]['lo'],parts[-1]['hi'],parts))
        results=next_level
    answer=results[0] if start else step(0,stop,results,True)
    check(dependencies()==spec['engine'] and b.sha(plan)==identity and b.sha(archive/'run.log')==spec['report'],
          'proof inputs changed')
    print('Audited' if audit else 'Completed',answer['module'],answer['n'],answer['counts'],
          len(answer['leaves']),'native decisions',flush=True)
    return answer

def recheck(archive,out,scratch=None):
    plan=json.loads((out/'plan.json').read_text())
    j=plan['stop']
    check(plan['start']==0,'need a proof from the epoch')
    record=run(archive,out,0,j,plan['unit'],audit=True)
    k=vector(record['counts'])
    code=f"""module
import K47Survey
open K47 K47N K47N.Turn

example (x : State 3) (box : ‖x - Table7.state‖ ≤ 1/10^24) :
    Survey x ({j}/1024) {k} := K47Survey.nearby x box
example : Survey Table7.state ({j}/1024) {k} := K47Survey.epoch
example : FiveBodies Table7.state ({j}/1024) := K47Survey.separated

#print axioms K47Survey.nearby
#print axioms K47Survey.epoch
#print axioms K47Survey.separated
"""
    with tempfile.TemporaryDirectory(dir=scratch) as d:
        log,stamp=b.compile_module(b.toolchain()[0],Path(d),'SurveyReview',code,
            {MODULE:out/MODULE/(MODULE+'.olean')},False)
    base.check_axioms(log,[MODULE+'.'+x for x in NAMES],record['leaves'])
    print('Independent import passed',record['n'],'steps,',record['counts'],'crossings,',
          len(record['leaves']),'native decisions',stamp,flush=True)

if __name__=='__main__':
    os.umask(0o077)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('archive',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--start',type=int,default=0)
    p.add_argument('--stop',type=int,default=STEPS)
    p.add_argument('--unit',type=int,default=STEPS)
    p.add_argument('--full',action='store_true')
    p.add_argument('--audit',action='store_true')
    p.add_argument('--scratch',type=Path)
    a=p.parse_args()
    archive,out=a.archive.resolve(),a.out.resolve()
    if not a.audit:run(archive,out,a.start,a.stop,a.unit,full=a.full,scratch=a.scratch)
    if a.audit or a.start==0:recheck(archive,out,a.scratch)
