"""Preflight the exact stage dates, join expressions and final proof terms.

This mode takes a successful arithmetic path on each stage as a hypothesis.
It creates no production records and does not discharge those hypotheses.
"""
from kit import *


def group(parts,start,stop):
    """Use the production join expression on formal stage hypotheses."""
    names=[g.module(row.lo,row.hi) for row in parts[start:stop]]
    lo,hi=parts[start].lo,parts[stop-1].hi
    if len(names)==1:return f'h{start}'
    # Only the expression after the theorem's type is needed. The real file
    # supplies endpoint terms and a numeric step count during generation.
    text=g.source(lo,hi,0,names,center='symbolic')
    expression=text.split(' left right :=\n  ')[1].split('\n')[0]
    for j,key in enumerate(names,start):
        need(expression.count(key+'.valid')==1,'missing or repeated stage '+key)
        expression=expression.replace(key+'.valid',f'h{j}')
    need(expression.count('Size.Part.join')==len(names)-1 and '.valid' not in expression,
         'join does not cover the stages')
    return expression


def goal(parts,j):
    """The actual finish expression with the stage proofs supplied as variables."""
    name=f'prefix{j}'
    end=j*SPAN
    k=min(CHANGE//SPAN,j)
    def param(i):
        lo,hi=parts[i].lo,parts[i].hi
        return (f'    (h{i} : Size.Part {lo} {hi} (n {i}) '
                f'(a.enter {lo//TICK}) (a.exit {hi//TICK}))')
    args='\n'.join(param(i) for i in range(j))
    finish=g.finish(0 if k==j else g.SEAM,parts[j-1].hi)
    expr=finish.split('theorem nearby')[1].split(' := by\n')[1].split('\ntheorem epoch')[0].strip('\n')
    for s,t in [(0,k)]+([(k,j)] if k<j else []):
        key=g.module(parts[s].lo,parts[t-1].hi)+'.valid'
        need(expr.count(key)==1,'wrong final input '+key)
        expr=expr.replace(key,group(parts,s,t))
    need('.valid' not in expr,'missing final part')
    source=f'''theorem {name} (a : Schedule) (n : ℕ → ℕ)
{args}
    (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Size.Detailed x₀ {end} := by
{expr}

'''
    return 'StageTest.'+name,source


def plan():
    rows=[layout(i) for i in range(HORIZON//SPAN)]
    total=sum(r.levels[0] for r in rows)
    need(total==HORIZON and rows[0].lo==0 and rows[-1].hi==g.LIMIT and
         all(r.unit==TICK and r.hi-r.lo==SPAN*TICK for r in rows) and
         all(x.hi==y.lo for x,y in itertools.pairwise(rows)),'incorrect calendar')
    items=[goal(rows,i+1) for i in range(len(rows))]
    header='''module
public import Annual
import Mathlib.Tactic.NormNum

/-!
A conditional test for every possible production finish.
Each h is a full 50,000-year arithmetic path, supplied as a premise.
-/
public section
namespace StageTest
open SS9 SS9L SS9L.Annual

'''
    names=[k for k,_ in items]
    body=header+''.join(s for _,s in items)+'end StageTest\nend\n'
    return body,names


def prints(names):
    return ''.join('#print axioms '+key+'\n' for key in names)


def calendar():
    """Run the actual interval arithmetic for every task without solving an ODE."""
    from compact import group,address
    stats=dict(annual=0,levels=[],tasks=0,carried=0,extra_years=0)
    last=0
    for i in range(HORIZON//SPAN):
        grid=layout(i)
        slots=report(i)['slots']
        need(grid.lo==last,'disconnected stages')
        last=grid.hi
        for level,count in enumerate(slots):
            if len(stats['levels'])==level:stats['levels'].append(0)
            stats['levels'][level]+=count
            stats['tasks']+=count
            prev=grid.lo
            linked=0
            for index in range(count):
                batch=group(grid,level,index)
                if level==0:
                    t,u=batch[0][0][0],batch[-1][0][1]
                    need(t//g.STRIDE==(u-1)//g.STRIDE and u-t==TICK*LEAVES,
                         'worker crosses checkpoint')
                    stats['extra_years']+=t%g.STRIDE//TICK
                for span,kids in batch:
                    a,bound=span
                    need(prev==a and a<bound<=grid.hi,'holes in grid')
                    prev=bound
                    lookup=address(grid,span)
                    if len(kids)==1:
                        stats['carried']+=1
                        need(kids[0]==span and lookup[0]<level,'lost singleton')
                    else:need(lookup==(level,index),'bad storage index')
                    if level==0:
                        need(bound-a==TICK and not kids and stats['annual']*TICK==a,
                             'bad annual coverage')
                        stats['annual']+=1
                    else:
                        need(0<len(kids)<=WIDTH,'incorrect fanout')
                        j=a
                        for src,target in kids:
                            need(j==src and src<target,'disconnected join')
                            j=target
                            linked+=1
                        need(j==bound,'wrong join endpoints')
            need(prev==grid.hi and (not level or linked==grid.levels[level-1]),
                 'missing records')
    need(last==g.LIMIT and stats['annual']==HORIZON,'missing year')
    need(stats['tasks']==sum(stats['levels']),'task count')
    return stats


def demonstrate():
    name='StageTest'
    src,goals=plan()
    counts=calendar()
    annual=['SS9L.Annual.'+key for key in ('Schedule.covered','million','fallback')]
    title=KIT/'tools/Annual.lean'
    source=title.read_text()
    theorems=annual+goals
    names=['Annual',name]
    codes=[source,src]
    key=dict(engine=g.pin.verify(),driver=sha(Path(__file__)),rules=sha(title),
             statements=b.digest(src.encode()),goals=theorems)
    files=[m+s for m in names for s in ('.lean','.olean','.log')]
    root=WORK/'implication'
    lean=b.toolchain()[0]
    if not root.exists():
        with publish(root) as out:
            objects={}
            records=[]
            for mod,code,claims in zip(names,codes,[annual,goals],strict=True):
                log,stats=b.compile_module(lean,out,mod,code+prints(claims),objects,False)
                b.check_log(log,claims,[])
                records.append(stats)
                objects[mod]=out/(mod+'.olean')
            (out/'setup.json').unlink()
            b.dump(out/'tests.json',dict(inputs=key,calendar=counts,stats=records,files={f:sha(out/f) for f in files}))
    r=read(root/'tests.json')
    need(r['inputs']==key and r['calendar']==counts and r['files']=={f:sha(root/f) for f in files},'preflight changed')
    for mod,code,claims in zip(names,codes,[annual,goals],strict=True):
        need((root/(mod+'.lean')).read_text()==code+prints(claims),'changed preflight source')
        b.check_log((root/(mod+'.log')).read_text(),claims,[])
    with tempfile.TemporaryDirectory() as work:
        objects={m:root/(m+'.olean') for m in names}
        audit='''module
import StageTest
open SS9 SS9L SS9L.Annual
example (a : Schedule) (ok : ∀ y < 1000000, a.ready y) :
    Size.Detailed initial 1000000 := SS9L.Annual.million a ok _ (by simp)
''' + prints(theorems)
        log,stats=b.compile_module(lean,Path(work),'VerifyImplications',audit,objects,False)
        b.check_log(log,theorems,[])
    print(json.dumps(dict(calendar=counts,prefixes=len(goals),arithmetic_theorems=annual,assumptions=sorted(b.STANDARD),
                          import_stats=stats,statements=key['statements'])))
    print('The implications hold. Their numerical hypotheses remain to be checked.')
