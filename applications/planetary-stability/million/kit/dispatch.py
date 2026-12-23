"""Single worker entry points for the SS9-1969 million-year test."""
import argparse
from conclusion import *


def smoke(whole):
    """Two independent parts and a join. Use a disposable directory."""
    with tempfile.TemporaryDirectory() as work:
        d=Path(work)
        n=64 if whole else 2
        parts=[]
        for i in range(2):
            h=d/f'part{i}'
            g.plan(h,n*i,n*(i+1),n,2,[DATA/'early'])
            w=g.worker(h,d,True)
            w.run(0,0,1)
            w.run(0,0,1)
            parts.append(segment(w))
        if whole:
            a=physical(d/'test',parts)
            c=physical(d/'test',parts,True)
            need(a['olean']==c['olean'] and a['axioms']==c['axioms'],'fresh import failed')
        else:
            p=combine(d/'test',parts)
            q=combine(d/'test',parts,True)
            need(p.describe()==q.describe(),'unstable join')
            print(json.dumps(p.describe()))
        print('Passed two separate parts, restart and checked join')


def local(y,through,compressed=False,trim=True):
    """A closed test from another initial condition. No path to the epoch."""
    key=at(y//SAVE*SAVE)
    ident=read(DATA/'identity.json')
    need(CHANGE<y<through<=HORIZON and y//SAVE==(through-1)//SAVE,'local date range')
    need(key in ident['numerical'],'no independent test seed for this date')
    check_state(DATA/'independent'/key,y//SAVE*SAVE,ident['numerical'][key])
    d=WORK/'local'/f'from{y}to{through}'
    home=d/'trial'
    if not home.exists():
        g.plan(home,y*TICK,through*TICK,TICK,WIDTH,[DATA/'independent'])
    w=g.worker(home,None,True,trim)
    need(w.grid.describe()==g.layout(y*TICK,through*TICK,TICK,WIDTH).describe() and
         w.plan['checkpoints']=={str(y//SAVE):ident['numerical'][key]},'wrong local plan')
    proof=d/('compact-proof' if compressed else 'local-proof')
    if compressed:
        import compact
        for level,count in enumerate(w.grid.levels):
            tasks=count if level else (count+LEAVES-1)//LEAVES
            for i in range(tasks):
                cpu=time.process_time()+b.usage()
                wall=time.monotonic()
                compact.store_group(w,level,i)
                print(json.dumps(dict(level=level,slot=i,
                    cpu=round(time.process_time()+b.usage()-cpu,4),
                    wall=round(time.monotonic()-wall,4))),flush=True)
        with compact.access(w):
            g.assemble(proof,[w],True,verify_only=proof.exists())
    else:
        for level,count in enumerate(w.grid.levels):w.run(level,0,count)
        g.assemble(proof,[w],True,verify_only=proof.exists())
    print('Independent initial state. No implication about reaching it from the 1969 epoch.')


def benchmark(action):
    # This independent 25-year plan has precisely the first 25 annual leaves
    # and first 16-way join of stage zero. No production output is modified.
    plan = WORK/'benchmark'
    if action=='plan':
        left,_=seeds()
        g.plan(plan,0,LEAVES*TICK,TICK,WIDTH,[left[0].parent])
        return
    w=g.worker(plan,None,action in ('finish','audit'))
    need(w.grid.describe()==g.layout(0,LEAVES*TICK,TICK,WIDTH).describe()
         and w.plan['checkpoints']=={'0':sha(DATA/'early/t0.bin')},'changed benchmark plan')
    if action in ('worker','join'):
        level=int(action=='join')
        n=LEAVES if level==0 else 1
        need(all(not w.path(w.grid.part(level,i)).exists() for i in range(n)),
             'cached or partial benchmark, time a fresh kit')
        w.run(level,0,n)
        return
    if action=='finish':
        for level,count in enumerate(w.grid.levels[1:],1):
            w.run(level,0,count)
    proof=WORK/'benchmark-result'
    info=g.assemble(proof,[w],False,verify_only=action=='audit' or proof.exists())
    need(info['years']==info['native_decisions']==LEAVES and info['steps']==3230 and
         info['origin']=='initial','unexpected epoch proof')
    print('Verified 25 years from the epoch, with all 25 annual decisions.')


def run():
    p=argparse.ArgumentParser(description=__doc__)
    modes=p.add_subparsers(dest='cmd',required=True)
    modes.add_parser('benchmark').add_argument('action',
        choices=['plan','worker','join','finish','audit'])
    for act in ('check','implication','smoke','pilot','starter','prefix','jobs','plan','prepare','work','audit-stage',
                'local','finish','audit'):
        m=modes.add_parser(act)
        if act=='starter':m.add_argument('--replay',action='store_true')
        if act in ('plan','work','audit-stage'):
            m.add_argument('stage',type=int)
        if act in ('work','audit-stage','finish','audit','smoke','pilot','local'):
            m.add_argument('--compact',action='store_true')
        if act in ('work','local'):m.add_argument('--full-coefficients',action='store_true')
        if act=='work':
            m.add_argument('level',type=int)
            m.add_argument('slot',type=int)
            m.add_argument('--dry-run',action='store_true')
        if act=='local':m.add_argument('year',type=int)
        if act in ('prepare','finish','audit','local','prefix'):
            m.add_argument('through',type=int)
    a=p.parse_args()
    action=a.cmd
    meta=read(DATA/'identity.json')
    if action=='benchmark':
        benchmark(a.action)
        return
    if meta['pilot'] and not (action=='work' and a.dry_run):
        need(action in ('jobs','check','local','smoke','pilot','prepare','implication'),
             'a sparse test kit cannot run production stages')
    if action=='jobs':
        for i in range(HORIZON//SPAN):print(json.dumps(report(i)))
        return
    if action=='work':
        k,n=part(a.stage,a.level,a.slot)
        d=layout(a.stage)
        first,last=d.part(a.level,k)[0],d.part(a.level,k+n-1)[1]
        print(json.dumps(dict(stage=a.stage,level=a.level,slot=a.slot,
                              begin=first//TICK,end=last//TICK,first=k,count=n)),flush=True)
        if not a.dry_run:
            w=worker(a.stage,False,not a.full_coefficients)
            if a.compact:
                from compact import store_group
                store_group(w,a.level,a.slot)
            else:w.run(a.level,k,n)
        return
    h=g.pin.verify()
    if action=='check':
        left,right=seeds()
        meta=read(DATA/'identity.json')
        need(sha(DATA/'model.json')==meta['model'],'changed model')
        for s,digest in meta['numerical'].items():
            need(re.fullmatch('t[0-9]+[.]bin',s),'local file name')
            check_state(DATA/'independent'/s,int(s[1:-4]),digest)
        print(json.dumps(dict(engine=h,pilot=meta['pilot'],latest_input=max(right),early=len(left),later=len(right),
                              local_trials=sorted(meta['numerical']))))
    elif action=='implication':
        from implication import demonstrate
        demonstrate()
    elif action=='starter':
        import compact
        compact.starter(a.replay)
    elif action=='prefix':
        import compact
        compact.prefix(a.through)
    elif action=='prepare':
        seeds(a.through,True)
        print(f'Generation complete through {a.through}. This alone proves no motion statement.')
    elif action in ('smoke','pilot'):
        if a.compact:
            import compact
            compact.smoke(action=='pilot')
        else:smoke(action=='pilot')
    elif action=='plan':
        w=create(a.stage)
        print(json.dumps(dict(**report(a.stage),plan=w.signature)))
    elif action=='audit-stage':
        w=worker(a.stage,True)
        if a.compact:
            from compact import access
            with access(w):g.audit(w)
        else:g.audit(w)
    elif action=='local':local(a.year,a.through,a.compact,not a.full_coefficients)
    elif action in ('finish','audit'):
        if a.compact:
            from compact import conclude_compact
            conclude_compact(a.through,action=='audit')
        else:conclude(a.through,action=='audit')
    else:raise ValueError('action')
    need(g.pin.verify()==h,'changed checker')


if __name__=='__main__':run()
