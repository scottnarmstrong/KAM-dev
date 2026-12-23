"""Cross-check the coverage and assumptions of independent checker tests.

The temporary proposals are not persistent proof objects. The audit checks
the logs, source and identities and can independently replay the proposals.
Use grid.py for an importable and composable proof.
"""
from screen import *


def review(files,out,replay=False):
    obj=json.loads((out/'result.json').read_bytes())
    original=json.loads((out/'inputs.json').read_bytes())
    recovered=obj['recovered']
    need(not obj['failed'],'rejected samples')
    need(len(original)==len(files)==obj['windows'] and len(files)>0,'incomplete sample list')
    need(all(sha(f)==r['sha256'] and f.name==r['file'] for f,r in zip(files,original,strict=True)),
         'different sample inputs')
    need(obj['version']==b.toolchain()[1] and obj['library']==sha(b.LIB)
         and obj['adaptive']==sha(OUT/'adaptive/emit') and obj['fixed']==sha(OUT/'fixed/emit')
         and obj['rust']==sha(OUT/'propose'),'checker or generator changed')
    target={}
    for f,r in zip(files,original,strict=True):
        need(r['sha256'] not in target,'duplicate checkpoint')
        with f.open('rb') as fd:
            need(fd.read(8)==b'SS901'+bytes(3) and int.from_bytes(fd.read(8),'little')==r['lo'],
                  'incorrect clock')
        if r['lo']%STRIDE:
            need(f.name=='at'+str(r['lo'])+'.bin' and r['lo']>SEAM and
                 r['local_clock']==r['lo']//STRIDE*STRIDE,'incorrect offset')
        else:need('local_clock' not in r,'unexpected offset')
        need(1<=r['duration']<=128 and
             r['duration']<=r['count']<=2*r['duration'],'incorrect times')
        need(type(r['trim']) is bool and re.fullmatch('[0-9a-f]{64}',r['hint']),'bad metadata')
        target[r['sha256']]=(f,r)
    full={r['sha256'] for r in recovered}
    need(len(full)==len(recovered) and all(target[r['sha256']][1]==r and r['trim'] for r in recovered),
         'retry input different')
    seen=set()
    count=steps=ticks=0
    for p in sorted(out.glob('Screen*.json')):
        obj1=json.loads(p.read_bytes())
        items=obj1['samples']
        mod='Screen'+hashlib.sha256(json.dumps(items,sort_keys=True).encode()).hexdigest()[:16]
        need(mod==p.stem and items,'incorrect group identity')
        src=p.with_suffix('.lean')
        log=p.with_suffix('.log')
        need(src.read_text()==code(mod,items) and obj1['source']==sha(src) and
             obj1['log']==sha(log),'changed source or log')
        pat=rf"'_private\.{mod}\.0\.{mod}\.passed' depends on axioms:\s*\[([^\]]*)\]\s*"
        m=re.fullmatch(pat,log.read_text())
        need(m and sorted(map(str.strip,m[1].split(',')))==sorted([*b.STANDARD,b.SUFFIX]),
             'unexpected assumptions')
        for r in items:
            key=r['sha256']
            need(key not in seen and key in target,'incorrect sample list')
            f,t=target[key]
            if key in full:
                need(t=={**r,'trim':True,'hint':t['hint']} and not r['trim'],'wrong retry')
            else:need(r==t,'changed proposal')
            seen.add(key)
            steps+=r['count']
            ticks+=r['duration']
            if replay or key in full:
                need(data_row(f,r['duration'],r['trim'])[0]==r,'replayed proposal differs')
        count+=1
    need(seen==set(target) and steps==obj['steps'] and ticks==obj['ticks'],'missing samples')
    result=dict(windows=len(files),ticks=ticks,steps=steps,untrimmed_retries=len(full),
                native_decisions=count,intervals_connected=False,proposals_replayed=replay,
                inputs=sha(out/'inputs.json'),result=sha(out/'result.json'))
    print(json.dumps(result),flush=True)
    return result


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('out',type=Path)
    p.add_argument('--source',type=Path)
    p.add_argument('--start',type=int,default=0)
    p.add_argument('--end',type=int,required=True)
    p.add_argument('--replay',action='store_true')
    a=p.parse_args()
    need(a.start%250==0 and a.end%250==0,'unaligned start')
    review([frame(a.source,y) for y in range(a.start,a.end+1,250)],a.out,a.replay)
