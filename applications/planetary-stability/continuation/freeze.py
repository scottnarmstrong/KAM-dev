"""Freeze a whole-checkpoint prefix of an adaptive continuation.

Leave the original target in the header and do not write an END, exit
status or synthetic timing data. Recheck against the longer run at any
time, including after its full production audit.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import tempfile
from chain import (ROOT, DUAL, FRAME, REC, check, checkpoint, dependencies, parallel_dependencies,
                   check_manifest, prepare, proposal, read, rel, sha, records)


def digest(x):
    return sha256(x).hexdigest()


def extract(paths, y):
    p = paths[-1]
    root = paths[-2]
    inv = json.loads((p/'invocation.json').read_bytes())
    files = check_manifest(p/'source.sha256')
    exe = DUAL
    a = int(Path(inv['start']).stem[1:])
    c = inv['through']
    check(inv['scheme']=='SS9A' and inv['engine']=='dual' and 0<a<y<c and
          (y-a)%250==0 and (c-a)%250==0,'use a proper 250-year boundary in a dual segment')
    check(inv['arguments']==[rel(exe),rel(FRAME),str(c-a),'25','250',rel(p),inv['start']],
          'recorded invocation')
    check({*dependencies('SS9A'),*parallel_dependencies(),ROOT/'continuation/extend.py',
           ROOT/'continuation/chain.py',ROOT/inv['start']}<=files,'missing source manifest entry')
    lhs = checkpoint(root,a)
    rhs = checkpoint(p,a)
    check((ROOT/inv['start']).read_bytes()==rhs,'recorded start')
    if 'basis' in inv:
        old,basis = ROOT/inv['original'],ROOT/inv['basis']
        check(old==root/f't{a}.bin' and {old,basis,p/'join/join.json',ROOT/'validate/rebase.py'}<=files,
              'basis provenance')
        new,j = proposal(lhs,basis)
        check(new==rhs and json.loads((p/'join/join.json').read_bytes())==
              json.loads(json.dumps(j,default=str)),'rebase check')
    else:
        check(lhs==rhs,'join without change of basis')
    with (p/'run.log').open('rb') as f:
        header = f.readline()
        check(header==f'SS9A 1 128 66 36 {128*a} {128*c}\n'.encode(),'original target')
        rows = [f.readline() for _ in range((y-a)//25*4)]
        check(all(r.endswith(b'\n') for r in rows) and
              f.readline().startswith(f'BLOCK {y*128} '.encode()),'need a completed following block')
    with (p/'timing.log').open('rb') as f:
        timing = [f.readline() for _ in range((y-a)//25)]
        check(all(r.startswith(f'{a+25*(i+1)} years | '.encode()) and r.endswith(b'\n')
                  for i,r in enumerate(timing)),'progress records')
    with (p/'annual.bin').open('rb') as f:
        annual = f.read(REC.size*(1+y-a))
    check(len(annual)==REC.size*(1+y-a),'annual prefix size')
    entries = {'run.log':header+b''.join(rows),'annual.bin':annual,'timing.log':b''.join(timing),
               'source.sha256':(p/'source.sha256').read_bytes(),
               'invocation.json':(p/'invocation.json').read_bytes()}
    for t in range(a,y+1,250):
        entries[f't{t}.bin'] = checkpoint(p,t)
    return entries


def inspect(sources, d, y, create=False):
    base,_ = prepare(sources[:-1],production=True)
    entries = extract(sources,y)
    index = dict(sources=[rel(s) for s in sources],through=y,
                 prior=[g[-1] for g in base],sha256={k:digest(x) for k,x in entries.items()})
    entries['prefix.json'] = (json.dumps(index,indent=2,sort_keys=True)+'\n').encode()
    if create:
        for name,value in entries.items():
            with (d/name).open('xb') as f:
                f.write(value)
    check(set(d.iterdir())=={d/n for n in entries} and
          all((d/k).read_bytes()==x for k,x in entries.items()),'frozen bytes changed')
    paths = [*sources[:-1],d]
    groups,_ = prepare(paths,prefix=True)
    last = groups[-1][-1]
    check(not last['complete'] and last['through']==y and
          all(r['end']-r['start']==3200 for r in groups[-1][3]),'prefix end and cadence')
    check(sum(1 for _ in records(paths,[g[-1] for g in groups]))==y+1,'all years')
    print(y,'years,',len(groups[-1][3]),'added blocks,',len(entries)-6,'checkpoints,',
          'log SHA-256',last['digest'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('paths',nargs='+',type=Path)
    parser.add_argument('--through',type=int,required=True)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--recheck',action='store_true')
    a = parser.parse_args()
    check(len(a.paths)>=2,'supply all segments in order')
    paths = [x.resolve() for x in a.paths]
    d = a.out.resolve()
    if a.recheck:
        inspect(paths,d,a.through)
    else:
        check(not d.exists(),'use a new folder')
        with tempfile.TemporaryDirectory(dir=d.parent) as scratch:
            current = Path(scratch)/d.name
            current.mkdir()
            inspect(paths,current,a.through,True)
            current.rename(d)


if __name__=='__main__':
    main()
