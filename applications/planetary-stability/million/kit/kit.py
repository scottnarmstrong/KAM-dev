"""Tools for the two successive calculations of the same ten-body orbit.

No cluster or network operations. Folders and times in this module pertain
to the epoch trajectory only. Experimental local inputs never enter a plan.
"""
from pathlib import Path
import contextlib, itertools, json, os, re, shutil, subprocess, sys, tempfile, time


KIT = Path(__file__).resolve().parents[1]
ENGINE = KIT/'engine'
DATA = KIT/'data'
WORK = KIT/'work'
sys.path.insert(0,str(ENGINE/'formal/million'))
import grid as g

b,need,sha = g.b,g.need,g.sha
need(g.root==ENGINE,'run inside an unpacked kit')
TICK,HORIZON,CHANGE = g.TICK,g.LIMIT//g.TICK,g.SEAM//g.TICK
SPAN,LEAVES,WIDTH = 50000,25,16
SAVE = g.STRIDE//TICK
need(SAVE==250 and CHANGE%SPAN==0 and HORIZON%SPAN==0 and SPAN%SAVE==0 and SAVE%LEAVES==0,
     'incompatible calendar')


def read(file):
    return json.loads(file.read_bytes())


def at(year):
    return f't{year}.bin'


def check_state(f,year,digest):
    g.check_clock(f,year*TICK)
    need(sha(f)==digest,'changed starting data '+str(f))


@contextlib.contextmanager
def publish(dest):
    need(not dest.exists(),'destination exists '+str(dest))
    dest.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='.partial-',dir=dest.parent) as tmp:
        folder=Path(tmp)/'new'
        folder.mkdir()
        yield folder
        folder.rename(dest)


def stage(i):
    need(0<=i<HORIZON//SPAN,'stage must be between 0 and 19')
    return WORK/'proofs'/f'stage{i:02d}'


def layout(i):
    stage(i)
    return g.layout(i*SPAN*TICK,(i+1)*SPAN*TICK,TICK,WIDTH)


def part(i,level,slot):
    d=layout(i)
    need(0<=level<len(d.levels),'invalid level')
    count=LEAVES if level==0 else 1
    k=slot*count
    need(0<=k<d.levels[level],'invalid slot')
    return k,min(count,d.levels[level]-k)


def report(i):
    d=layout(i)
    return dict(stage=i,first_year=d.lo//TICK,through_year=d.hi//TICK,
                slots=[(d.levels[0]+LEAVES-1)//LEAVES,*d.levels[1:]],width=WIDTH,
                years_per_slot=LEAVES,uses_rebased_frame=d.lo>=g.SEAM)


def parse_log(folder,first,through):
    """Check completeness and dates. Only Lean tests the generated arithmetic."""
    lines=(folder/'run.log').read_text('ascii').splitlines()
    need(lines[0]==f'SS9A 1 {TICK} 66 36 {first*TICK} {through*TICK}' and
         lines[-1]==f'END {through*TICK}','incomplete continuation')
    y=first
    counts=[0,0]
    for k in range(1,len(lines)-1,4):
        rows=[s.split() for s in lines[k:k+4]]
        need([r[0] for r in rows]==['BLOCK','SQUARE','NODES','TAIL'] and
             [len(r) for r in rows]==[8,91,55,32],'invalid rows')
        for r in rows:
            need(all(re.fullmatch(r'-?[0-9]+',v) for v in r[1:]),'expected integer records')
        t,u,n,h,_,_,_=map(int,rows[0][1:])
        need(t==y*TICK and u==min(y+25,through)*TICK and
             h%2==0 and 0<=h<=2*(u-t) and n==u-t+h//2,'invalid block dates')
        counts[0]+=n
        counts[1]+=h
        y=u//TICK
    need(y==through,'missing blocks')
    need((folder/'timing.log').read_text().splitlines()[-1].startswith('ADAPT '),
         'missing generator statistics')
    return dict(steps=counts[0],half_steps=counts[1])


def advance(source,dest,first,through):
    need(CHANGE<=first<through<=HORIZON and through-first<=SAVE,'advance dates')
    g.check_clock(source,first*TICK)
    starter=sha(source)
    binary=KIT/'tools/advance'
    command=[binary,DATA/'frame.txt',str(through-first),'25',str(through-first),dest,source]
    need(sha(binary)==read(DATA/'identity.json')['generator'],'generator changed')
    start,cpu=time.monotonic(),b.usage()
    with (dest/'run.log').open('wb') as out,(dest/'timing.log').open('wb') as log:
        proc=subprocess.run(command,cwd=KIT,stdout=out,stderr=log)
    if proc.returncode:
        raise ValueError(f'continuation from {first} stopped ({proc.returncode})\n'+
                         (dest/'timing.log').read_text(errors='replace')[-1300:])
    end=dest/at(through)
    g.check_clock(end,through*TICK)
    check_state(dest/at(first),first,starter)
    check_state(source,first,starter)
    data=dict(first=first,through=through,source=starter,output=sha(end),
              log=sha(dest/'run.log'),timing=sha(dest/'timing.log'),
              generator=sha(binary),cpu=round(b.usage()-cpu,4),wall=round(time.monotonic()-start,4),
              **parse_log(dest,first,through))
    b.dump(dest/'record.json',data)
    return data


def seeds(through=None,generate=False):
    """Read the unique checkpoint sequence, retaining both frames at the common date."""
    identity=read(DATA/'identity.json')
    left,right={},{}
    stop=identity['through']
    need(CHANGE<=stop<=HORIZON and stop%SAVE==0 and identity['change']==CHANGE,'invalid coverage')
    need(sha(ENGINE/'engine.json')==identity['engine'] and
         sha(DATA/'frame.txt')==identity['frame'] and
         sha(KIT/'tools/advance')==identity['generator'],'changed resources')
    if identity['pilot']:
        need(stop==CHANGE and (through is None or through==CHANGE+SAVE),
             'the pilot allows only a single generator test to year 150250')
    if through is None:through=stop
    need(0<through<=HORIZON and through%SAVE==0,'use a multiple of 250 years up to 1000000')
    for key,starts,a,z in [('early',left,0,CHANGE),('later',right,CHANGE,stop)]:
        hashes=identity[key]
        dates=([0,CHANGE] if identity['pilot'] and key=='early' else range(a,z+1,SAVE))
        need(set(hashes)=={at(y) for y in dates},'incomplete '+key+' data')
        for y in dates:
            file=DATA/key/at(y)
            check_state(file,y,hashes[at(y)])
            starts[y]=file
    need(g.middle(left[CHANGE])==g.middle(right[CHANGE]),'different states at the basis change')
    for y in range(stop+SAVE,through+1,SAVE):
        a=y-SAVE
        source=right[a]
        dest=WORK/'inputs'/f'to{y}'
        if not dest.exists():
            need(generate,f'generate missing input with ./run prepare {through}')
            with publish(dest) as d:
                record=advance(source,d,a,y)
            print(json.dumps(record),flush=True)
        data=read(dest/'record.json')
        need(data['first']==a and data['through']==y and
             data['generator']==identity['generator'] and data['source']==sha(source) and
             data['log']==sha(dest/'run.log') and data['timing']==sha(dest/'timing.log'),
             'disconnected continuation '+str(y))
        check_state(dest/at(a),a,data['source'])
        check_state(dest/at(y),y,data['output'])
        result=parse_log(dest,a,y)
        need(all(data[k]==v for k,v in result.items()),'inconsistent steps')
        right[y]=dest/at(y)
    return left,right


def create(i):
    need(not read(DATA/'identity.json')['pilot'],'a sparse test kit cannot create a proof stage')
    d=layout(i)
    home=stage(i)
    early,later=seeds(d.hi//TICK)
    rows=early if d.lo<g.SEAM else later
    # Stage in one flat input directory so that file discovery is linear.
    with tempfile.TemporaryDirectory() as work:
        for index in g.indices(d):
            y=index*SAVE
            (Path(work)/at(y)).symlink_to(rows[y])
        if not home.exists():
            g.plan(home,d.lo,d.hi,d.unit,d.fanout,[Path(work)],early[CHANGE])
    return worker(i,True,reference=(early,later))


def worker(i,full,trim=True,reference=None):
    d=layout(i)
    w=g.worker(stage(i),None,full,trim)
    need(w.grid.describe()==d.describe(),'incorrect stage '+str(i))
    if full:
        early,later=reference or seeds(d.hi//TICK)
        src=early if d.lo<g.SEAM else later
        expect={str(k):sha(src[k*SAVE]) for k in g.indices(d)}
        if g.SEAM in (d.lo,d.hi):
            expect['handover']=sha(early[CHANGE])
        need(w.plan['checkpoints']==expect,'changed stage inputs')
    return w
