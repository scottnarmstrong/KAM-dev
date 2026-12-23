"""Build the portable, offline SS9-1969 million-year kit."""
from pathlib import Path
import argparse, gzip, hashlib, io, json, os, re, shutil, subprocess, sys, tarfile, tempfile

HERE=Path(__file__).parent.resolve()
ROOT=HERE.parents[1]
NAME='ss9-million'
sys.path.insert(0,str(ROOT/'million'))
import checkpoints as seeds


def build(engine,through,points,trials,d,starter=None,checkpoints=None,pilot=False):
    sys.path.insert(0,str(engine/'formal/million'))
    import grid as g
    from producer import CXX
    sha,need=g.sha,g.need
    need(engine.resolve()==g.root,'wrong engine import')
    signature=g.pin.verify()
    need(through in (150000,200000,250000),'use 150000, 200000 or 250000 precomputed years')
    need(not pilot or through==150000,'a pilot tests a 250-year advance from the frame change')
    need(not pilot or not starter,'a pilot cannot install a production starter')
    report_year=max(through,200000)
    audit=ROOT/f'reports/external-{report_year}.json'
    summary=json.loads(audit.read_bytes())
    need(summary['model']=='SS9-1969' and summary['years']==report_year and summary['production']
         and summary['complete'],'complete production record required')
    if not pilot:
        need(checkpoints is not None,'supply --checkpoints with every saved input')
        seeds.audit(checkpoints,through)
    net=seeds.read(seeds.SEEDS/'manifest.json')
    # The independent test states live outside the two proof chains.
    local_seeds={r['year']:r for r in net['records'] if r['origin']=='independent'}
    need(signature==sha(engine/'engine.json'),'wrong engine digest')
    def include(f,rel):
        p=d/rel
        p.parent.mkdir(parents=True,exist_ok=True)
        need(f.is_file() and not p.exists() and not f.is_symlink(),'unexpected file '+str(f))
        shutil.copyfile(f,p)
        need(sha(f)==sha(p),'changed while copying '+str(f))
        return p
    for name,h in json.loads((engine/'engine.json').read_bytes())['files'].items():
        need(re.fullmatch(r'[A-Za-z0-9._/-]+',name) and not name.startswith('/') and
             '..' not in name.split('/'),'unexpected path')
        need(sha(include(engine/name,'engine/'+name))==h,name)
    include(engine/'engine.json','engine/engine.json')
    for s in ('kit.py','conclusion.py','dispatch.py','compact.py','Annual.lean','implication.py'):include(HERE/s,'tools/'+s)
    include(HERE/'run','run')
    include(HERE/'README.md','README.md')
    include(ROOT/'formal/lakefile.toml','lakefile.toml')
    # Standalone continuation uses exactly the integer stepper in the portable
    # emitter. The arithmetic proof is computed by Lean from the output.
    cmd=CXX+['driver.cpp','-o',str(d/'tools/advance')]
    subprocess.run(cmd,cwd=engine/'formal/build/million/adaptive',check=True)
    identity=dict(engine=signature,through=through,change=150000,early={},later={},numerical={},
                  pilot=pilot,
                  frame=sha(include(ROOT/'inputs/frame.txt','data/frame.txt')),
                  model=sha(include(ROOT/'inputs/model.json','data/model.json')),
                  source_summary=sha(include(audit,'data/summary.json')),
                  generator=sha(d/'tools/advance'),command=cmd[:-1]+['advance'])
    def place(y,key,f):
        g.check_clock(f,y*g.TICK)
        s=f't{y}.bin'
        folder='independent' if key=='numerical' else key
        identity[key][s]=sha(include(f,'data/'+folder+'/'+s))
    for y in ([0,150000] if pilot else range(0,150001,250)):
        f=seeds.saved(checkpoints,'early',y)
        need(sha(f)==seeds.checkpoint('early',y),'changed initial checkpoint')
        place(y,'early',f)
    for y in range(150000,through+1,250):
        f=seeds.saved(checkpoints,'later',y)
        need(sha(f)==seeds.checkpoint('later',y),'changed continuation checkpoint')
        place(y,'later',f)
    need(g.middle(d/'data/early/t150000.bin')==g.middle(d/'data/later/t150000.bin'),
         'changed centre')
    if points:
        doc=json.loads((points/'cases.json').read_bytes())
        need(doc['type']=='independent dyadic initial conditions from numerical survey','case type')
        ids={v['tick']:v for v in doc['rows']}
        for y in trials:
            t=ids[y*g.TICK]
            f=points/'knots'/f't{y}.bin'
            need(y%250==0 and 150000<y<1000000 and t['sha256']==sha(f) and not t['terminal']
                 and points/t['file']==f,'bad numerical trial')
            place(y,'numerical',f)
        identity['trial_list_digest']=sha(points/'cases.json')
    else:
        for y in trials:
            need(y in local_seeds,'unsupported trial year')
            f=seeds.saved(checkpoints,'independent',y)
            need(sha(f)==local_seeds[y]['checkpoint_sha256'],'changed numerical seed')
            place(y,'numerical',f)
        if trials:identity['trial_list_digest']=net['cases_sha256']
    if starter:
        f=starter/'verified.json'
        info=json.loads(f.read_bytes())
        years=info['years']
        need(info['engine']==signature and years==info['native_decisions'] and
             type(years) is int and 25<=years<=250 and years%25==0,'wrong starter')
        rec={'record':sha(include(f,'data/starter/verified.json')),'years':years,'files':{}}
        for level,n in enumerate([years//25,years//16]):
            for i in range(n):
                f=f'level{level}/slot{i:05d}.xz'
                rec['files'][f]=sha(include(starter/'pack'/f,'data/starter/'+f))
        identity['starter']=rec
    g.b.dump(d/'data/identity.json',identity)
    need(g.pin.verify()==signature,'changed checker')
    return identity


def write(folder,path):
    files=sorted(p for p in folder.rglob('*') if p.is_file())
    checks=[]
    with path.open('xb') as f, gzip.GzipFile(filename='',fileobj=f,mode='wb',mtime=0,compresslevel=2) as gz:
        with tarfile.open(fileobj=gz,mode='w|',format=tarfile.PAX_FORMAT) as tar:
            for file in files+[None]:
                if file:
                    name=file.relative_to(folder).as_posix()
                    data=file.read_bytes()
                    checks.append(hashlib.sha256(data).hexdigest()+'  '+name+'\n')
                    exe=file.name in ('run','emit','propose','advance') or file.suffix=='.sh'
                else:
                    name='SHA256SUMS'
                    data=''.join(checks).encode()
                    exe=False
                meta=tarfile.TarInfo(NAME+'/'+name)
                meta.mode=0o700 if exe else 0o600
                meta.size=len(data)
                tar.addfile(meta,io.BytesIO(data))


def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('engine',type=Path)
    a.add_argument('through',type=int)
    a.add_argument('dest',type=Path)
    a.add_argument('--pilot',action='store_true',
                   help='only a sparse test kit, no production stages')
    a.add_argument('--checkpoints',type=Path,help='directory prepared with checkpoints.py')
    a.add_argument('--points',type=Path)
    a.add_argument('--starter',type=Path)
    a.add_argument('--trial',type=int,nargs='+',default=[])
    args=a.parse_args()
    path=args.dest.resolve()
    sha=path.with_name(path.name+'.sha256')
    if not path.name.endswith('.tar.gz') or path.exists() or sha.exists():
        a.error('use a new .tar.gz file')
    with tempfile.TemporaryDirectory(dir=path.parent) as tmp:
        folder=Path(tmp)/'kit'
        inputs=args.checkpoints.resolve() if args.checkpoints else Path(tmp)/'inputs'
        if not args.checkpoints and not args.pilot:
            a.error('production packaging requires --checkpoints')
        seeds.restore(inputs)
        h=build(args.engine.resolve(),args.through,args.points,args.trial,folder,args.starter,
                inputs,args.pilot)
        out=Path(tmp)/'out'
        write(folder,out)
        with out.open('rb') as file:
            digest=hashlib.file_digest(file,'sha256').hexdigest()
        out.rename(path)
    sha.write_text(digest+'  '+path.name+'\n')
    print(json.dumps(dict(engine=h['engine'],pilot=h['pilot'],latest_input=h['through'],
                          numerical=list(h['numerical']),
                          sha256=digest,bytes=path.stat().st_size)))

if __name__=='__main__':
    os.umask(0o077)
    main()
