"""Replay the same full years from fixed SS9 checkpoints and compare all files."""
from pathlib import Path
import argparse,subprocess,re,hashlib,time,json,tempfile
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from chain import ROOT,FRAME,check,read,sha,check_manifest

def test(start,years,executables):
    a=int(start.stem[1:])
    expected=None;rows=[]
    for exe in executables:
        with tempfile.TemporaryDirectory(prefix='ss9-equivalence-') as name:
            folder=Path(name)
            cmd=['chrt','-i','0','nice','-n','19',str(exe.resolve()),str(FRAME),str(years),'1','1',name,str(start.resolve())]
            t=time.perf_counter()
            with (folder/'run.log').open('xb') as f:z=subprocess.run(cmd,stdout=f,stderr=subprocess.PIPE,check=True)
            dt=time.perf_counter()-t
            data,m=read(folder)
            check(m['start']==a and m['through']==a+years and m['scheme']=='SS9A','integration span')
            actual={p.name:sha(p) for p in sorted(folder.iterdir())}
            check(set(actual)=={'run.log','annual.bin'}|{f't{j}.bin' for j in range(a,a+years+1)},'checkpoint names')
            check(actual[start.name]==sha(start),'starting point')
            info=z.stderr.decode().splitlines()
            stats=info[-1]
            check(stats.startswith('ADAPT ') and len(info) in (years+1,years+2),'degree report')
            if expected is None:expected=(actual,stats)
            check(expected==(actual,stats),'unequal data from '+str(exe))
            if len(info)==years+2:
                p,u,v=map(int,re.fullmatch(r'DUAL (\d+) prepared (\d+) used (\d+) discarded',info[-2]).groups())
                check(p==u+v==128*years-1,'prediction accounting')
            rows.append(dict(executable=str(exe),sha256=sha(exe),elapsed_seconds=dt,
                ms_per_tick=dt*1000/(128*years),other=info[years:-1]))
    return dict(start=a,start_digest=sha(start),years=years,stats=stats,
         steps=sum(b['steps'] for b in data),half_steps=sum(b['half'] for b in data),runs=rows,files=actual)

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('inputs',type=Path,nargs='+')
    a.add_argument('--years',type=int,default=2)
    a.add_argument('--dual',type=Path,default=Path('build/dual'))
    a.add_argument('--also',type=Path,nargs='*',default=[])
    o=a.parse_args()
    for folder in [o.dual]+o.also:
        check(folder.resolve()/'run' in check_manifest(folder/'manifest.sha256'),'generated executable')
    exe=[Path('build/prune/run'),o.dual/'run',*(p/'run' for p in o.also)]
    for p in o.inputs:print(json.dumps(test(p,o.years,exe)),flush=True)
