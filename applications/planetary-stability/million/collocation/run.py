"""Advance the ten-body collocation test without resets at any date."""
from build import *
import argparse,time,resource


def run(d,years,check):
    need(years>0 and years<=1000000 and years%250==0,'use whole multiples of 250 years')
    d.mkdir(exist_ok=False,parents=True)
    identity=verify()
    checks=json.loads((check/'result.json').read_text())
    need(checks['build']==identity and checks['checks'][-1]['steps_per_year']==256 and
         checks['checks'][-1]['iteration_counts']==[6,5],'complete the calibration first')
    prog=OUT/'direct'
    args=[str(prog.relative_to(ROOT)),str(d.resolve().relative_to(ROOT)),str(years),'256','6','5']
    info=dict(model='SS9-1969',method='8-stage direct Gauss collocation',
              evidence='floating point without outward rounding',build=identity,
              source=sha(Path(__file__)),tests=sha(check/'result.json'),years=years,
              resets=0,frequency=256,nodes=8,command=args)
    (d/'start.json').write_text(json.dumps(info,indent=2)+'\n')
    t=time.monotonic()
    with (d/'progress.log').open('x') as out:
        subprocess.run(args,cwd=ROOT,stdout=out,check=True)
    elapsed=time.monotonic()-t
    use=resource.getrusage(resource.RUSAGE_CHILDREN)
    need(verify()==identity and sha(Path(__file__))==info['source'],'changed during run')
    files={p.name:sha(p) for p in d.iterdir()}
    data=dict(through=years,frequency=256,steps=years*256,files=files,wall_seconds=elapsed,
              cpu_seconds=use.ru_utime+use.ru_stime)
    (d/'result.json').write_text(json.dumps(data,indent=2)+'\n')
    print(json.dumps(data))


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('checks',type=Path)
    a.add_argument('years',type=int)
    a.add_argument('out',type=Path)
    args=a.parse_args()
    run(args.out,args.years,args.checks)
