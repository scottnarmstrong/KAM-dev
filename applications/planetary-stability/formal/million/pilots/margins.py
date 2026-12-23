"""Report the most strained acceptance tests on a chosen set of inputs.

The compiled Lean checker still decides the entire predicate separately.
These figures describe the arithmetic on specific proposals. Estimated
frequencies of failure cannot be deduced from this biased sample.
"""
import tempfile
from pathlib import Path
from collections import defaultdict

HERE=Path(__file__).parent.resolve()
NAMES=['start_forward','start_inverse','start_product','end_forward','end_inverse','end_product',
       'acceleration','radial_sun','radial_pair','tidal_sun','tidal_pair','lower_squared',
       'upper_squared','radial_weight_variation','frame_variation','linearized_acceleration']


def report(z,files,dest,group):
    b=z.b
    dest.mkdir(parents=True,exist_ok=False)
    template=HERE/'Margins.lean'
    src=template.read_text()
    raw=[]
    cpu=0.
    lean=b.toolchain()[0]
    for k in range(0,len(files),group):
        subset=files[k:k+group]
        with tempfile.TemporaryDirectory(dir=dest) as tmp:
            d=Path(tmp)
            code=src+'\n#eval do\n'
            for i,(r,f) in enumerate(subset):
                data,val=z.data_row(f,r['duration'],r['trim'])
                z.need(data==r,'proposal differs from the accepted one '+str(f))
                (d/f'p{i}').write_bytes(val)
                code+=f'  SS9L.Margins.test "p{i}"\n'
            log,stats=b.compile_module(lean,d,'Margins',code,{},True)
            cpu+=stats['cpu']
            (dest/f'batch{k}.log').write_text(log)
            (dest/f'batch{k}.lean').write_text(code)
            lines=iter(log.splitlines())
            for i,(r,f) in enumerate(subset):
                time=0
                for j in range(r['count']):
                    name,off,width,*q=next(lines).split()
                    z.need(name==f'p{i}' and int(off)==time and int(width) in (1,2),'unexpected step')
                    val=dict(zip(NAMES,map(int,q),strict=True))
                    raw.append(dict(case=r['file'],half_tick=r['lo']*2+time,ticks_256=int(width),
                                    ppb=val,proposal=r['hint']))
                    time+=int(width)
                z.need(time==2*r['duration'],'incorrect duration')
            z.need(next(lines,None)==None,'unexpected results')
        print('inspected',min(len(files),k+group),'of',len(files),'cpu',round(cpu,2),flush=True)
    b.dump(dest/'measurements.json',raw)
    rec=dict(type='ratios rounded up in parts per billion, individual arithmetic tests',
             source=z.sha(template),engine=z.sha(b.LIB),points=len(files),steps=len(raw),
             log=z.sha(dest/'measurements.json'),maxima={})
    for key in NAMES:
        worst=max(raw,key=lambda v:v['ppb'][key])
        fraction=worst['ppb'][key]/10**9
        rec['maxima'][key]=dict(fraction=fraction,year=worst['half_tick']/256,file=worst['case'])
        print(key,fraction,worst['case'])
    b.dump(dest/'summary.json',rec)
    z.need(max(v['fraction'] for v in rec['maxima'].values())<=1,'allowance exceeded')
    return rec
