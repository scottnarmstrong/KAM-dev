"""Read the flushed grid from an ongoing numerical survey without changing it."""
from geometry import FLOOR,CAP,DIST,values
from survey import *
from model import arrays,NAMES

def progress(d,comparison=None):
    info=json.loads((d/'start.json').read_text())
    first=info['start']
    freq=info['frequency']
    lines=(d/'progress.log').read_text().splitlines()
    last=next(s for s in reversed(lines) if s.endswith('us/tick'))
    y=int(last.split()[0])
    def fetch(name,size,rows):
        p=d/(name+'.f64')
        data=np.fromfile(p,dtype='<f8',count=size*rows).reshape(-1,size)
        check(np.isfinite(data).all() and len(data)==rows,'unexpected '+name+' prefix')
        return data
    b=fetch('blocks',15,(y-first)//25)
    check(np.array_equal(b[:,0],np.arange(first+25,y+1,25)*freq),'times')
    goal=info['through']
    rel=dict(start=first,through=y,remaining=goal-y,elapsed_cpu_seconds=float(last.split()[-3][:-1]))
    rel['wall_left_hours']=round((time.time()-(d/'start.json').stat().st_mtime)*(goal-y)/(y-first)/3600,2)
    for k,j in enumerate(b[:,1:8].argmax(axis=0)):
        rel[METRICS[k]]=[float(b[j,k+1]*SIGNS[k]),float(b[j,k+8]/freq)]
    # One reporting interval may be partially buffered.
    n=min((y-first)//25,(d/'ranges.f64').stat().st_size//(8*258))
    z=fetch('ranges',258,n)
    check(np.array_equal(z[:,0],b[:n,0]),'auxiliary times')
    lo,hi=-z[:,2:66].max(axis=0),z[:,130:194].max(axis=0)
    margins=np.r_[lo[:45]-FLOOR,CAP-hi[:45]]
    k=int(margins.argmin())
    _,q0,v0=arrays()
    initial=values(np.r_[q0.ravel(),v0.ravel()/32][None,:])[0,45:54]
    change=np.maximum(abs(lo[45:54]/initial-1),abs(hi[45:54]/initial-1))
    i=int(change.argmax())
    rel.update(ranges_through=first+25*n,minimum_margin=[DIST[k%45],'lower' if k<45 else 'upper',
                float(margins[k])],largest_axis_percent=[NAMES[i+1],float(change[i])*100],
                switches=int(z[:,1].sum()))
    if comparison:
        end=min(y,max(int(p.stem[1:]) for p in comparison.glob('t*.bin')))
        if end>first:
            g=fetch('orbit',55,(end-first)//5+1)
            f=np.fromfile(comparison/'annual.bin',dtype='<i8',count=55*(end-first+1)).reshape(-1,55)[::5]
            check(np.array_equal(f[:,0]*freq,g[:,0]),'inconsistent output grid')
            err=abs(g[:,1:]-f[:,1:]*2.**-56)
            rel.update(comparison=end,max_pos_AU=float(err[:,:27].max()),max_speed_AUyr=float(32*err[:,27:].max()))
    return rel

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('d',type=Path)
    p.add_argument('--compare',type=Path)
    a=p.parse_args()
    print(json.dumps(progress(a.d,a.compare)))
