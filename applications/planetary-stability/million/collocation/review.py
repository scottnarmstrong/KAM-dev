"""Audit clocks, observables and continuous-run comparisons in the direct test.

These are floating point diagnostics. They can identify disagreements between
the two numerical trajectories, not bound the error from the exact solution.
"""
from build import *
import numpy as np
from itertools import combinations
from fractions import Fraction as R
from model import NAMES
import argparse,re

N=74
PAIRS=[(0,j) for j in range(1,10)]+list(combinations(range(1,10),2))
REFERENCES=np.array([.387,.723,1.,1.524,5.203,9.553,19.220,30.115,39.485])
FLOOR=np.array([.27,.67,.93,1.24,4.6,8,17,28,27]+[.14]*35+[13.])
CAP=np.array([.51,.78,1.08,1.80,5.9,11,22,32,52]+[86.]*36)
LABELS=[NAMES[i]+' / '+NAMES[j] for i,j in PAIRS]+[s+v for s in
        ('reference / a ','eccentricity ','specific angular momentum z ') for v in NAMES[1:]]+[
        'Pluto r² − Neptune r²','maximum component velocity / 32']


def load(d):
    data=json.loads((d/'result.json').read_bytes())
    end=data['through']
    f=data['frequency']
    src=json.loads((d/'start.json').read_bytes())
    need(src['build']==verify() and src['source']==sha(HERE/'run.py') and src['resets']==0 and
         src['command'][2:]==[str(end),'256','6','5'] and f==256 and end==src['years'] and
         src['model']=='SS9-1969' and end*f==data['steps'],'run parameters')
    need(set(data['files'])=={'annual.f64','extrema.f64','events.f64','inertial.f64',
                              'progress.log','start.json'},'missing data')
    for s,h in data['files'].items():need(sha(d/s)==h,'changed '+s)
    def table(name,k,rows):
        p=d/(name+'.f64')
        need(p.stat().st_size==k*rows*8,'length '+name)
        a=np.memmap(p,mode='r',dtype='<f8',shape=(rows,k))
        for i in range(0,len(a),8192):need(np.isfinite(a[i:i+8192]).all(),'nonfinite '+name)
        return a
    track=table('annual',55,end+1)
    knots=table('inertial',121,end//250+1)
    blocks=table('extrema',2+4*N,end//25)
    for a,step in [(track,1),(knots,250),(blocks,25)]:
        need(np.array_equal(a[:,0],np.arange(step if step==25 else 0,end+1,step)*f),'clock')
    lo,hi,first,last=np.split(blocks[:,2:],4,axis=1)
    need((lo<=hi).all() and (lo[:,:45]>0).all() and (lo[:,54:63]>-1e-14).all(),'ranges')
    left=np.r_[-1,blocks[:-1,0]]
    for t in (first,last):
        need(np.all((left[:,None]<t)&(t<=blocks[:,:1])&(np.floor(t)==t)),'time outside block')
    events=np.fromfile(d/'events.f64',dtype='<f8').reshape(-1,3)
    y=events[:,0]
    need(((y>=1)&(y<=end*f)&(y==np.floor(y))).all() and (np.diff(y)>0).all() and
         (events[:,1]*events[:,2]<0).all() and (events[1:,1]*events[:-1,2]>0).all(),'events')
    need(np.array_equal(blocks[:,1],np.bincount(np.searchsorted(blocks[:,0],y),minlength=len(blocks))),
         'incorrect event counts')
    return src,track,knots,blocks,events


def observables(y):
    g=np.array(list(map(float,M)))
    p=y[:,1:28].reshape(-1,9,3)
    v=32*y[:,28:55].reshape(-1,9,3)
    mu=g[0]+g[1:]
    sq=np.sum(p*p,axis=2)
    d=np.stack([np.sum((p[:,i-1]-p[:,j-1])**2,axis=1) for i,j in PAIRS[9:]],axis=1)
    ax=2/np.sqrt(sq)-np.sum(v*v,axis=2)/mu
    ang=np.cross(p,v)
    ev=np.cross(v,ang)/mu[:,None]-p/np.sqrt(sq)[:,:,None]
    return np.column_stack((sq,d,ax*REFERENCES,np.sum(ev*ev,axis=2),ang[:,:,2],
                            sq[:,8]-sq[:,7],np.max(abs(v),axis=(1,2))/32))


def integrals(knots):
    # Reconstitute both binary64 parts before computing the invariants.
    g=np.array([np.longdouble(a.numerator)/np.longdouble(a.denominator) for a in M])
    a=knots[:,1:].astype(np.longdouble).reshape(-1,2,10,3,2).sum(axis=-1)
    cm=(a*g[None,None,:,None]).sum(axis=2)/g.sum()
    q,v=a[:,0],a[:,1]
    j=np.sum(np.cross(q,v)*g[:,None],axis=1)
    energy=np.sum(v*v*g[:,None],axis=(1,2))/2
    for i,k in PAIRS:
        energy-=g[i]*g[k]/np.sqrt(np.sum((q[:,i]-q[:,k])**2,axis=1))
    return dict(relative_energy=float(abs(energy/energy[0]-1).max()),
                angular_momentum=float(np.linalg.norm(j-j[0],axis=1).max()/np.linalg.norm(j[0])),
                center_position_AU=float(abs(cm[:,0]).max()),center_speed_AUyr=float(abs(cm[:,1]).max()))


def analyze(d):
    src,track,knots,blocks,events=load(d)
    f=src['frequency']
    lo,hi,first,last=np.split(blocks[:,2:],4,axis=1)
    h=knots[:,1::2].reshape(-1,2,10,3)
    hv=(h[:,:,1:]-h[:,:,:1]).reshape(-1,54)
    hv[:,27:]/=32
    need(np.array_equal(hv,track[::250,1:]),'annual and inertial coordinates disagree')
    for i in range(0,len(track),4096):
        w=track[i:i+4096]
        j=np.searchsorted(blocks[:,0],w[:,0])
        x=observables(w)
        need(np.all(np.logical_and(lo[j]-3e-11<=x,x<=hi[j]+3e-11)),
             'annual point outside recorded interval')
        flip=np.searchsorted(events[:,0],w[:,0],side='right')%2==1
        need(np.array_equal(x[:,72]>0,np.logical_xor(observables(track[:1])[0,72]>0,flip)),
             'incorrect annual radius ordering')
    def at(v,i):
        if i<45 or 54<=i<63:return float(np.sqrt(max(0.,v)))
        return float(v)
    def interval(i):
        j=lo[:,i].argmin()
        k=hi[:,i].argmax()
        return dict(low=at(lo[j,i],i),high=at(hi[k,i],i),first_low_year=first[j,i]/f,
                    first_high_year=last[k,i]/f)
    lines=(d/'progress.log').read_text().splitlines()
    need([int(s.split()[0]) for s in lines]==[*range(1000,src['years'],1000),src['years']] and
         int(lines[-1].split()[3])==len(events),'log dates or counts')
    minima,highs=lo.min(axis=0),hi.max(axis=0)
    tracks=[dict(body=name,reference_AU=ref,minimum_AU=float(ref/b),maximum_AU=float(ref/a),
                 min_relative=float(1/b),max_relative=float(1/a))
            for name,ref,a,b in zip(NAMES[1:],REFERENCES,minima[45:54],highs[45:54],strict=True)]
    s=np.sqrt(minima[:45]);u=np.sqrt(highs[:45])
    tight=int(np.argmin(np.r_[s-FLOOR,CAP-u]))
    near=int(np.argmin(s[9:]))+9
    return dict(model=src['model'],source=sha(d/'result.json'),diagnostic=sha(Path(__file__)),
        type='uninterrupted numerical trajectory, sampled values only',start=0,through=src['years'],
        samples=len(track),knots=len(knots),ticks=src['years']*f,observations=src['years']*f+1,
        ticks_per_year=f,blocks=len(blocks),min_inner_AU=float(s[:9].min()),
        nearest_pair=LABELS[near],min_pair_AU=float(s[near]),np_min_AU=float(s[44]),
        np_min_year=interval(44)['first_low_year'],outermost_AU=float(u[:9].max()),
        margin_AU=float(np.r_[s-FLOOR,CAP-u][tight]),constraint=LABELS[tight%45],
        side='lower' if tight<45 else 'upper',axis_tests=tracks,
        maximum_reference_over_axis_deviation=float(max(max(highs[45:54]-1),max(1-minima[45:54]))),
        maximum_axis_over_reference_deviation=max(max(1-s['min_relative'],s['max_relative']-1)
                                                   for s in tracks),
        all_radii_in_bands=bool(np.all((FLOOR<s)&(u<CAP))),
        all_energies_in_test_range=bool(np.all((.98<=minima[45:54])&(highs[45:54]<=1.02))),
        all_prograde=bool((minima[63:72]>0).all()),radial_switches=len(events),
        invariant_drift_at_250_year_intervals=integrals(knots),
        maximum_local_step_comparison_scaled=max(float(s.split()[7]) for s in lines),
        maximum_local_iteration_comparison_scaled=max(float(s.split()[5]) for s in lines),
        records={s:interval(i) for i,s in enumerate(LABELS)})


def external(d,through):
    """Compare every annual point and checkpoint with completed integer data."""
    src,track,knots,blocks,events=load(d)
    need(through%250==0 and 0<through<=src['years'],'expected complete blocks')
    r=ROOT/'results'
    segments=[(0,125000,r/'main'),(125000,150000,r/'to150000')]
    segments.extend((stop-50000,stop,r/f'to{stop}') for stop in range(200000,through+50000,50000))
    refs={}
    yearly=np.empty((through+1,2))
    exact=[]
    for a,z,base in segments:
        if a>=through:break
        end=min(z,through)
        obs=base/'annual.bin'
        w=np.fromfile(obs,dtype='<i8',count=(end-a+1)*55).reshape(-1,55)
        need(np.array_equal(w[:,0],np.arange(a,end+1)),'archive annual grid')
        refs[str(obs.relative_to(ROOT))]=hashlib.sha256(w.tobytes()).hexdigest()
        for i in range(a,end+1,4096):
            j=min(i+4096,end+1)
            err=abs(track[i:j,1:]-w[i-a:j-a,1:]*2.**-56)
            yearly[i:j,0]=err[:,:27].max(axis=1)
            yearly[i:j,1]=err[:,27:].max(axis=1)*32
        # Compare the dyadics exactly before converting the differences to decimals.
        for t in range(a if a==0 else a+250,end+1,250):
            k=knots[t//250]
            source=base/f't{t}.bin'
            raw=source.read_bytes()
            need(raw[:16]==b'SS901'+bytes(3)+(128*t).to_bytes(8,'little') and len(raw)==47968,
                 'integer checkpoint '+str(t))
            refs[str(source.relative_to(ROOT))]=hashlib.sha256(raw).hexdigest()
            fr=k[1:].reshape(2,10,3,2)
            maxerr=[R(0),R(0)]
            for j in range(54):
                b=j//27
                star=fr[b,0,j%3]
                q=fr[b,1+(j%27)//3,j%3]
                direct=R(float(q[0]))+R(float(q[1]))-R(float(star[0]))-R(float(star[1]))
                val=int.from_bytes(raw[16+24*j:40+24*j],'little',signed=True)
                err=abs(direct-R(val,1<<(160-5*b)))
                maxerr[b]=max(maxerr[b],err)
            exact.append([t,*map(float,maxerr)])
    need(exact and len(exact)==through//250+1 and exact[-1][0]==through,'missing dates')
    v=np.array(exact)
    return dict(survey=sha(d/'result.json'),diagnostic=sha(Path(__file__)),
                through=through,years=len(yearly),knots=len(exact),archive=refs,
                max_annual_position_difference_AU=yearly[:,0].max(),
                max_annual_velocity_difference_AUyr=yearly[:,1].max(),
                max_checkpoint_position_difference_AU=v[:,1].max(),
                max_checkpoint_velocity_difference_AUyr=v[:,2].max(),
                checkpoint_errors=exact)


def compare(d,survey):
    """Compare common times with the separate Jacobi-coordinate integration."""
    src,track,knots,blocks,events=load(d)
    a=json.loads((survey/'start.json').read_bytes())
    doc=json.loads((survey/'result.json').read_bytes())
    for name in ['orbit.f64','ranges.f64','switches.f64']:
        need(doc['data'][name]==sha(survey/name),'changed comparison sample')
    first=a['start']
    last=a['through']
    f=a['frequency']
    need(0<=first<last<=src['years'] and f==128 and first%25==last%25==0,'coverage')
    other=np.memmap(survey/'orbit.f64',mode='r',dtype='<f8').reshape(-1,55)
    same=track[first:last+1:5]
    need(np.array_equal(same[:,0],other[:,0]*2),'common sample dates')
    diff=abs(same[:,1:]-other[:,1:])
    def worst(scores,factor=1):
        peak=scores.max(axis=1)*factor
        i=int(peak.argmax())
        return dict(year=int(same[i,0]/256),maximum=peak[i])
    switches=np.fromfile(survey/'switches.f64',dtype='<f8').reshape(-1,3)
    ix=(events[:,0]>first*256)&(events[:,0]<=last*256)
    direct=events[ix]
    change_count_agrees=len(direct)==len(switches)
    result=dict(source=sha(d/'result.json'),reference=sha(survey/'result.json'),start=first,
                through=last,common_points=len(same),position_AU=worst(diff[:,:27]),
                velocity_AUyr=worst(diff[:,27:],32),
                at_last_year=dict(position_AU=max(diff[-1,:27]),velocity_AUyr=32*max(diff[-1,27:])),
                components=[dict(body=NAMES[i+1],position_AU=worst(diff[:,3*i:3*i+3]),
                                 velocity_AUyr=worst(diff[:,27+3*i:30+3*i],32)) for i in range(9)],
                direct_switches=len(direct),comparison_switches=len(switches),
                counts_agree=change_count_agrees)
    if change_count_agrees:
        result.update(directions_agree=bool(np.all(direct[:,1]*switches[:,1]>0)),
                      max_right_endpoint_difference_days=365.25*np.max(abs(direct[:,0]-switches[:,0]*2),
                                                                     initial=0)/256)
    # The direct trajectory has twice as many samples in each 25-year block.
    xlo,xhi,_,_=np.split(blocks[first//25:last//25,2:],4,axis=1)
    y=np.fromfile(survey/'ranges.f64',dtype='<f8').reshape(-1,258)
    need(np.array_equal(blocks[first//25:last//25,0],2*y[:,0]),'25-year dates')
    delta_low=np.sqrt(xlo[:,:45])+y[:,2:47]
    delta_high=y[:,130:175]-np.sqrt(xhi[:,:45])
    result.update(maximum_finer_grid_shortfall_AU=max(delta_low.max(),delta_high.max()),
                  largest_change_of_block_extremum_AU=max(abs(delta_low).max(),abs(delta_high).max()))
    return result


if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('run',type=Path)
    p=args.add_mutually_exclusive_group()
    p.add_argument('--integer',type=int)
    p.add_argument('--survey',type=Path)
    args.add_argument('--out',type=Path,required=True)
    opt=args.parse_args()
    if opt.integer:data=external(opt.run,opt.integer)
    elif opt.survey:data=compare(opt.run,opt.survey)
    else:data=analyze(opt.run)
    with opt.out.open('x') as out:json.dump(data,out,indent=2,allow_nan=False);out.write('\n')
    print(json.dumps({k:v for k,v in data.items() if k not in
                      ['records','axis_tests','components','archive','checkpoint_errors']}))
