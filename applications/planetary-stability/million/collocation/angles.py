"""Annual diagnostic of the Neptune and Pluto resonance in the direct test.

The two angle formulas are independent numerical calculations. The annual
comparison with the interval tape pertains only to the overlapping years.
All results here are samples with no control over intermediate dates.
"""
from pathlib import Path
import argparse, json
import numpy as np
from review import ROOT, M, load, need, sha


def dot(a,b):
    return np.einsum('...k,...k->...',a,b)


def norm(x):return np.sqrt(dot(x,x))


def quantities(table):
    # The classical mean anomaly loses digits when Neptune approaches
    # a circular orbit. Use extended precision for both independent formulas.
    need(np.finfo(np.longdouble).nmant>=63,'extended arithmetic required')
    table=np.asarray(table,dtype=np.longdouble)
    q=table[:,22:28].reshape(-1,2,3)
    v=32*table[:,49:55].reshape(-1,2,3)
    g=np.array([np.longdouble(a.numerator)/np.longdouble(a.denominator) for a in
                (M[0]+m for m in M[-2:])])
    H=np.cross(q,v)
    h=H/norm(H)[:,:,None]
    N=np.cross([0.,0.,1.],h)
    r=norm(q)
    alpha=2/r-dot(v,v)/g
    evec=np.cross(v,H)/g[:,None]-q/r[:,:,None]
    e=norm(evec)
    need(np.all((e>0)&(e<1)&(alpha>0)&(h[:,:,2]>0)&(norm(N)>0)),'singular elements')
    # Classical elements from the node vector and eccentric anomaly.
    node=np.arctan2(N[:,:,1],N[:,:,0])
    omega=np.arctan2(dot(np.cross(N,evec),h),dot(N,evec))
    E=np.arctan2(dot(q,v)*np.sqrt(alpha/g),1-r*alpha)
    lam=node+omega+E-e*np.sin(E)
    phi=3*lam[:,1]-2*lam[:,0]-node[:,1]-omega[:,1]
    # Nonsingular complex longitude without dividing by the eccentricity
    # of Neptune. Rotate each orbital plane into the reference plane.
    def flat(x):
        return x[:,:,0]+1j*x[:,:,1]-(h[:,:,0]+1j*h[:,:,1])*x[:,:,2]/(1+h[:,:,2])
    z=flat(evec)
    u=dot(q,v)*np.sqrt(alpha/g)
    f=alpha*flat(q)+(1+1j*u/(1+np.sqrt(1-e*e)))*z
    unit=f*np.exp(-1j*u)
    ratio=unit[:,1]*unit[:,0].conjugate()
    peri=z[:,1]/e[:,1]
    phase=ratio**2*unit[:,1]*peri.conjugate()
    om=peri*(N[:,1,0]-1j*N[:,1,1])/norm(N)[:,1]
    residual=np.maximum(abs(np.exp(1j*phi)-phase),abs(np.exp(1j*omega[:,1])-om))
    need(np.all(residual<2e-11),'independent longitude check')
    lon=np.arctan2(q[:,:,1],q[:,:,0])
    delta=abs(np.angle(np.exp(1j*(lon[:,1]-lon[:,0]))))
    gap=(1-e[:,1])/alpha[:,1]-(1+e[:,0])/alpha[:,0]
    return np.column_stack((phase.imag,phase.real,om.real,np.degrees(np.angle(phase))%360,
        np.degrees(np.angle(om))%360,r[:,1]-r[:,0],np.degrees(delta),norm(q[:,1]-q[:,0]),
        gap,e,np.degrees(np.arccos(h[:,:,2])),residual)).astype(np.float64)


def dates(x,barrier):
    idx=np.flatnonzero(abs(x)>barrier)
    s=np.sign(x[idx])
    return [[int(idx[j]),int(s[j])] for j in np.flatnonzero(np.r_[True,s[1:]!=s[:-1]])] if len(idx) else []


def prefix(data,d):
    for line in (d/'outputs.sha256').read_text().splitlines():
        h,f=line.split('  ',1)
        need(sha(ROOT/f)==h,'changed tape')
    meta=json.loads((d/'meta.json').read_bytes())
    n=meta['count']
    need(n==meta['years']+1<=len(data) and meta['keys']==['sin_phi','cos_phi','cos_omega']
         and meta['step']==1 and meta['scale']==1<<30 and meta['right_slack']==2,'unexpected tape')
    records=np.fromfile(d/'samples.bin',dtype='<i4').reshape(n,3)
    x=data[:n,:3]*meta['scale']
    # Numerical values very near a quantization edge can be just outside.
    miss=np.maximum(records-x,x-(records+2)).max(axis=0)/meta['scale']
    need(np.all(miss<1e-10),'gross disagreement with the interval tape')
    history=ROOT/'audit'/('report'+str(n-1))/'swings.json'
    other=json.loads(history.read_bytes())
    swings=dates(data[:n,0],7/8)
    signs=dates(data[:n,5],0.)
    need(swings==other['large_swings'] and signs==other['radial_signs'],'different witnesses')
    return dict(count=n,tape=sha(d/'outputs.sha256'),witnesses=sha(history),
                max_outside=np.maximum(miss,0).tolist(),
                all_three_inside=int(np.count_nonzero(((records<=x)&(x<=records+2)).all(axis=1))),
                matching_annual_switches=len(signs)-1,matching_libration_markers=len(swings))


def analyze(annual,events):
    x=np.concatenate([quantities(annual[i:i+10000]) for i in range(0,len(annual),10000)])
    need(np.isfinite(x).all(),'invalid element')
    labels=['sin_phi','cos_phi','cos_omega','phi_degrees','omega_degrees','radial_gap_AU',
            'longitude_gap_degrees','distance_AU','perihelion_minus_aphelion_AU',
            'e_N','e_P','inclination_N_degrees','inclination_P_degrees','formula_difference']
    def band(y):
        return dict(low=float(y.min()),high=float(y.max()),first_low=int(y.argmin()),
                    first_high=int(y.argmax()))
    switches=dates(x[:,5],0.)
    swings=dates(x[:,0],7/8)
    year=np.floor_divide(events[:,0].astype(int)-1,256)
    n=np.bincount(year,minlength=len(x)-1)
    need(np.array_equal(np.flatnonzero(n%2)+1,[i for i,_ in switches[1:]]),'wrong annual parity')
    extra=[[int(k),int(n[k])] for k in np.flatnonzero(n>1)]
    inside=x[:,5]<0
    when=np.flatnonzero(inside)
    k=int(when[np.argmin(x[inside,6])]) if len(when) else None
    bins={}
    for i in range(0,len(x)-1,50000):
        j=min(i+50000,len(x)-1)
        g=x[i:j+1]
        bins[str(i)]=dict(through=j,tick_changes=int(n[i:j].sum()),sign_changes=int((n[i:j]%2).sum()),
            low_phi_deg=float(g[:,3].min()),high_phi_deg=float(g[:,3].max()),
            low_omega_deg=float(g[:,4].min()),high_omega_deg=float(g[:,4].max()),
            min_radial_gap_AU=float(g[:,5].min()),min_distance_AU=float(g[:,7].min()),
            e_P=[float(g[:,10].min()),float(g[:,10].max())])
    doc=dict(records=len(x),bands={k:band(x[:,j]) for j,k in enumerate(labels)},
             marker=0.875,large_swings=swings,full_swings=max(0,(len(swings)-1)//2),
             annual_order_changes=len(switches)-1,subannual_order_changes=len(events),
             repeated_years=extra,last_change_right_date=float(events[-1,0]/256) if len(events) else None,
             annual_inside=len(when),last_inside=int(when[-1]) if len(when) else None,
             minimum_longitude_gap_while_inside_deg=float(x[k,6]) if k is not None else None,minimum_year=k,
             windows=bins)
    return doc,x


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('run',type=Path)
    parser.add_argument('--tape',type=Path,help='optional archived interval observations')
    parser.add_argument('--out',type=Path,required=True)
    a=parser.parse_args()
    src,annual,_,_,events=load(a.run)
    doc,x=analyze(annual,events)
    ref=prefix(x,a.tape) if a.tape else None
    result=dict(type='numerical annual elements only',first=0,last=src['years'],
        diagnostic=sha(Path(__file__)),direct=sha(a.run/'result.json'),external=ref,**doc)
    with a.out.open('x') as out:json.dump(result,out,indent=2,allow_nan=False);out.write('\n')
    print({k:v for k,v in result.items() if k not in ('windows','large_swings','bands')})
    print({k:doc['bands'][k] for k in ('phi_degrees','omega_degrees','formula_difference')})


if __name__=='__main__':main()
