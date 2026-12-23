"""Cross-check the native energy screen using only geometric envelopes.

This inference uses exact rational operations on given bounds. The measured
bounds for the numerical survey remain empirical. Rounding them outwards
does not validate the path from the epoch.
"""
from geometry import audit,NAMES,ROOT,sha,save,check,M
from fractions import Fraction as Q
import argparse,math,json,re
from pathlib import Path
import numpy as np

REFERENCE=(387,723,1000,1524,5203,9553,19220,30115,39485)


def check_table(path=ROOT/'formal/SS9L/SizeRead.lean'):
    s=path.read_text().split('def reference : Nat → Nat')[1].split('def component')[0]
    table=tuple(map(int,re.findall('=> (\\d+)',s)))
    check(table==REFERENCE,'different Lean reference values')
    return sha(path)


def sqrt_up(x):
    scale=10**18
    check(x>0,'velocity')
    q=x*scale**2
    r=Q(math.isqrt(q.numerator//q.denominator)+1,scale)
    check(x<=r*r,'square root')
    return r


def project(lo,hi):
    # For Jacobi position r_i and velocity u_i, let G_i be the sum of
    # gravity parameters from the Sun through body i inclusive. The
    # displacement of the interior centre from the Sun is
    # sum_{j<i} (g_j/G_j) r_j. Its velocity has the same weights.
    # Heliocentric alpha is therefore Jacobi 1/a plus a radius term, a
    # velocity term and a nonpositive term for the change of parameter.
    pad=Q(1,10**5)
    slack=Q(1,10**6)
    body={}
    total=M[0]
    qshift=vshift=Q(0)
    for k,(g,ref) in enumerate(zip(M[1:],REFERENCE,strict=True)):
        total+=g
        hel=M[0]+g
        r=Q(float(lo[k]))-pad
        a=Q(float(lo[k+45]))-pad
        b=Q(float(hi[k+45]))+pad
        e=Q(float(hi[k+54]))+slack
        check(r>0 and 0<a<=b and 0<e<1 and total>=hel>0,'elliptic inputs')
        near,far=a*(1-e),b*(1+e)
        speed=sqrt_up(total/a*(1+e)/(1-e))
        dr=2*qshift/(r*near)
        dv=(2*speed*vshift+vshift*vshift)/hel
        dm=speed**2*(1/hel-1/total)
        L=Q(ref,1000)*(1/b-dr-dv-dm)
        U=Q(ref,1000)*(1/a+dr+dv)
        body[NAMES[k+1]]=dict(reference_AU=ref/1000,inputs_Q=[str(x) for x in (r,a,b,e)],
             inverse_ratios_Q=[str(L),str(U)],ratio=[float(L),float(U)],
             solar_offset_AU=float(qshift),solar_speed_AUyr=float(vshift),
             within_2_percent=bool(Q(98,100)<L and U<Q(102,100)))
        qshift+=g/total*far
        vshift+=g/total*speed
    return body


def direct(states):
    q,v=states[:,1:28].reshape(-1,9,3),states[:,28:55].reshape(-1,9,3)
    mu=np.array([float((M[0]+g)/1024) for g in M[1:]])
    alpha=2/np.linalg.norm(q,axis=-1)-np.sum(v*v,axis=2)/mu
    return alpha*(np.asarray(REFERENCE)/1000)


def examine(d):
    (meta,g,k,b,u),(_,critical,_,lo,hi)=audit(d)
    ranges=project(lo,hi)
    worst=max((max(abs(q-1) for q in row['ratio']),name) for name,row in ranges.items())
    L,U=np.array([v['ratio'] for v in ranges.values()]).T
    m=-1
    for series in (g,k,u,*critical):
        a=direct(series)
        check(np.all((L<a)&(a<U)),'inconsistent with a stored point')
        j,col=np.unravel_index(abs(a-1).argmax(),a.shape)
        v=float(abs(a[j,col]-1))
        if v>m:
            m=v
            at=dict(body=NAMES[col+1],year=float(series[j,0]/meta['frequency']),deviation=m)
    return dict(test='abs(heliocentric inverse a × reference a - 1) <= 0.02',
        evidence='exact envelope implication for assumed inputs from a numerical survey',
        start=meta['start'],through=meta['through'],model=sha(ROOT/'inputs/model.json'),
        reference=check_table(),survey=sha(d/'result.json'),max_envelope=float(worst[0]),
        worst_body=worst[1],all_fit=all(r['within_2_percent'] for r in ranges.values()),
        largest_stored_deviation=at,values=ranges)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('d',type=Path)
    p.add_argument('--out',type=Path)
    a=p.parse_args()
    res=examine(a.d)
    if a.out:save(a.out,res)
    print(json.dumps({k:v for k,v in res.items() if k!='values'}))
