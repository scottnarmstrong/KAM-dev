"""Continuous lower bounds for the distances between heliocentric Kepler ellipses.

All lengths in the calculation use the integrator's units. The two
instantaneous true anomalies are free and need not be the same as the
actual anomalies. The epoch at which both ellipses are formed is common.
"""
from pathlib import Path
from fractions import Fraction as R
from itertools import combinations
import argparse,json,sys
from report import NAMES,MASS,report,check,sqrtlo,sqrthi,up,down,to_float
from resonance import G,GI
from annual import records,coords
from interval import I,UNIT,cross,norm,dot

def shape(row,i):
    q,v=coords(row,i)
    h=cross(q,v)
    h2=dot(h,h)
    r=norm(q)
    e=tuple(a/GI[i]-b/r for a,b in zip(cross(v,h),q))
    return h,h2,h2/GI[i],e

def sample(row):
    hn,an,pn,en=shape(row,8)
    hp,ap,pp,ep=shape(row,9)
    b=cross(hp,hn)
    t=norm(b)
    s=t/(an*ap).sqrt()
    check(s.lo>0,'parallel planes at sample')
    d=tuple(x-y for x,y in zip(ep,en))
    k=dot(d,b)/t
    kabs=I(max(-k.lo,k.hi))
    d2=dot(d,d)-k.sq()
    check(d2.hi>=0,'orthogonal component')
    return pp-pn,kabs,s,I(d2.hi).sqrt()

def drifts(table,dist,names,dt):
    data={}
    def length(i,j):return dist[' / '.join(sorted([i,j],key=names.index))][0]
    for i in [8,9]:
        name=NAMES[i]
        z=table[name]
        r=z['r_AU'][1]
        a,A=z['a_AU']
        h=sqrtlo(G[i]*a*(1-z['e'][1]**2))
        H=sqrthi(G[i]*A)
        P=z['perturbation']
        s=z['sin_i_max']
        normal=0
        # The normal projection of q_j - q_i equals that of q_j.
        # Direct and indirect contributions have opposite signs.
        for other in names[1:]:
            if name==other:continue
            u=table[other]
            mu=MASS[NAMES.index(other)]/1024
            normal+=mu*min(1,s+u['sin_i_max'])*max(
                u['r_AU'][1]/length(name,other)**3,1/u['r_AU'][0]**2)
        normal=min(P,up(normal,10**20))
        # r times speed is at most sqrt(g a) by vis-viva.
        data[name]=dict(normal=normal,direction=up(dt*r*normal/h,10**18),
                  eccentricity=up(dt*2*H*P/G[i],10**18),
                  latus=up(dt*2*H*r*P/G[i],10**18))
    return data

def annuli(table,names):
    radius={k:[a*(1+j*table[k]['e'][1]) for a,j in zip(table[k]['a_AU'],(-1,1))]
           for k in names[1:]}
    gaps={' / '.join((i,j)):radius[j][0]-radius[i][1]
          for i,j in combinations(names[1:],2) if (i,j)!=('Neptune','Pluto')}
    return radius,gaps

def compute(model,files,years,table,dist,names,rows,stride,dt,length):
    check(names[1:]==NAMES[1:] or names[1:]==NAMES[5:],'orbiter set')
    check((length,stride,dt) in [(1,1,16),(16,5,R(5,4))],'ellipses sampling')
    radius,gaps=annuli(table,names)
    k0='Neptune / Pluto'
    RN=radius['Neptune'][1]
    cappedRN=I.of(RN)
    d=drifts(table,dist,names,dt)
    def total(k):return sum(u[k] for u in d.values())
    visits=0
    low={}
    for row in rows:
        t=row[0]
        check(t==visits*stride,'grid for ellipse bounds')
        visits+=1
        p,k,s,w=sample(row)
        values=(p.lo,-k.hi,s.lo,-w.hi,(p-k*cappedRN).lo)
        for key,z in enumerate(values):
            if key not in low or z<low[key][0]:
                low[key]=(z,t)
    check(visits>0 and t==years,'sample horizon')
    def item(i):return R(low[i][0],UNIT)
    dn,de,dp=map(total,('direction','eccentricity','latus'))
    s=item(2)-dn
    check(s>0,'possible parallel planes')
    dl=up(dn/s,10**18)
    ep=table['Pluto']['e'][1]
    en=table['Neptune']['e'][1]
    # The derivative of the orthogonal projector l l^T has norm |l'|.
    dd=up(de+(ep+en)*dl,10**18)
    k=-item(1)+dd
    perp=-item(3)+dd
    lam=up(perp/s)
    w2=ep**2+lam**2
    numerator=item(4)-dp-dd*RN
    denominator=sqrthi(1+w2+2*max(ep,en+k))
    check(denominator>=1,'denominator for ellipse bounds')
    gap=max(0,down(numerator/denominator))
    gaps[k0]=gap
    lo={k:down(length*a) for k,a in gaps.items()}
    return dict(model=model,files=files,years=years,dates=visits,sample_stride_years=stride,
        normalized_length_AU=length,scaled_half_stride=dt,
        definition='common time, free points on each instantaneous Sun-relative Kepler ellipse',
        minimum_distance_lower_AU=lo,minimum_over_pairs_lower_AU=min(lo.values()),
        all_pairs_disjoint=min(lo.values())>0,
        annuli_AU={k:[down(length*a),up(length*b)] for k,(a,b) in radius.items()},
        neptune_pluto=dict(sample_latus_difference_lower_AU=down(length*item(0)),
             sample_projection_upper=up(-item(1)),sample_sine_lower=down(item(2)),
             sample_perpendicular_upper=up(-item(3)),
             sample_numerator_lower_AU=down(length*item(4)),sample_numerator_year=low[4][1],
             sine_mutual_inclination_lower=down(s),node_change=dl,projection_change=dd,
             projected_eccentricity_difference_upper=up(k),multiplier_upper=lam,
             numerator_lower_AU=down(length*numerator),denominator_upper=up(denominator),
             lower_AU=lo[k0],normalized_drifts=d))

def ellipses(paths,prefix=False,**options):
    r=report(paths,prefix,**options)
    check(r['comparison']['vertex']<=R('1e-15'),'annual conversion')
    return compute(r['model'],r['files'],r['years'],r['orbits'],r['distances_AU'],NAMES,
          records(paths,r['files'],save=True),1,R(16),1)

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('paths',nargs='+',type=Path);a.add_argument('--prefix',action='store_true')
    a.add_argument('--exact',action='store_true')
    a.add_argument('--rho',type=R,default=R('1e-27'));a.add_argument('--cap',type=R,default=R('2e-19'))
    o=a.parse_args()
    opts=dict(prefix=o.prefix,rho=o.rho,cap=o.cap)
    res=ellipses(o.paths,**opts)
    print(json.dumps(res if o.exact else to_float(res),default=str,indent=2))
