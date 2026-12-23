"""Orbital ordering and closest pairs, with attained upper witnesses."""
from pathlib import Path
from fractions import Fraction as R
from annual import records
from report import NAMES,PAIRS,report,check,sqrtlo,sqrthi,up,down,to_float
import json,argparse

def separation(paths,prefix=False,**options):
    r=report(paths,prefix,**options)
    check(r['comparison']['vertex']<=R('1e-15'),'annual conversion')
    n=len(r['orbits'])
    elt=r['orbits']
    radial=[*zip(range(1,8),range(2,9)),(7,9)]
    axis=list(zip(range(1,9),range(2,10)))
    name=lambda i,j:f'{NAMES[i]} / {NAMES[j]}'
    gaps=lambda term,pairs:{name(i,j):elt[NAMES[j]][term][0]-elt[NAMES[i]][term][1] for i,j in pairs}
    d=gaps('r_AU',radial);a=gaps('a_AU',axis)
    # Use the same error at both ends of a displacement, even for the Sun.
    links=[(3*i,3*j) for i,j in PAIRS]
    small=[None]*len(links)
    for row in records(paths,r['files'],save=True):
        t=row[0]
        q=(0,0,0)+row[1:28]
        for k,(i,j) in enumerate(links):
            x=abs(q[i]-q[j])+256
            y=abs(q[i+1]-q[j+1])+256
            z=abs(q[i+2]-q[j+2])+256
            s=x*x+y*y+z*z
            if small[k] is None or s<small[k][0]:small[k]=(s,t)
    check(t==r['years'],'samples end')
    tab={}
    for (i,j),(s,t) in zip(PAIRS,small):
        lo=r['distances_AU'][name(i,j)][0]
        hi=up(sqrthi(R(s,1<<112)))
        check(0<lo<=hi,'distance bounds inconsistent')
        tab[name(i,j)]=dict(lower=lo,upper=hi,witness_year=t)
    neighbors={}
    for i in range(1,10):
        zs={NAMES[j]:tab[name(*sorted((i,j)))] for j in range(1,10) if j!=i}
        k=min(zs,key=lambda k:zs[k]['upper'])
        if all(z['lower']>zs[k]['upper'] for t,z in zs.items() if t!=k):
            neighbors[NAMES[i]]=k
    return dict(model=r['model'],files=r['files'],years=r['years'],
        heliocentric_radial_intervals_separate_except_neptune_pluto=min(d.values())>0,
        heliocentric_axis_intervals_separate=min(a.values())>0,
        radial_separation_AU=d,axis_separation_AU=a,minimum_distance_AU=tab,
        closest_other_planet_over_full_interval=neighbors,
        closest_planetary_pair=min(((t,z) for t,z in tab.items() if not t.startswith('Sun / ')),
           key=lambda p:p[1]['upper'])[0] if min(v['upper'] for t,v in tab.items() if not t.startswith('Sun / '))<
           sorted(v['lower'] for t,v in tab.items() if not t.startswith('Sun / '))[1] else None)
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('paths',nargs='+',type=Path);a.add_argument('--prefix',action='store_true')
    a.add_argument('--exact',action='store_true')
    args=a.parse_args()
    res=separation(args.paths,args.prefix)
    print(json.dumps(res if args.exact else to_float(res),default=str,indent=2))
