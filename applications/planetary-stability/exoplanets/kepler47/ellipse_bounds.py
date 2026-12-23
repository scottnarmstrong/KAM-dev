"""Bounds on complete Kepler ellipses about the instantaneous binary centre.

All entries follow from rational interval endpoints and the exact fixed masses.
Align the stellar centres at the origin before comparing different dates.
"""
from report import *
from itertools import combinations

TABLE = [
    ('B','.0788771','.0839835','.08144241','.08144250','.028774','.387',12259),
    ('b','.2787457','.2878326','.2845062','.2888515','.034207','.557',1902),
    ('d','.6794886','.7159731','.6988778','.6994455','.028435','1.549',490),
    ('c','.9196475','1.0063696','.9634927','.9643906','.046196','1.872',302)]
FULL = [
    ('A','.0208','.0221'),
    ('B','.0582','.0618'),
    ('b','.2747','.2988'),
    ('d','.6790','.7194'),
    ('c','.9189','1.0090')]

def shells(data):
    intervals={}
    for key in NAMES[1:]:
        r=data['orbits'][key]
        lo,hi=r['semimajor_AU']
        e=r['eccentricity_max']
        check(0<lo<=hi and 0<=e<1 and r['projected_momentum_min']>0,'ellipse '+key)
        a,b=lo*(1-e),hi*(1+e)
        # One relative ellipse, two opposite signed scalings about the barycentre.
        for body,s in ([('A',alpha),('B',1-alpha)] if key=='B' else [(key,R(1))]):
            intervals[body]=[s*a,s*b]
    gaps={x+':'+y:intervals[y][0]-intervals[x][1] for x,y in combinations(NAMES,2)}
    check(len(gaps)==10 and min(gaps.values())>0,'separate shells')
    return dict(years=data['years'],radius_AU=intervals,minimum_separation_AU=gaps,
                reference='stellar mass centre',all_phases=True)

def note(data):
    check(data['years']==250 and data['steps']==256000 and data['half_steps']==0,'coverage')
    B,C,E,D=map(R,('2.35','1.16e7','6.4e-39','8.8e-18'))
    check(all(0<data[k]<lim for k,lim in zip('BCED',(B,C,E,D))),'comparison constants')
    check(0<=data['inverse_defect']<R('1.74e-8'),'inverse defects')
    ex=compare(B,C,E,D,250,R('1e-23'),R('1.5e-16'))
    check(ex['fraction_used']<R('.956') and ex['position']<R('5.876e-16') and
          ex['velocity']<R('1.528e-15'),'comparison estimates')
    check((P+3)*8*(P+2)*W+OBS<16*GRID,'two floors in velocity conversion')
    for key,l,h,a,b,e,i,n in TABLE:
        r=data['orbits'][key]
        x,y=r['radius_AU']
        s,t=r['semimajor_AU']
        check(R(l)<x<=y<R(h) and R(a)<s<=t<R(b) and r['eccentricity_max']<R(e) and
              r['tilt_degrees_max']<R(i) and r['positive_ray_crossings']==n,'table '+key)
    for name,(lo,_) in data['distances_AU'].items():
        limit=R('.2056') if name[0].islower() else R('.215') if name[-1].islower() else R('.0788')
        check(lo>limit,'distance '+name)
    check(data['stellar_radius_about_center_AU_max']<R('.062'),'stellar radii')
    out=shells(data)
    for key,l,h in FULL:
        a,b=out['radius_AU'][key]
        check(R(l)<a<=b<R(h),'complete ellipse '+key)
    check(out['minimum_separation_AU']['d:c']>R('.1996'),'outer ellipse separation')
    return dict(**out,comparison=ex)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('paths',nargs='*',type=Path)
    p.add_argument('--out',type=Path)
    p.add_argument('--rho',type=R)
    a=p.parse_args()
    if a.paths:
        from long import analyze
        data=analyze(a.paths,a.rho)
        ans=dict(**shells(data),initial_box=data['initial_box'])
    else:
        check(a.rho is None,'provide archive paths for a custom radius')
        root=HERE/'results/250'
        ans=note(run(root/'run',root/'input.txt',R('1e-23')))
    if a.out: write(ans,a.out)
    print(json.dumps(display(ans),indent=2))
