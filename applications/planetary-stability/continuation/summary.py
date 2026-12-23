"""Recompute the ten-body observables after any verified frame changes.

Use fresh output directories. A single companion tape saves the annual
sines and cosines for independent follow-up measurements. There is no
change to the formats of any of the archived integration files.
"""
from chain import (Path,ROOT,FRAME,MODEL,R,sys,json,report,check,sha,rel,
    records,NAMES,vertex,ranges,to_float,check_manifest)
import argparse
from collect import digests,both
from measure import jacobi,separation,near
from gain import sensitivity
from ellipses import compute
from resonance import audit_samples
from geometry import geometry_samples
from protection import apply
sys.path.append(str(ROOT/'observations'))
from tape import Record

def dependencies():
    return [ROOT/'continuation'/f for f in ('chain.py','measure.py','summary.py','gain.py')]+[
        ROOT/'observations/tape.py',ROOT/'src/model.py',FRAME,MODEL,
        *sorted((ROOT/'validate').glob('*.py'))]

def gather(paths,dst,prefix=False,rho=R('1e-27'),method='mean',production=False,tape=None):
    dst.mkdir(parents=True,exist_ok=False)
    (dst/'exact').mkdir()
    check(all(p.resolve().is_relative_to(ROOT) for p in paths+[dst]),'use paths under the project root')
    # Include the same file only once if a checkpoint also supplied the next segment.
    paths=[p.resolve() for p in paths]
    initial=dependencies()
    initial.extend(p/f for p in paths for f in ('run.log','annual.bin'))
    for p in paths:initial.extend(p.glob('t*.bin'))
    before={p:sha(p) for p in initial}
    r,raw,groups,ops,end,Q=report(paths,prefix,rho,method,production,dst/'radii.txt')
    check(r['comparison']['vertex']<=R('1e-15'),'annual conversion')
    for p,f in zip(paths,r['files'],strict=True):
        check(f['digest']==before[p/'run.log'] and f['annual_sha256']==before[p/'annual.bin'],
              'file changed before checking')
    digests([*raw,*initial],dst/'inputs.sha256')
    meta=[dict(item) for item in r['files']]
    def include(key,result):
        check(r['files']==meta,'samples changed in '+key)
        if 'files' in result:
            check(result['files']==meta and result['years']==r['years'],'timeline in '+key)
        both(dst,key,result)
        print('checked',key,flush=True)
        return result
    include('integration',r)
    include('guards',dict(ranges=ranges(),conversion=vertex()))
    v=include('sensitivity',sensitivity(paths,groups,ops,end,Q,r['comparison']))
    j=include('jacobi',jacobi(paths,r))
    ords=include('ordering',separation(paths,r))
    q=include('approach',near(paths,r))
    def data():return records(paths,r['files'],save=True)
    shapes=include('ellipses',compute(r['model'],r['files'],r['years'],r['orbits'],
          r['distances_AU'],NAMES,data(),1,R(16),1))
    g=include('geometry',geometry_samples(r,data(),dst/'events.json'))
    if tape is None:tape=dst/'tape'
    with Record(tape,r['years'],True) as t:
        a=include('resonance',audit_samples(r,data(),dst/'swings.json',observer=t.add))
    guard=include('protection',apply(r['orbits'],a['continuous_phi_deg']))
    check(g['radial_sign_changes']==a['radial_order_reversals_at_least'],'radial counts')
    d=dict(model=r['model'],direction=r['direction'],years=r['years'],complete=r['complete'],
      production=production,method=method,steps=r['steps'],half_steps=r['half_steps'],radius=rho,
      spans=[[e['scheme'],e['start'],e['through']] for e in meta],
      basis_changes=[s['join']['year'] for s in r['comparison']['stages'] if not s['join']['identical']],
      frame_bounds=r['frame_bounds'],uniform_comparison_also_passed=r['uniform'] is not None,
      vertex_error=r['comparison']['vertex'],position_error_AU=r['comparison']['position'],
      final_position_derivative_gain=v['center_derivative'].get('position',{}).get('gain'),
      final_position_amplification=v['finite_difference']['position']['gain'] if rho else None,
      resonance_implies_ten_AU=guard['all_pass'],
      max_percent_from_initial_jacobi_axis=j['maximum_percent_from_epoch'],
      max_percent_full_jacobi_range=j['maximum_percent_full_range'],
      min_pair_AU=min(v[0] for v in r['distances_AU'].values()),
      min_radii_AU=min(v[0] for k,v in r['distances_AU'].items() if k.startswith('Sun / ')),
      min_interplanet_AU=min(v[0] for k,v in r['distances_AU'].items() if not k.startswith('Sun / ')),
      phi_deg=a['continuous_phi_deg'],omega_deg=a['continuous_omega_deg'],
      swings_at_least=a['full_back_and_forth_swings_at_least'],
      crossings_pi_at_least=a['crossings_of_180_deg_at_least'],
      radial_reversals=g['radial_order_reversals_at_least'],radial_count_exact=g['radial_count_exact'],
      projected_alignments=g['projected_conjunctions'],
      closest_planet_to_pluto=ords['closest_other_planet_over_full_interval'].get('Pluto'),
      min_osculating_ellipse_separation_AU=shapes['minimum_over_pairs_lower_AU'],
      neptune_pluto_ellipse_separation_AU=shapes['neptune_pluto']['lower_AU'],
      longitude_difference_deg_when_inside=g['when_pluto_inside_neptune'].get('absolute_longitude_difference_lower_deg'),
      radial_gap_at_alignment_AU=g['angular_sector_degrees'][0].get('radial_gap_AU'),
      closest_distance_AU=q['minimum_AU'],closest_time_years=q['time_intervals_years'])
    include('summary',d)
    check(all(sha(p)==h for p,h in before.items()),'file changed during analysis')
    check_manifest(dst/'inputs.sha256')
    digests([p for p in dst.rglob('*') if p.is_file()],dst/'outputs.sha256')
    check_manifest(dst/'outputs.sha256')
    print(json.dumps(to_float(d),indent=2))
    return d

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('paths',nargs='+',type=Path)
    opt=a.add_mutually_exclusive_group()
    opt.add_argument('--prefix',action='store_true')
    opt.add_argument('--production',action='store_true')
    a.add_argument('--rho',type=R,default=R('1e-27'))
    a.add_argument('--out',required=True,type=Path)
    a.add_argument('--tape',type=Path,help='optional separate directory for the angular tape')
    a.add_argument('--method',choices=('plain','sharp','distances','mean'),default='mean')
    o=a.parse_args()
    gather(o.paths,o.out,o.prefix,o.rho,o.method,o.production,o.tape)
