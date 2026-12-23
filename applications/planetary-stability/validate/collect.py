"""Recompute the ten-body conclusions from a fixed set of recorded results.

Each input path must contain either a complete run or (with --prefix) a
fixed copy of the running prefix. No run files are modified. Calculations
with the same inputs must give identical outputs apart from file paths.
"""
from pathlib import Path
from fractions import Fraction as R
import json,argparse,hashlib,sys,math
from report import BASE,check,report,to_float,sha
from resonance import audit
from geometry import geometry
from near import near
from near_jets import refine
from jacobi import jacobi
from order import separation
from ellipses import ellipses
from propagate import analyze
from sensitivity import analyze as sensitivity
from targets import analyze as designs
from integrated import analyze as integrated
from sharp import summary,measured,planning
from guards import vertex,ranges
from replay import slices
from protection import apply as protection

def put(dst,x):
    dst.write_text(json.dumps(x,default=str,indent=2,allow_nan=False)+'\n')

def both(dst,key,x):
    put(dst/f'{key}.json',to_float(x))
    put(dst/'exact'/f'{key}.json',x)

def digests(paths,dst):
    root=BASE.resolve()
    lines=[]
    for f in sorted(set(paths)):
        check(f.is_file(),'missing artifact '+str(f))
        lines.append(sha(f)+'  '+str(f.resolve().relative_to(root))+'\n')
    dst.write_text(''.join(lines))

def gather(paths,dst,prefix=False,pieces=None,rho=R('1e-27'),cap=R('2e-19'),production=False):
    dst.mkdir(parents=True,exist_ok=False)
    (dst/'exact').mkdir()
    check(all(p.resolve().is_relative_to(BASE.resolve()) for p in paths),'use input paths under project root')
    def include(key,x):
        check(x['years']==master['years'] and
              [u['digest'] for u in x['files']]==[u['digest'] for u in master['files']],
              'changed log during calculation')
        both(dst,key,x)
        print('checked',key,flush=True)
        return x
    opts=dict(rho=rho,cap=cap)
    master=report(paths,prefix,**opts)
    include('integration',master)
    raw=[]
    for folder,item in zip(paths,master['files']):
        if production:
            check(not prefix and item['complete'],'production needs complete logs')
            check((folder/'exit').read_text().strip()=='0','run status')
            provenance=(folder/'source.sha256').read_text().splitlines()
            for line in provenance:
                digest,where=line.split()
                check(sha(BASE/where)==digest,'changed dependency '+where)
                raw.append(BASE/where)
            info,segments=slices(folder)
            check(all(0<b-a<=250 and width==25 for a,b,width,i,j in segments),
                  'production checkpoint or block size')
            for n in range(info['start'],info['through'],250):
                check((folder/f't{n}.bin').exists(),'missing checkpoint '+str(n))
            raw.extend(folder/name for name in ('exit','source.sha256','timing.log'))
        raw.extend(folder/name for name in ('run.log','annual.bin'))
        raw.extend(folder.glob('t*.bin'))
    both(dst,'guards',dict(ranges=ranges(),conversion=vertex()))
    rr=summary(paths,prefix)
    check(rr['years']==master['years'],'changed comparison time')
    both(dst,'comparison',dict(observed=rr,refined=measured(rr),conditional=planning(rr)))
    include('integrated',integrated(paths,prefix,design=True))
    include('targets',designs(paths,prefix))
    sensitivity_data=include('sensitivity',sensitivity(paths,prefix,radii=(0,R('1e-30'),rho)))
    plus=include('block_enclosure',analyze(paths,prefix,kind='distances',export=dst/'radii.txt'))
    j=include('jacobi',jacobi(paths,prefix,**opts))
    ords=include('ordering',separation(paths,prefix,**opts))
    shapes=include('ellipses',ellipses(paths,prefix,**opts))
    g=include('geometry',geometry(paths,prefix,dst/'events.json',**opts))
    a=include('resonance',audit(paths,prefix,dst/'swings.json',**opts))
    guard=protection(master['orbits'],a['continuous_phi_deg'])
    both(dst,'protection',guard)
    check(a['radial_order_reversals_at_least']==g['radial_sign_changes'],'radial counts')
    q=include('approach',near(paths,prefix,**opts))
    for z in (j,g,q,ords,shapes):
        check(a['files']==z['files'],'annual hash mismatch')
    if pieces is not None:
        z=include('minimum',refine(paths,pieces,prefix,**opts))
        check(z['annual_test']==q,'annual screen mismatch')
        for f in z['extractions']:
            stem=f"pieces-{f['start']}-{f['end']}"
            raw.extend(pieces/(stem+s) for s in ('.json','.bin'))
    else:z=None
    check(plus['enclosure']['rho']>=0,'block enclosure infeasible')
    d=dict(model=master['model'],direction=master['direction'],years=master['years'],
           complete=all(f['complete'] for f in master['files']),steps=master['steps'],
           resonance_implies_ten_AU=guard['all_pass'],
           radius=R(master['rho']),block_comparison_radius=plus['enclosure']['rho'],
           final_position_derivative_gain=sensitivity_data['boxes'][0]['final_position']['gain'],
           final_position_amplification=sensitivity_data['boxes'][-1]['finite_difference']['with_derivative']['gain']
               if rho else None,
           frame_bounds=[master['comparison']['B'],master['comparison']['C']],
           max_percent_from_initial_jacobi_axis=j['maximum_percent_from_epoch'],
           max_percent_full_jacobi_range=j['maximum_percent_full_range'],
           min_pair_AU=min(v[0] for v in master['distances_AU'].values()),
           min_radii_AU=min(v[0] for k,v in master['distances_AU'].items() if k.startswith('Sun / ')),
           min_interplanet_AU=min(v[0] for k,v in master['distances_AU'].items() if not k.startswith('Sun / ')),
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
           closest_distance_AU=z['distance_min_AU'] if z else q['minimum_AU'],
           closest_time_years=[z['time_years']] if z else q['time_intervals_years'],
           closest_unique=z['minimum_unique'] if z else None)
    both(dst,'summary',d)
    raw.extend((BASE/'inputs').glob('*.json'))
    raw.append(BASE/'inputs/frame.txt')
    digests(raw,dst/'inputs.sha256')
    digests([p for p in dst.rglob('*') if p.is_file()],dst/'outputs.sha256')
    print(json.dumps(to_float(d),indent=2))
    return d

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('paths',nargs='+',type=Path);a.add_argument('--prefix',action='store_true')
    a.add_argument('--production',action='store_true')
    a.add_argument('--out',required=True,type=Path);a.add_argument('--pieces',type=Path)
    a.add_argument('--rho',type=R,default=R('1e-27'));a.add_argument('--cap',type=R,default=R('2e-19'))
    o=a.parse_args()
    gather(o.paths,o.out,o.prefix,o.pieces,o.rho,o.cap,o.production)
