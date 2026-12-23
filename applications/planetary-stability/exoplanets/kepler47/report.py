"""Read a complete K47 run, checking model, coverage and rational bounds.

This audit relies on the integer tests run by the pinned C++ program.
Use replay.py for independent regeneration of steps and extrema.
"""
from proof import *
import struct, argparse

PAIRS=[(0,j) for j in range(1,5)]+[(i,j) for i in range(1,5) for j in range(i+1,5)]
def hashfile(path):
    h=hashlib.sha256()
    with Path(path).open('rb') as f:
        for x in iter(lambda:f.read(1<<20),b''):h.update(x)
    return h.hexdigest()

def initial(frame):
    vals=list(map(int,Path(frame).read_text().split()))
    check(len(vals)==K*K and max(map(abs,vals))<2**63,'frame input')
    return (struct.pack('<QQ',MAGIC,0)+b''.join(round(x/U).to_bytes(24,'little',signed=True) for x in state)
           +b''.join((x<<36).to_bytes(16,'little',signed=True) for x in vals))

def checkpoint(folder,year):
    a=(folder/f't{year}.bin').read_bytes()
    check(len(a)==16+K*24+16*K*K and struct.unpack_from('<QQ',a)==(MAGIC,year*STEPS),'checkpoint')
    return a

def read(path):
    d=Path(path).read_bytes()
    check(d.endswith(b'\n'),'truncated log')
    lines=d.decode('ascii').splitlines()
    def row(i,word,n):
        check(i<len(lines),'missing '+word)
        w=lines[i].split()
        check(len(w)==n+1 and w[0]==word,'record '+word)
        return list(map(int,w[1:]))
    ver,sy,p,m,start,target=row(0,'K47',6)
    check((ver,sy,p,m)==(1,STEPS,P,DG) and 0<=start<target<=10000000*STEPS and
          not(start%STEPS or target%STEPS),'log header')
    check((len(lines)-2)%5==0 and row(-1,'END',1)==[target],'END')
    prev=start
    blocks=[]
    for i in range(1,len(lines)-1,5):
        a,b1,n,h,bb,cc,ee=row(i,'BLOCK',7)
        check(a==prev<b1<=target and b1%STEPS==0 and 0<=h<=n and 2*n-h==2*(b1-a),'coverage')
        B,C,d=norms(bb,cc,ee)
        sq=row(i+1,'SQUARE',20)
        check(all(int(s*2**48)<=l<=r<2**63 for s,l,r in zip(SLO,sq[::2],sq[1::2])),'distance guards')
        node=row(i+2,'NODES',56)
        check(all(-2**62<l<=r<2**62 for l,r in zip(node[::2],node[1::2])),'observable guards')
        turns=row(i+3,'TURNS',4)
        check(all(0<=x<=n for x in turns),'crossing guards')
        tails=tuple(row(i+4,'TAIL',31))
        defects(tails)
        blocks.append(dict(start=a//STEPS,stop=b1//STEPS,n=n,half=h,B=B,C=C,d=d,
                           sq=sq,node=node,turns=turns,tails=tails))
        prev=b1
    check(prev==target,'missing blocks')
    return blocks

def compare_annual(archive,year0,year1):
    raw=(archive/'annual.bin').read_bytes()
    check(len(raw)==(year1-year0+1)*(K+1)*8,'annual count')
    for row_i,row in enumerate(struct.iter_unpack('<25q',raw)):
        year=row_i+year0
        check(row[0]==year,'annual dates')
        if year in (year0,year1) or (archive/f't{year}.bin').exists():
            c=checkpoint(archive,year)
            check(tuple(int.from_bytes(c[j:j+24],'little',signed=True)>>104
                        for j in range(16,16+24*K,24))==row[1:],'annual state')
    return raw

def summary(blocks):
    check(blocks and blocks[0]['start']==0,'epoch')
    check(all(a['stop']==b1['start'] for a,b1 in zip(blocks,blocks[1:])),'continuity')
    def upper(k):return max(z[k] for z in blocks)
    tails=tuple(map(max,zip(*(z['tails'] for z in blocks))))
    E,D=defects(tails)
    return dict(years=blocks[-1]['stop'],blocks=len(blocks),steps=sum(z['n'] for z in blocks),
             half_steps=sum(z['half'] for z in blocks),B=upper('B'),C=upper('C'),
             inverse_defect=upper('d'),tails=tails,E=E,D=D)

def observations(blocks):
    def ranges2(k):
        x=list(zip(*(z[k] for z in blocks)))
        return [(min(a),max(c)) for a,c in zip(x[::2],x[1::2])]
    # The distance polynomial differs from its logged lower and upper
    # bounds by <10^-32 plus one downward rounding. Restore the tube.
    err=R('2e-11')
    check(R('1e-32')+4*OBS*(2*128+4*OBS)<err,'distance transport')
    dist={NAMES[i]+':'+NAMES[j]:
        [LENGTH*lower_root(a*b(-48)-err),LENGTH*upper_root((c+1)*b(-48)+err)]
        for (i,j),(a,c) in zip(PAIRS,ranges2('sq'))}
    nodes=[(a*GRID,c*GRID) for a,c in ranges2('node')]
    bands={}
    prev_r=prev_a=0
    for j in range(4):
        S,I,e2,hz,xy,z,V2=nodes[7*j:7*j+7]
        check(S[0]>0 and I[0]>0 and 0<=e2[1]<1 and hz[0]>0 and xy[1]>=0 and V2[1]>0,'bound orbit')
        rad=[LENGTH*lower_root(S[0]),LENGTH*upper_root(S[1])]
        axis=[LENGTH/I[1],LENGTH/I[0]]
        check(prev_r<rad[0] and prev_a<axis[0],'disjoint orbital bands')
        prev_r=rad[1];prev_a=axis[1]
        # Angle in radians is below its tangent. 180/pi < 57.30.
        inc=upper_root(xy[1])/hz[0]*R('57.30')
        check(inc<10,'tilt')
        count=sum(x['turns'][j] for x in blocks)
        bands[NAMES[j+1]]=dict(radius_AU=rad,semimajor_AU=axis,eccentricity_max=upper_root(e2[1]),
          tilt_degrees_max=inc,positive_ray_crossings=count,height_AU=LENGTH*max(map(abs,z)),
          projected_momentum_min=hz[0],speed_max=upper_root(V2[1]))
    # Radii of the two stars from their mass centre are alpha*d and (1-alpha)*d.
    star_max=max(alpha,1-alpha)*bands['B']['radius_AU'][1]
    check(star_max<bands['b']['radius_AU'][0],'circumbinary')
    return dict(distances_AU=dist,orbits=bands,stellar_radius_about_center_AU_max=star_max)

def run(folder,frame,rho=None):
    records=read(folder/'run.log')
    sums=summary(records)
    yrs=sums['years']
    check(checkpoint(folder,0)==initial(frame),'epoch data')
    compare_annual(folder,0,yrs)
    comp=choose(sums['B'],sums['C'],sums['E'],sums['D'],yrs,rho)
    obs=observations(records)
    hashes={n:hashfile(folder/n) for n in ('run.log','t0.bin',f't{yrs}.bin','annual.bin')}
    return dict(model=desc(),**sums,comparison=comp,**obs,hashes=hashes)

def write(result,path):
    path.mkdir(parents=True,exist_ok=True)
    (path/'summary.json').write_text(json.dumps(display(result),indent=2)+'\n')
    (path/'exact.json').write_text(json.dumps(result,default=str,indent=2)+'\n')

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('folder',type=Path)
    p.add_argument('frame',type=Path)
    p.add_argument('--rho',type=R)
    p.add_argument('--out',type=Path)
    arg=p.parse_args()
    res=run(arg.folder,arg.frame,arg.rho)
    if arg.out:write(res,arg.out)
    print(json.dumps({k:v for k,v in display(res).items() if k not in ('model','hashes','tails')},indent=2))
