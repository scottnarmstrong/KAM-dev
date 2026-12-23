"""Audit contiguous SS9 summaries, recompute scalar estimates by rational arithmetic.

This script checks the reported extrema and the chain of inputs. It does
not replace running driver.cpp on every interval. An unfinished run may be
inspected with --prefix. Its last reported block is still only a prefix.
"""
from pathlib import Path
from fractions import Fraction as R
import sys,math,json,argparse,hashlib
from itertools import combinations
from majorants import P,M,N,K,U,V,H,EB,DB,CM,check,b,prove,compare,position,rate,to_float
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from model import M as MASS, NAMES, BASE, Q as Q0, V as V0, manifest
PAIRS=[(0,j) for j in range(1,10)]+list(combinations(range(1,10),2))
def sqrtlo(x):
    check(x>=0,'negative radicand')
    return R(math.isqrt(x.numerator*10**40//x.denominator),10**20)
def sqrthi(x):return sqrtlo(x)+R(1,10**20)
def up(x,k=10**14):return R(math.ceil(x*k),k)
def down(x,k=10**14):return R(math.floor(x*k),k)
def sha(f):
    h=hashlib.sha256()
    with Path(f).open('rb') as src:
        for data in iter(lambda:src.read(1<<20),b''):h.update(data)
    return h.hexdigest()
def initial(path):
    frame=list(map(int,Path(path).read_text().split()))
    check(len(frame)==K*K,'frame dimensions')
    s=sum(Q0,[])+[v/32 for v in sum(V0,[])]
    data=b'SS901'+bytes(11)+b''.join(round(x/U).to_bytes(24,'little',signed=True) for x in s)
    return data+b''.join((a<<36).to_bytes(16,'little',signed=True) for a in frame)
def checkpoint(p,y):
    v=(p/f't{y}.bin').read_bytes()
    check(len(v)==16+K*24+K*K*16 and v[:8]==b'SS901'+bytes(3)
          and int.from_bytes(v[8:16],'little')==y*128,'malformed checkpoint '+str(y))
    return v
def rows(lines,k,tag,count):
    check(k<len(lines),'missing '+tag)
    fields=lines[k].split()
    check(len(fields)==count+1 and fields[0]==tag,'malformed '+tag)
    return list(map(int,fields[1:]))
def norm_bounds(B,C,E):
    check(0<B<=64*(1<<48) and 0<C<=1<<61 and 0<=E<=1<<42,'matrix guards')
    pb=C*b(-29);d=(E+1)*b(-48)+K*pb*b(-57)
    check(d<1,'inverse defect')
    return (B+1)*b(-48),up(pb/(1-d)),d
def read(folder,prefix,layout=('SS9',128,9)):
    tag,ticks,nb=layout
    check(layout in [('SS9',128,9),('SJSUNP',2,5)],'unknown integration')
    edges=nb*(nb+1)//2
    path=folder/'run.log'
    content=path.read_bytes()
    if prefix:content=content[:content.rfind(b'\n')+1]
    check(content.endswith(b'\n'),'partial log record')
    lines=content.decode().splitlines()
    ver,sy,p,m,start,target=rows(lines,0,tag,6)
    check((ver,sy,p,m)==(1,ticks,P,M) and 0<=start<target<=ticks*10000000 and not (start%sy or target%sy),'scheme')
    prev=start
    blocks=[]
    for i in range(1,len(lines),4):
        if lines[i].startswith('END '):break
        if prefix and i+3>=len(lines):break
        l,r,n,h,bb,cc,ee=rows(lines,i,'BLOCK',7)
        check(l==prev and l<r<=target and (r-l)%ticks==0 and 0<=h<=n and 2*n-h==2*(r-l),'steps')
        B,C,d=norm_bounds(bb,cc,ee)
        sq=rows(lines,i+1,'SQUARE',2*edges)
        nodes=rows(lines,i+2,'NODES',6*nb)
        tail=rows(lines,i+3,'TAIL',31)
        for k in range(edges):
            check(0<sq[2*k]<=sq[2*k+1]<1<<63,'edge range')
            check(sq[2*k]*b(-48)>(R('.0759') if k<nb else R('.0159')),'separation')
        for k in range(3*nb):
            check(-(16<<48)<=nodes[2*k]<=nodes[2*k+1]<16<<48,'node range')
        caps=[-132,-128,-128,-69,-69,-77,-69]*2+[-132,-119,-119,-60,-60,-68,-60]*2+[-65,3,6]
        check(all(-500<=v<=c for v,c in zip(tail,caps)),'truncation guards')
        blocks.append(dict(start=l,end=r,steps=n,half=h,B=B,C=C,d=d,sq=sq,node=nodes,tail=tail))
        prev=r
    complete=lines[-1]==f'END {target}' and len(lines)==2+4*len(blocks) and prev==target
    check((complete or prefix) and blocks,'incomplete log')
    check(complete or not any(z.startswith('END') for z in lines),'invalid END')
    return blocks,dict(path=folder.name,start=start//sy,through=prev//sy,target=target//sy,complete=complete,
                       digest=hashlib.sha256(content).hexdigest())
def joint(paths,prefix,frame):
    check(bool(paths),'no run directories')
    check(json.loads((BASE/'inputs/model.json').read_text())==manifest(),'input manifest mismatch')
    prev=0
    data=initial(frame);blocks=[];files=[]
    for i,p in enumerate(paths):
        rr,log=read(p,prefix and i==len(paths)-1)
        check(log['start']==prev and checkpoint(p,prev)==data,'disconnected start')
        files.append(log)
        prev=log['through']
        if log['complete']:data=checkpoint(p,prev)
        blocks.extend(rr)
    return blocks,files
def extrema(blocks,field,n):
    t=b(-48)
    return [(min(x[field][k] for x in blocks)*t,(1+max(x[field][k+1] for x in blocks))*t) for k in range(0,n*2,2)]
def degree_upper(s):
    # For 0 <= s <= .5 and sin(i) <= s with cos(i)>0: find d with
    # (d*pi/180) - (d*pi/180)^3/6 >= s. Round to .001 degrees.
    check(0<=s<=R('.5'),'prograde angle range')
    low=-1;hi=40000
    while hi-low>1:
        k=(low+hi)//2
        t=R(k,180000)*R('3.14159')
        if t-t**3/6>=s:hi=k
        else:low=k
    return R(hi,1000)
def elements(blocks,comp,MASS=MASS,NAMES=NAMES,PAIRS=PAIRS):
    # Vertex slack covers arithmetic and the true orbit enclosed by comp.
    check(comp['vertex']<=R('1e-15') and comp['position']<R('1e-12'),'vertex/position slack')
    nb=len(MASS)-1
    check(len(NAMES)==nb+1 and len(PAIRS)==nb*(nb+1)//2,'element layout')
    eps=R('1e-8')
    nodes=extrema(blocks,'node',3*nb)
    sq=extrema(blocks,'sq',len(PAIRS))
    distances={}
    for (a,c),(l,r) in zip(PAIRS,sq):
        distances[a,c]=(down(sqrtlo(l-R('1e-30'))-R('4e-12')),up(sqrthi(r+R('1e-30'))+R('4e-12')))
    def lower(i,j):return distances[tuple(sorted([i,j]))][0]
    table={}
    for i in range(1,nb+1):
        g=(MASS[0]+MASS[i])/1024
        rmin,rmax=distances[0,i]
        ai,e2,si=nodes[3*(i-1):3*i]
        check(ai[0]>eps and e2[0]>=-eps and si[0]>=-eps and si[1]+eps<R('.25'),'elements at nodes')
        # The osculating vector removes the same planet's contribution
        # to solar acceleration. Bound direct and indirect terms separately.
        P=up(sum(MASS[j]/1024*(1/lower(i,j)**2+1/lower(0,j)**2)
                 for j in range(1,nb+1) if j!=i),10**20)
        dt=H/2
        vmax=sqrthi(g*(2/rmin-(ai[0]-eps)))+dt*(g/rmin**2+P)
        # Reuse the continuous enclosure twice to sharpen the vis-viva bound.
        for _ in range(3):
            off=up(2*dt*vmax*P/g,10**20)
            lo,hi=ai[0]-eps-off,ai[1]+eps+off
            check(lo>0,'unbound orbit')
            vmax=sqrthi(g*(2/rmin-lo))
        emin,emax=sqrtlo(max(R(0),e2[0]-eps)),sqrthi(e2[1]+eps)
        de=2*dt*rmax*vmax*P/g
        ell=sqrtlo(g*(1-emax**2)/(ai[1]+eps))-dt*rmax*P
        check(ell>0 and emax+de<1,'angular momentum')
        di=dt*rmax*P/ell
        isine=sqrthi(si[1]+eps)+di
        check(isine<R('.5'),'inclination bound')
        table[NAMES[i]]=dict(a_AU=[down(1/hi),up(1/lo)],e=[down(max(R(0),emin-de)),up(emax+de)],
           sin_i_max=up(isine),i_degrees_max=degree_upper(isine),r_AU=[rmin,rmax],
           perturbation=P,at_nodes_a_AU=[down(1/(ai[1]+eps)),up(1/(ai[0]-eps))])
    return table,{' / '.join((NAMES[i],NAMES[j])):[l,r] for (i,j),(l,r) in distances.items()}
def report(paths,prefix=False,frame=BASE/'inputs/frame.txt',rho=R('1e-27'),cap=R('2e-19')):
    check(isinstance(rho,(int,R)) and isinstance(cap,(int,R)) and rho>=0 and cap>0,'radius')
    const=prove()
    blocks,files=joint(paths,prefix,frame)
    B=max(x['B'] for x in blocks); C=max(x['C'] for x in blocks);years=blocks[-1]['end']//128
    c=compare(B,C,years,rho,cap)
    table,dist=elements(blocks,c)
    return dict(model='SS9-1969',evidence='external integer execution and rational comparison',direction='forward',
        files=files,years=years,blocks=len(blocks),steps=sum(q['steps'] for q in blocks),
        half_steps=sum(q['half'] for q in blocks),maximum_inverse_defect=max(q['d'] for q in blocks),
        constants=const,rho=str(rho),cap=str(cap),comparison=c,orbits=table,distances_AU=dist)
def main():
    arg=argparse.ArgumentParser()
    arg.add_argument('paths',nargs='+',type=Path)
    arg.add_argument('--prefix',action='store_true')
    arg.add_argument('--frame',type=Path,default=BASE/'inputs/frame.txt')
    arg.add_argument('--rho',type=R,default=R('1e-27'));arg.add_argument('--cap',type=R,default=R('2e-19'))
    arg.add_argument('--exact',action='store_true')
    a=arg.parse_args()
    check(a.rho>=0 and a.cap>0,'radius')
    r=report(a.paths,a.prefix,a.frame,a.rho,a.cap)
    print(json.dumps(r if a.exact else to_float(r),indent=2,default=str))
if __name__=='__main__':main()
