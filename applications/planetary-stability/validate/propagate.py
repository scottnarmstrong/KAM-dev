"""An optional monotone comparison with one radius per block.

The uniform argument in report.py remains independent. This calculation
can also handle a longer run with uneven growth. It never uses future
frame estimates at earlier blocks. Each successful row is checked again by
substitution in the rounded integer inequality. A failure is inconclusive.
"""
from pathlib import Path
from fractions import Fraction as R
import json,argparse,math
from majorants import G,H,U,V,K,EB,DB,b,CM,check,to_float
from report import BASE,joint,up,down,sqrtlo,elements,MASS
from sharp import constants

GRID=1<<156
RATE=1<<192
KAPPA=MASS[0]/1024

def force_coeff(rows):
    # The unperturbed squared-distance lower bound is restored before
    # taking a square root. A displacement of 0.001 per component then
    # costs less than .002 for a radius and .004 for a pair.
    l=[min(u['sq'][2*i] for u in rows) for i in range(45)]
    rs=down(sqrtlo(min(l[:9])*b(-48)-R('1e-30'))-R('0.002'),10**9)
    rp=down(sqrtlo(min(l[9:])*b(-48)-R('1e-30'))-R('0.004'),10**9)
    check(rs>=R('.27') and rp>=R('.12'),'tube distances')
    L=up(R('3.5')*KAPPA*((1+CM)/rs**3+2*CM/rp**3),10**9)
    Q=up(9*KAPPA*((1+CM)/rs**4+4*CM/rp**4),10**9)
    check(0<L<=8 and 0<Q<=80,'force constants')
    return L,Q,rs,rp

def weights(rows,kind='sharp'):
    if kind not in ('plain','sharp','distances'):raise ValueError('comparison method')
    B=max(t['B'] for t in rows)
    tails=[max(x) for x in zip(*(q['tail'] for q in rows))]
    L,Q,rs,rp=force_coeff(rows) if kind=='distances' else (R(8),R(80),R('.27'),R('.12'))
    E,D=(EB,DB) if kind=='plain' else constants(B,tails)
    # Round upwards to shorten the integer products.
    E,D=up(E,10**43),up(D,10**24)
    g=1-L*H*H/2
    check(g>=G and E<=EB and D<=DB,'refined input range')
    q=(8*H*U+H**2*E/2)/g
    out=[]
    for row in rows:
        t=row['end']-row['start']
        c=row['C']*R(t,4)/g
        p=(1+H)*row['B']/g
        A=c*(E+64*U+Q*q*q)
        B1=c*(D+64*K*V+2*Q*p*q)
        C1=c*Q*p*p
        # Moving coordinates r=z/GRID. The polynomial with these integer
        # coefficients divided by RATE bounds the increase in z.
        a=math.ceil(A*GRID*RATE)
        b0=math.ceil(B1*RATE)
        c0=math.ceil(C1*RATE/GRID)
        check(min(a,b0,c0)>0,'positive coefficients')
        out.append((a,b0,c0))
    check(B*R('1e-4')>0,'frame')
    spec=dict(method=kind,E=E,D=D,L=L,Q=Q,G=g,solar_radius=rs,pair_radius=rp,
          max_B=B,max_C=max(t['C'] for t in rows),initial_C=rows[0]['C'],
          cap_limit=math.floor(GRID*R('1e-15')/B),reach_p=(1+H)*B/g,reach_q=q)
    check(spec['reach_p']*R(spec['cap_limit'],GRID)+q<R('1e-12'),'cap for tube')
    return spec,out

def incr(coeff,z):
    a,d,f=coeff
    return (a+z*(d+f*z)+RATE-1)//RATE

def history(spec,ww,rho):
    check(isinstance(rho,(int,R)) and rho>=0,'radius')
    z=math.ceil((rho+U)*spec['initial_C']*GRID)
    high=spec['cap_limit']
    if z>high:return None
    h=[z]
    for coeff in ww:
        r=z
        for _ in range(80):
            y=z+incr(coeff,r)
            if y>high:return None
            if y<=r:break
            r=y
        else:return None
        h.append(r);z=r
    return h

def certify(rows,spec,ww,rho,h):
    check(len(h)==len(ww)+1==len(rows)+1,'truncated radius history')
    check((rho+U)*spec['initial_C']*GRID<=h[0],'initial radius')
    for j,(a,b0,c) in enumerate(ww):
        u,v=h[j:j+2]
        check(0<=u<=v<=spec['cap_limit'] and a+b0*v+c*v*v<=(v-u)*RATE,'block '+str(j))
    final=R(h[-1],GRID)
    p=spec['reach_p']*final+spec['reach_q']
    v=spec['max_B']*final
    check(p<R('1e-12') and v<=R('1e-15'),'annual conversion')
    return dict(rho=rho,initial=R(h[0],GRID),terminal=final,position=p,vertex=v)

def solve(rows,rho=None,kind='sharp',resolution=10**33,export=None):
    spec,w=weights(rows,kind)
    if rho is None:
        # Only the successful lower end is a mathematical claim. A failed
        # trial may be an artifact of rounding or the finite iteration cap.
        check(history(spec,w,0) is not None,'comparison cannot reach the end from zero')
        a,z=0,1
        while history(spec,w,R(z,resolution)) is not None:
            a=z;z*=4
        while z-a>1:
            t=(a+z)//2
            if history(spec,w,R(t,resolution)) is not None:a=t
            else:z=t
        rho=R(a,resolution)
    h=history(spec,w,rho)
    check(h is not None,'radius test inconclusive')
    d=certify(rows,spec,w,rho,h)
    if export:
        dst=Path(export)
        with dst.open('w') as f:
            print('SS9-RADII',len(w),GRID,RATE,rho,h[0],file=f)
            for k,(u,v,x) in enumerate(w):
                print(rows[k]['end'],u,v,x,h[k+1],file=f)
    return dict(parameters=spec,enclosure=d)

def analyze(paths,prefix=False,rho=None,kind='sharp',export=None,frame=BASE/'inputs/frame.txt'):
    rows,files=joint(paths,prefix,frame)
    data=solve(rows,rho,kind,export=export)
    table,dist=elements(rows,data['enclosure'])
    return dict(model='SS9-1969',years=rows[-1]['end']//128,files=files,**data,
        orbits=table,distances_AU=dist)
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('paths',nargs='+',type=Path);a.add_argument('--prefix',action='store_true')
    a.add_argument('--rho',type=R);a.add_argument('--export',type=Path)
    a.add_argument('--kind',choices=['plain','sharp','distances'],default='sharp')
    a.add_argument('--frame',type=Path,default=BASE/'inputs/frame.txt')
    a.add_argument('--exact',action='store_true')
    opt=a.parse_args()
    res=analyze(opt.paths,opt.prefix,opt.rho,opt.kind,opt.export,opt.frame)
    print(json.dumps(res if opt.exact else to_float(res),default=str,indent=2))
