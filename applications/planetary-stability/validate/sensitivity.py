"""Rigorous finite-time amplification tests for one fixed SS9 basis.

Bound the derivative along the exact nonlinear solutions in a box. The
input max norm uses positions in AU and velocities in AU per Julian year.
The requested output consists of the positions only, or an indicated row.
"""
from pathlib import Path
import math,json,argparse
from fractions import Fraction as R
from report import BASE,NAMES,K,check,up,down,to_float,checkpoint,joint,sha
from rebase import mat,product,DEN,approximate_inverse,sub,identity,norm
from integrated import charge,constants,bounds
from majorants import U,V,H,EB,DB

SCALE=1<<200
NN=K//2
def enclose(par,t,rho,inv):
    B,C=par['B'],par['C']
    a=min(C,inv)*rho+C*U
    p,q=constants(par,B)
    x=R(math.ceil(a*SCALE),SCALE)
    for k in range(100):
        if B*x>R('1e-15'):raise ArithmeticError('box too large')
        y=R(math.ceil((a+charge(par,t,B,C,x))*SCALE),SCALE)
        if y<=x:break
        x=y
    else:raise ArithmeticError('failed iteration')
    check(a+charge(par,t,B,C,x)<=x and B*x+8*U<R('1e-4') and p*x+q<R('1e-12'),'comparison')
    return x,p*x+q,charge(par,t,B,C,x)

def initial_map(raw):
    A=mat(raw)
    P=approximate_inverse(A)
    d=R(norm(sub(identity(DEN**2),product(P,A))),DEN**2)
    s=[[v*(32 if j<NN else 1) for j,v in enumerate(r)] for r in P]
    check(0<=d<R('1e-16'),'epoch inverse')
    r=R(norm(s),DEN*32)/(1-d)
    return s,d,up(r,10**8)
def endpoint_map(raw,P):
    T=mat(raw)
    L=product(T,P)
    denom=DEN*DEN*32
    # Return rows in AU first, followed by velocities in AU/y.
    result=[]
    for j,(r,c) in enumerate(zip(T,L)):
        unit=1 if j<NN else 32
        a=[R(unit*x,denom) for x in c]
        result.append((sum(map(abs,a)),R(unit*sum(map(abs,r)),DEN),a))
    return result

def one(par,scaled_t,rho,err,inv,rows):
    check(type(rho) in (R,int) and rho>=0,'rho')
    x,z,delta=enclose(par,scaled_t,rho,inv)
    y=par['variation']['Y']
    Dtrue=par['D']+2*par['Q']*z*y
    beta=up(par['C']*scaled_t/par['G']*(Dtrue+64*K*V),10**20)
    check(0<beta<1,'linear bound')
    factor=up((err+beta/(1-beta))*inv,10**12)
    def summarize(indices,f=factor):
        scores=[(a-f*b0,a+f*b0,j) for j in indices for a,b0,_ in [rows[j]]]
        l,_,j=max(scores)
        upper=max(v for _,v,_ in scores)
        co=rows[j][2]
        low=down(max(R(0),l),10**6);high=up(upper,10**6)
        return dict(gain=[low,high],witness_row=j,
           output_name=NAMES[1+(j%NN)//3]+' '+'xyz'[j%3]+(' velocity' if j>=NN else ' position'),
           row_error=up(f*rows[j][1],10**7),
           sign_vector=''.join('+' if c>0 else '-' if c<0 else '0' for c in co))
    planets={n:summarize(range(3*i,3*i+3)) for i,n in enumerate(NAMES[1:])}
    best=summarize(range(NN));vel=summarize(range(NN,K))
    # Uniform estimate at every real time, using the local position row bound.
    tmax=(1+H)*par['B']*inv/((1-beta)*par['G'])
    # For a true variation the acceleration is J(q) dq. The same
    # double integration as for the state uses its exact initial velocity.
    whole=up(tmax,10**6)
    direct=None
    if rho:
        # A separate finite difference enclosure uses two nonlinear
        # error estimates, avoiding differentiation of the flow.
        _,_,central=enclose(par,scaled_t,0,inv)
        cf=up(err*inv+(delta+central)/rho,10**12)
        bound=summarize(range(NN),cf)
        direct=dict(coefficient_factor=cf,position=bound,
             with_derivative=summarize(range(NN),min(cf,factor)),
             supremum_AU=[r*rho for r in bound['gain']])
    return dict(rho=rho,cap=x,position_slack=z,beta=beta,finite_difference=direct,
         coefficient_factor=factor,final_position=best,final_speed=vel,
         by_planet=planets,all_times_position_upper=whole,
         final_position_supremum_AU=[r*rho for r in best['gain']])
def analyze(paths,prefix=False,radii=(0,R('1e-30'),R('1e-27')),frame=BASE/'inputs/frame.txt'):
    blocks,files=joint(paths,prefix,frame)
    years=files[-1]['through']
    raw=checkpoint(paths[-1],years)
    p=bounds(blocks)
    check(p['D']<=DB and p['E']<=EB,'integrated bounds')
    q,d,c=initial_map(checkpoint(paths[0],0))
    M=endpoint_map(raw,q)
    return dict(model='SS9-1969',years=years,files=files,epoch_inverse_defect=d,
        end_sha256=sha(paths[-1]/f't{years}.bin'),physical_input_inverse=c,
        input='max norm in AU and AU/Julian year, heliocentric',
        parameters=p,boxes=[one(p,32*years,r,d,c,M) for r in radii])
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('paths',nargs='+',type=Path);a.add_argument('--prefix',action='store_true')
    a.add_argument('--frame',type=Path,default=BASE/'inputs/frame.txt');a.add_argument('--exact',action='store_true')
    a.add_argument('--radii',nargs='+',type=R,default=[0,R('1e-30'),R('1e-27')])
    opt=a.parse_args()
    res=analyze(opt.paths,opt.prefix,opt.radii,opt.frame)
    print(json.dumps(res if opt.exact else to_float(res),default=str,indent=2))
