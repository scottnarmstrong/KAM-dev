"""Optimize a proposed, constant right change of columns in a sampled variation.

Diagonal scaling is eliminated analytically. Smooth high powers approximate
the two maxima and a short L-BFGS iteration reduces the largest weighted
row sum. Reevaluate the unsmoothed problem on every supplied epoch after
each round. No output of this program is used as a proof bound.
"""
from pathlib import Path
import math,json,sys,time,argparse,hashlib
import numpy as np
from choose import counts,row

def soft(x,p,axis):
    m=x.max(axis=axis,keepdims=True)
    t=x/m
    a=np.sum(t**p,axis=axis,keepdims=True)**(1/p)
    out=(m*a).squeeze(axis)
    derivative=(t/a)**(p-1)
    return out,derivative

def evaluate(A,G,T,p,smooth):
    # A = (k*d) x d stacked forward matrices. G = k x d x d
    # inverse matrices already divided by the target inverse bound.
    n=T.shape[0]
    ti=np.linalg.inv(T)
    x=A @ T
    y=ti @ G
    xx=np.sqrt(x*x+smooth**2)
    yy=np.sqrt(y*y+smooth**2)
    c,dc=soft(yy.sum(axis=-1),p,0)
    val,df=soft(xx @ c,p,0)
    dx=(df[:,None]*c)*(x/xx)
    dy=(dc*(df @ xx))[:,:,None]*(y/yy)
    grad=A.T @ dx - ti.T @ (dy.transpose(1,0,2).reshape(n,-1) @ y.transpose(1,0,2).reshape(n,-1).T)
    return math.log(float(val)),grad/val

def reduce(A,G,T,p,smooth,iterations):
    vals=[]
    def f(t):return evaluate(A,G,t,p,smooth)
    val,g=f(T)
    vals.append(math.exp(val))
    hist=[]
    dot=lambda a,b: float((a*b).sum())
    for i in range(iterations):
        out=g.copy()
        pairs=[]
        for s,y,sy in reversed(hist):
            k=dot(s,out)/sy
            out-=k*y;pairs.append(k)
        if hist:
            s,y,sy=hist[-1]
            out*=sy/dot(y,y)
        else:
            out*=.015/max(1e-14,np.linalg.norm(out))
        for (s,y,sy),k in zip(hist,reversed(pairs)):
            out+=s*(k-dot(y,out)/sy)
        target=dot(out,g)
        if target<=1e-14:break
        for j in range(16):
            step=2.**-j
            new=T-step*out
            if np.linalg.cond(new)>1000:continue
            u,h=f(new)
            if u<val-1e-4*step*target:break
        else:break
        s,y=new-T,h-g
        sy=dot(s,y)
        if sy>1e-16:
            hist.append((s,y,sy))
            hist=hist[-12:]
        T,g,val=new,h,u
        vals.append(math.exp(val))
    return T,vals

def fit(F,G,rounds=(8,20,48,100),samples=80,iterations=40):
    n,d=F.shape[:2]
    T=np.eye(d)
    def score(V):
        g=np.max(row(np.linalg.inv(V) @ G),axis=0)
        x=row((F @ V)*g)
        return x.max(),g,x
    start,coef,xx=score(T)
    plain=T*coef
    champ,win=start,plain
    history=[]
    # Carry over some epochs producing the worst violations.
    critical=np.empty(0,dtype=int)
    for k,p in enumerate(rounds):
        Y=(np.linalg.inv(T) @ G)
        useful=np.argmax(row(Y),axis=0)
        worst=np.argsort(np.max(xx,axis=-1))[-16:]
        even=np.linspace(0,n-1,samples).astype(int)
        idx=np.unique(np.r_[critical,useful,worst,even])
        A=F[idx].reshape(-1,d)
        smooth=.00004/(2.**k)
        T,vals=reduce(A,G[idx],T,p,smooth,iterations)
        u,c,xx=score(T)
        critical=np.unique(np.r_[worst,np.argsort(xx.max(axis=-1))[-16:]])
        if u<champ:champ,win=u,T*c
        history.append(dict(iterations=len(vals)-1,selected=len(idx),power=p,scale=smooth,
            smooth_first=vals[0],smooth_last=vals[-1],unweighted_maximum=u,
            condition=float(np.linalg.cond(T))))
    return win,dict(original=float(start),optimized=float(champ),history=history)

def read(folder,t,C,frame=None):
    if frame is None:frame=folder/f'f{t}.txt'
    f=np.load(folder/f't{t}.npz')
    H=f['F']
    f0=np.loadtxt(frame)*2**-60
    Y=H @ np.linalg.solve(H[0],f0)
    Z=np.linalg.inv(Y)/C
    return H,Y,Z,f['tm']

def main(folder,t,C,out,frame,iterations,samples):
    timer=time.process_time()
    H,F,G,tm=read(folder,t,C,frame)
    T,stats=fit(F,G,samples=samples,iterations=iterations)
    L=F[0] @ T
    if np.max(abs(L))>=7.999:raise ValueError('frame overflow')
    Y=np.rint(L*2.**60).astype('i8')
    Z=H @ np.linalg.solve(H[0],Y*(2.**-60))
    c=row(np.linalg.inv(Z))
    w=row(Z)
    before=counts(F);after=counts(Z)
    if out.exists():raise ValueError('use a new path')
    np.savetxt(out,Y,fmt='%i')
    return dict(type='floating basis test only',folder=str(folder),training=t,samples=len(tm),
        before=before,after=after,ratio=math.prod(after)/math.prod(before),
        B_time=float(tm[np.argmax(w.max(axis=1))]),C_time=float(tm[np.argmax(c.max(axis=1))]),
        start=counts(Z[:1]),end=counts(Z[-1:]),largest_entry=float(abs(Z).max()),
        largest_per_body=np.max(w.reshape(len(Z),2,-1,3),axis=(0,1,3)).tolist(),
        frame_sha256=hashlib.sha256(out.read_bytes()).hexdigest(),
        seconds=time.process_time()-timer,**stats)
def gradient_check():
    rng=np.random.default_rng(954)
    for n in (2,7):
        a=rng.normal(size=(11*n,n))
        b=rng.normal(size=(11,n,n))
        t=np.eye(n)+.1*rng.normal(size=(n,n))
        for p in (4,32):
            val,g=evaluate(a,b,t,p,.03)
            for _ in range(6):
                d=rng.normal(size=t.shape)
                dt=1e-6
                err=abs((evaluate(a,b,t+dt*d,p,.03)[0]-evaluate(a,b,t-dt*d,p,.03)[0])/(2*dt)-np.sum(g*d))
                if err>1e-7:raise ArithmeticError(err)
    print('24 directional derivative checks passed.')
if __name__=='__main__':
    if sys.argv[1:]==['--test']:gradient_check();sys.exit()
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('folder',type=Path);a.add_argument('t',type=int);a.add_argument('C',type=float)
    a.add_argument('out',type=Path);a.add_argument('--frame',type=Path)
    a.add_argument('--iterations',type=int,default=40);a.add_argument('--samples',type=int,default=80)
    o=a.parse_args()
    print(json.dumps(main(o.folder,o.t,o.C,o.out,o.frame,o.iterations,o.samples),indent=2))
