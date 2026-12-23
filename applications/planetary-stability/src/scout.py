"""Exploratory integrations. These floating-point results cannot certify a time interval."""
from model import BASE, NAMES, arrays
import ctypes as C, time, sys, json, argparse, math
from pathlib import Path
import numpy as np
E=C.CDLL(str(BASE/'scout.so')).evolve
cp=C.c_void_p
E.argtypes=[C.c_int,C.c_int,cp,cp,C.c_double,C.c_int,C.c_int,C.c_int,cp]
E.restype=C.c_int
def evolve(mass,X,dt,ticks,batches,order=2):
    n=len(mass)-1
    if X.shape[0]!=6*n or X.ndim!=2: raise ValueError('bad input')
    m=X.shape[1]-1
    g=np.ascontiguousarray(mass,dtype='d')
    u=np.array(X,dtype='d',order='C',copy=True)
    y=np.empty((batches,6*n,m+1))
    e=E(n,m,g.ctypes.data,u.ctypes.data,dt,ticks,batches,order,y.ctypes.data)
    if e or not np.isfinite(y).all(): raise ArithmeticError('Jacobi failure '+str(e))
    return y
def system(bodies='123456789'):
    mm,q,v=arrays()
    ix=np.array([int(b)-1 for b in bodies])
    assert len(set(bodies))==len(bodies) and np.all(ix>=0)
    return mm[np.r_[0,ix+1]],np.r_[q[ix].ravel(),v[ix].ravel()]
def units(bodies):
    a0=np.array([.387,.723,1.,1.524,5.20,9.54,19.2,30.,39.5])
    a=a0[[int(b)-1 for b in bodies]]
    return np.repeat(np.r_[a,np.sqrt(arrays()[0][0]/a)],3)
def H(m,x):
    n=len(m)-1
    q,v=x.reshape(-1,2,n,3).transpose(1,0,2,3)
    p=np.sum(m[1:,None]*v,axis=1)
    K=(np.sum(m[1:,None]*v**2,axis=(1,2))-np.sum(p*p,axis=1)/sum(m))/2
    R=np.sum(q*m[1:,None],axis=1)/sum(m)
    J=np.sum(np.cross(q,v)*m[1:,None],axis=1)-np.cross(R,p)
    pos=np.concatenate([np.zeros((len(x),1,3)),q],axis=1)
    i,j=np.triu_indices(n+1,1)
    d=np.linalg.norm(pos[:,i]-pos[:,j],axis=2)
    U=-(m[i]*m[j]/d).sum(axis=1)
    return K+U,J,d
def accel(m,x):
    q=np.vstack((np.zeros((1,3)),x[:len(x)//2].reshape(-1,3)))
    d=q[:,None,:]-q[None,:,:]
    d3=np.linalg.norm(d,axis=2)**3
    np.fill_diagonal(d3,1.)
    a=np.sum(-m[None,:,None]*d/d3[:,:,None],axis=1)
    return (a[1:]-a[0]).ravel()
def observables(m,x):
    n=len(m)-1
    q,v=x.reshape(-1,2,n,3).transpose(1,0,2,3)
    r=np.linalg.norm(q,axis=2)
    H=np.cross(q,v)
    h2=np.linalg.norm(H,axis=2)
    inc=np.degrees(np.arctan2(np.linalg.norm(H[:,:,:2],axis=2),H[:,:,2]))
    gm=m[0]+m[1:]
    a=1/(2/r-np.sum(v*v,axis=2)/gm)
    eccvec=np.cross(v,H)/gm[None,:,None]-q/r[:,:,None]
    e=np.linalg.norm(eccvec,axis=2)
    return r,a,e,inc
def resonance(m,x):
    # Last two bodies must be Neptune and Pluto. Mean longitudes use the
    # geometrical heliocentric velocity and the Sun + body GM.
    n=len(m)-1
    q,v=x.reshape(-1,2,n,3).transpose(1,0,2,3)[:,:,-2:]
    H=np.cross(q,v)
    N=np.cross(np.array([0.,0.,1.]),H)
    gm=m[0]+m[-2:]
    r=np.linalg.norm(q,axis=2)
    a=1/(2/r-np.sum(v*v,axis=2)/gm)
    evec=np.cross(v,H)/gm[None,:,None]-q/r[:,:,None]
    e=np.linalg.norm(evec,axis=2)
    node=np.arctan2(N[:,:,1],N[:,:,0])
    om=np.arctan2(np.sum(np.cross(N,evec)*H,axis=2)/np.linalg.norm(H,axis=2),np.sum(N*evec,axis=2))
    E=np.arctan2(np.sum(q*v,axis=2)/np.sqrt(gm*a),1-r/a)
    lon=node+om+E-e*np.sin(E)
    return np.degrees(3*lon[:,1]-2*lon[:,0]-node[:,1]-om[:,1])%360
def skew(m,s):
    G=np.kron(np.diag(m[1:])-np.outer(m[1:],m[1:])/sum(m),np.eye(3))
    Z=np.zeros_like(G)
    return s[:,None]*np.block([[Z,G],[-G,Z]])*s
def rowmax(x): return float(np.max(np.abs(x).sum(axis=-1)))
def test():
    g=np.random.default_rng(413)
    for bs in ['1','567','5678','56789','123456789']:
        m,x=system(bs);s=units(bs)
        n=len(x);F=np.diag(s);W=skew(m,s);f=g.uniform(-1,1,n)
        X=np.c_[x,F]
        for order in [2,4]:
            z=evolve(m,X,1/128,12,1,order)[0]
            z0=evolve(m,z,-1/128,12,1,order)[0]
            back=rowmax((z0-X)/s[:,None])
            D=z[:,1:]/s[:,None]
            sym=rowmax(D.T@W@D-W)/rowmax(W)
            h=1e-5
            def phi(t):
                return evolve(m,(x+t*s*f)[:,None],1/128,12,1,order)[0,:,0]/s
            fd=(8*(phi(h)-phi(-h))-(phi(2*h)-phi(-2*h)))/(12*h)
            derr=float(np.max(abs(D@f-fd)))
            eps=2.**-17
            G=(evolve(m,x[:,None],eps,1,1,order)[0,:,0]-evolve(m,x[:,None],-eps,1,1,order)[0,:,0])/(2*eps)
            force=float(np.max(abs(G-np.r_[x[n//2:],accel(m,x)])/s))
            assert back<1e-10 and sym<1e-11 and derr<1e-7 and force<1e-6
            print(bs,order, 'inverse, symplectic, derivative, ODE', *(f'{t:.3e}' for t in (back,sym,derr,force)))
    m,x=system()
    arr=[]
    for order in [2,4]:
        P=[evolve(m,x[:,None],1/h,h,1,order)[0,:,0] for h in (256,512,1024,2048)]
        errors=[np.max(abs((a-b)/s)) for a,b in zip(P[:-1],P[1:])]
        print('order',order,'one-year step halving',list(map(float,errors)))
        assert errors[-1]<errors[0]/10
        arr.append(P[-1])
    assert np.max(abs((arr[0]-arr[1])/s))<2e-6
    for order in [2,4]:
        for tangent in [False,True]:
            y=np.c_[x,np.diag(s)] if tangent else x[:,None]
            t=time.process_time()
            r=evolve(m,y,1/64,64,100,order)
            t=time.process_time()-t
            print(order,'tangent',tangent,'seconds per 100 years',round(t,5),'projected h/Myr',round(t*1e4/3600,3))
if __name__=='__main__' and '--test' in sys.argv: test()
