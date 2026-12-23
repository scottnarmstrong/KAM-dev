"""Suggest a frame via Jacobi splitting or short, sampled training solutions.

No approximation quality is assumed. The step validator checks the dyadic
frame, inverse and polynomial defects on the actual run.
"""
from binary import *
import argparse, numpy as np
sys.path.insert(0,str(BASE/'src'))
from balance import fit
from choose import row

def scout(years,refine):
    from scout import evolve
    h=1/(4*refine)
    stride=max(1,years*STEPS//1024)
    check(STEPS*years%stride==0,'sample stride')
    init=np.column_stack((np.array(state,float),np.eye(K)))
    states=evolve(np.array(M,float),init,h,stride*refine,STEPS*years//stride,4)
    return np.concatenate([init[None],states])[:,:,1:]

def samples(folder,years):
    import struct
    frames=[]
    for i in range(years+1):
        p=(folder/f't{i}.bin').read_bytes()
        check(len(p)==16+K*24+16*K*K and struct.unpack_from('<QQ',p)==(MAGIC,i*STEPS),'sample')
        f=[int.from_bytes(p[k:k+16],'little',signed=True)*2.**-96
            for k in range(16+K*24,len(p),16)]
        frames.append(np.array(f).reshape(K,K))
    return np.array(frames) @ np.linalg.inv(frames[0])

def advice(H,stretch,opt):
    d=K
    stack=np.r_[H.reshape(-1,d)/math.sqrt(len(H)),.5*H[0]]
    _,s,Vh=np.linalg.svd(stack,full_matrices=False)
    A=Vh.T/s
    _,_,Wh=np.linalg.svd(H[0] @ A,full_matrices=False)
    A=A @ Wh.T
    r=np.max(row(np.linalg.inv(H @ A)),axis=0)
    rough=(A*r)
    bound=np.max(row(H @ rough))
    A=rough/bound
    ratio=1.
    if opt:
        T,history=fit(H @ A,np.linalg.inv(H @ A)/bound,iterations=25)
        A=A @ T
        ratio=history['optimized']/history['original']
    # Extrapolate linearly using the four large singular directions.
    _,sh,Vht=np.linalg.svd(stack,full_matrices=False)
    Z=Vht[:4]
    A=A+(1/stretch-1)*(Z.T @ (Z @ A))
    F=H @ A
    return A,dict(B=float(np.max(row(F))),C=float(np.max(row(np.linalg.inv(F)))),
                  sv=list(sh[:6]),optimization=ratio)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('out',type=Path)
    p.add_argument('--samples',type=Path)
    p.add_argument('--years',type=int,default=5)
    p.add_argument('--refine',type=int,default=4)
    p.add_argument('--stretch',type=float,default=1.)
    p.add_argument('--size',type=float,default=.4)
    p.add_argument('--optimize',action='store_true')
    a=p.parse_args()
    H=samples(a.samples,a.years) if a.samples else scout(a.years,a.refine)
    F,d=advice(H,a.stretch,a.optimize)
    F*=a.size/d['B']
    check(np.max(abs(F))<7.,'frame size')
    nums=np.rint(F*2**60).astype(np.int64)
    with a.out.open('x') as out:
        for i in nums: print(*i,file=out)
    print(json.dumps(d,indent=2))
