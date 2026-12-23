"""Propose the initial frame using a tangent scout in AU and 32 AU/yr.

Whiten the stacked history, align axes to the epoch singular directions,
then equalize the peak inverse row norms. The validator assumes no accuracy.
"""
import numpy as np
from pathlib import Path
import sys,json,time
def row(M):
    return abs(M).sum(axis=-1)
def proposal(H,limit):
    n=len(H)
    stack=np.r_[H.reshape(-1,54)/np.sqrt(n),.5*H[0]]
    _,s,Vh=np.linalg.svd(stack,full_matrices=False)
    A=Vh.T/s
    _,_,Wh=np.linalg.svd(H[0] @ A,full_matrices=False)
    A=A @ Wh.T
    r=np.max(row(np.linalg.inv(H @ A)),axis=0)
    F=H @ (A*(r/limit))
    return F
def counts(X):
    return [float(row(X).max()),float(row(np.linalg.inv(X)).max())]
if __name__=='__main__':
    a,b,c=sys.argv[1:]
    H=np.load(a)
    F=proposal(H,float(c))
    assert np.max(abs(F[0]))<7
    Y=np.rint(F[0]*(2.**60)).astype(np.int64)
    rounded=H @ np.linalg.solve(H[0],Y*(2.**-60))
    print(json.dumps(dict(path=a,training=len(H),original=counts(H),selected=counts(F),rounded=counts(rounded),
          largest_entry=float(abs(rounded).max()),maximum_by_body=np.max(row(rounded).reshape(len(H),2,9,3),axis=(0,1,3)).tolist())))
    np.savetxt(b,Y,fmt='%i')
