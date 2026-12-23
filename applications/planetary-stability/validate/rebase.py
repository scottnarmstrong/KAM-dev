"""Change only the linearized basis of an existing SS9 checkpoint.

A numerical training trajectory can supply an epoch frame, or the new
matrix can be supplied right at the checkpoint. Neither choice is trusted.
The connecting norm is checked with exact integers at the requested time.
"""
from pathlib import Path
import math,struct,hashlib,sys,json,argparse
from fractions import Fraction as R
import numpy as np
from report import BASE,check,sha,K,up,initial,to_float

DEN=1<<96
STATE=16+24*K
SIZE=STATE+16*K*K
def mat(z):
    check(len(z)==SIZE and z[:8]==b'SS901'+bytes(3),'SS9 file')
    x=[int.from_bytes(z[i:i+16],'little',signed=True) for i in range(STATE,len(z),16)]
    return [x[i:i+K] for i in range(0,K*K,K)]
def pack(F):
    check(len(F)==K and all(len(r)==K and all(abs(x)<16*DEN for x in r) for r in F),'matrix shape or range')
    return b''.join(int(n).to_bytes(16,'little',signed=True) for row in F for n in row)
def product(A,B):
    cols=list(zip(*B))
    return [[sum(x*y for x,y in zip(row,col)) for col in cols] for row in A]
def norm(A):return max(sum(map(abs,r)) for r in A)
def sub(A,B):
    return [[x-y for x,y in zip(r,s)] for r,s in zip(A,B)]
def scale(A,b):
    return [[x*b for x in row] for row in A]
def nearest(A,b):
    return [[(x+b//2)//b for x in row] for row in A]
def identity(s):
    return [[s*int(i==j) for j in range(K)] for i in range(K)]

def approximate_inverse(A):
    # Build P at 2^-96 using an integer Newton step. The resulting P
    # will be checked afresh. No assumptions on accuracy of this iteration.
    Z=np.linalg.inv(np.array(A,float)/float(DEN))
    P=[[round(z*DEN) for z in row] for row in Z]
    for _ in range(3):
        J=sub(identity(2*DEN**2),product(P,A))
        P=nearest(product(J,P),DEN**2)
    return P
def transition(old,new):
    check(old[:STATE]==new[:STATE],'date or nominal state changed at rebase')
    A=mat(old)
    F=mat(new)
    year=int.from_bytes(old[8:16],'little')
    check(year%128==0 and year<=1280000000,'date')
    P=approximate_inverse(F)
    e=norm(sub(identity(DEN**2),product(P,F)))
    check(e*1000<DEN**2 and 0<norm(F)<=64*DEN,'unusable new frame')
    C=R(norm(P)*DEN,DEN**2-e)
    check(C<1<<32,'inverse proposal too close to the arithmetic cutoff')
    L=R(norm(product(P,A)),DEN**2-e)
    if old==new:L=min(L,R(1))
    return dict(year=year//128,source=hashlib.sha256(old).hexdigest(),
              target=hashlib.sha256(new).hexdigest(),identical=(old==new),
              B=up(R(norm(F),DEN),10**12),C=up(C,10**6),
              inverse_residual=up(R(e,DEN**2),10**26),
              factor=up(L,10**10))

def transform(epoch_from,epoch_to):
    """Approximate change of columns U mapping one epoch basis to another."""
    A=mat(initial(epoch_from));B=mat(initial(epoch_to))
    P=approximate_inverse(A)
    U=nearest(product(P,B),DEN)
    # Residual correction prevents a very small epoch arithmetic error
    # in the new basis from exciting rapidly growing directions.
    for _ in range(2):
        J=sub(product(A,U),scale(B,DEN))
        U=sub(U,nearest(product(P,J),DEN**2))
    check(norm(sub(product(A,U),scale(B,DEN)))<10000*DEN,'column transform')
    return U
def proposal(raw,epoch_to,epoch_from=BASE/'inputs/frame.txt',at_join=False):
    if at_join:F=mat(initial(epoch_to))
    else:F=nearest(product(mat(raw),transform(epoch_from,epoch_to)),DEN)
    z=raw[:STATE]+pack(F)
    return z,transition(raw,z)
def create(source,frame,dst,original=BASE/'inputs/frame.txt',at_join=False):
    raw=source.read_bytes()
    z,r=proposal(raw,frame,original,at_join)
    check(not dst.exists(),'choose a new path')
    dst.mkdir(parents=True)
    tag='t'+str(r['year'])+'.bin'
    (dst/tag).write_bytes(z)
    r.update(file=tag,source_file=str(source),requested_frame=str(frame),
        requested_frame_sha256=sha(frame),epoch_input=sha(original),
        kind='checkpoint frame' if at_join else 'change of columns carried from epoch')
    (dst/'join.json').write_text(json.dumps(r,default=str,indent=2)+'\n')
    return r
if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('source',type=Path);a.add_argument('frame',type=Path)
    a.add_argument('out',type=Path);a.add_argument('--original',type=Path,default=BASE/'inputs/frame.txt')
    a.add_argument('--at-join',action='store_true',help='frame is trained starting at this exact checkpoint')
    o=a.parse_args()
    print(json.dumps(to_float(create(o.source,o.frame,o.out,o.original,o.at_join)),indent=2))
