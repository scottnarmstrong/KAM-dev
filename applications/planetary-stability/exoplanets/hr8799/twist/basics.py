"""Local arithmetic for the relative orbit in the HR 8799 model."""
import sys,json,time,math,hashlib
from pathlib import Path
from fractions import Fraction as R
DIR=Path(__file__).resolve().parent
sys.path.insert(0,str(DIR.parent))
from epoch import C,KAPPA,I,HERE,ROWS,COLS,UNIT
from itertools import combinations
from flint import arb as A,acb as Z,arb_mat as AM,acb_mat as ZM,ctx,arb_poly as AP
import flint
def check(ok,why):
    if not ok: raise ArithmeticError(why)
def digest(file):
    h=hashlib.sha256()
    with open(file,'rb') as f:
        for data in iter(lambda:f.read(2**19),b''): h.update(data)
    return h.hexdigest()
def rational(q):return A(q.numerator)/q.denominator
def ID(n):
    v=AM(n,n)
    for i in range(n):v[i,i]=1
    return v
def norm(M):
    return max(sum(v.abs_upper() for v in x).upper() for x in M.tolist())
def entry(M):
    return max(x.abs_upper() for x in M.entries())
def eps(e):return A(0,e)
def around(M,e):
    y=eps(e)
    return AM([[x+y for x in row] for row in M.tolist()])
def savearr(m):
    return [[list(map(int,x.mid().man_exp())) for x in r] for r in m.tolist()]
def readarr(m):
    return AM([[A(tuple(map(int,x))) for x in r] for r in m])
EDGES=[(i,4) for i in range(4)]+list(combinations(range(4),2))
def center(path):
    v=json.loads(path.read_text())
    check(v['bits']==320 and len(v['x'])==17,'state size')
    x=[A((int(t),-320)) for t in v['x']]
    old=json.loads((HERE/'orbit/proposal.json').read_text())
    check(old['den']==I and old['length_unit']==36 and old['period_scaled']==75,'units')
    check(R(old['kappa'])==KAPPA and list(map(R,old['masses']))==C,'mass conversion')
    check(R(old['time_unit'])==UNIT and old['rows']==ROWS and old['columns']==COLS,'return map')
    check(len(old['center'])==len(x),'proposal size')
    for j,k in enumerate(old['center']):
        diff=x[j]-A(k)/I
        check(abs(diff)<A('1e-31') and (j in COLS or diff==0),'choice of shooting variables')
    return x
def setup():
    ctx.prec=300
    ctx.threads=1
def polar(a):
    c=(1-a*a)/(1+a*a)
    s=2*a/(1+a*a)
    R0=AM(16,16)
    for i in range(16):
        R0[i,i]=c
        R0[i,i^1]=s if not i%2 else -s
    return R0
def nodes(n):
    data=[A.legendre_p_root(n,j,weight=True) for j in range(n)]
    x=[(1+r)/2 for r,w in data]
    w=[b/2 for r,b in data]
    check(0<x[-1] and x[0]<1 and all(t>0 for t in w),'Legendre quadrature domain')
    check(all(a>b for a,b in zip(x,x[1:])) and 1 in sum(w),'weights')
    return x,w
# Fixed panel parameters. Independent checks of all three include narrowing.
HP=8
N=112
RATIO=5
PANELS=75*HP
GAUSS=34
WIDTH=24
BITS=176
POINTS=8+8*16+4*8
