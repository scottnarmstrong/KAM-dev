"""Build the independent numerical integration from the epoch data.

On the unit interval use the eight Gauss nodes c_i and their Lagrange
polynomials l_i. A_ij is the integral of l_j up to c_i and b_j its integral
up to one. The second order equation gives the position stages using A^2.
The numerical constants are regenerated and split into two binary64 parts.
"""
from pathlib import Path
import json,sys,hashlib,subprocess
import mpmath as mp
HERE=Path(__file__).parent.resolve()
ROOT=HERE.parents[1]
OUT=ROOT/'build/million/collocation'
sys.path.insert(0,str(ROOT/'src'))
from model import M,Q,V,manifest

def need(ok,message):
    if not ok: raise ValueError(message)


def tableau():
    n=8
    t,w=mp.gauss_quadrature(n,'legendre')
    c=[(x+1)/2 for x in t]
    b=[x/2 for x in w]
    A=mp.matrix(n,n)
    for j in range(n):
        co=[mp.mpf(1)]
        for k in range(n):
            if k==j:continue
            co=[(a-c[k]*q)/(c[j]-c[k]) for a,q in zip([0]+co,co+[0],strict=True)]
        for i in range(n):
            A[i,j]=sum(a*c[i]**(k+1)/(k+1) for k,a in enumerate(co))
    def close(x,y):
        need(abs(x-y)<mp.mpf('1e-73'),'collocation identity')
    for k in range(2*n):
        close(sum(b[j]*c[j]**k for j in range(n)),mp.mpf(1)/(k+1))
    for j in range(n):
        for k in range(n):
            close(sum(A[j,i]*c[i]**k for i in range(n)),c[j]**(k+1)/(k+1))
            close(b[j]*A[j,k]+b[k]*A[k,j],b[j]*b[k])
        close(sum(b[i]*A[i,j] for i in range(n)),b[j]*(1-c[j]))
    return c,A*A,b,[b[i]*(1-c[i]) for i in range(n)]


def values():
    need(json.loads((ROOT/'inputs/model.json').read_text())==manifest(),'model manifest')
    def number(x):return mp.mpf(x.numerator)/x.denominator
    g=list(map(number,M))
    rows=[]
    for group in Q,V:
        a=[[mp.mpf(0)]*3]+[list(map(number,r)) for r in group]
        center=[sum(m*r[i] for m,r in zip(g,a,strict=True))/sum(g) for i in range(3)]
        rows.append([x-center[i] for r in a for i,x in enumerate(r)])
        for k in range(3):
            need(abs(sum(g[i]*rows[-1][3*i+k] for i in range(10)))<mp.mpf('1e-80'),
                 'mass centre')
    return g,*rows


def split(x):
    a=float(x)
    b=float(x-mp.mpf(a))
    need(abs(mp.mpf(a)+mp.mpf(b)-x)<=mp.mpf('2e-32')*abs(x),'two-part constant')
    return a.hex(),b.hex()


def source():
    def scalar(x):return '{'+','.join(split(x))+'}'
    def vector(v):
        a,b=zip(*(split(x) for x in v),strict=True)
        return '{{'+','.join(a)+'},{'+','.join(b)+'}}'
    with mp.workdps(96):
        g,q,v=values()
        c,a,b,d=tableau()
        rows=['// Generated from the project data and the collocation identities.']
        for name,val in [('mass',g),('initial_q',q),('initial_v',v)]:
            rows.append(f'constexpr Number {name}[{len(val)}] = {{\n    '+
                        ',\n    '.join(map(scalar,val))+'\n};')
        for name,val in [('nodes',c),('weights',b),('weights_q',d)]:
            rows.append('constexpr Pair '+name+' = '+vector(val)+';')
        rows.append('constexpr Pair kernel[8] = {\n    '+
                    ',\n    '.join(vector(a[:,i]) for i in range(8))+'\n};')
    return '\n'.join(rows)+'\n'


def sha(path):
    with path.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()


def run():
    OUT.mkdir(exist_ok=True,parents=True)
    (OUT/'table.h').write_text(source())
    args=['g++','-std=c++20','-O3','-march=native','-mprefer-vector-width=512','-Wall','-Wextra',
          '-Werror','-fno-math-errno','-fno-associative-math','-ffp-contract=off','-I'+str(OUT),
          str(HERE/'step.cpp'),'-o',str(OUT/'direct')]
    subprocess.run(args,cwd=ROOT,check=True)
    refs=[HERE/'step.cpp',HERE/'build.py',OUT/'direct',OUT/'table.h',ROOT/'src/model.py',
          ROOT/'inputs/model.json']
    record=dict(command=args,mpmath=mp.__version__,inputs={str(f.relative_to(ROOT)):sha(f) for f in refs},
                compiler=subprocess.check_output([args[0],'--version'],text=True).splitlines()[0])
    (OUT/'build.json').write_text(json.dumps(record,indent=2)+'\n')


def verify():
    info=json.loads((OUT/'build.json').read_bytes())
    need((OUT/'table.h').read_text()==source(),'different model or constants')
    need(all(sha(ROOT/f)==v for f,v in info['inputs'].items()),'changed inputs')
    return sha(OUT/'build.json')


if __name__=='__main__':run()
