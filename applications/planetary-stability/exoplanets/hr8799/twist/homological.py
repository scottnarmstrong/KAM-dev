"""Quadratic changes of variables on the energy and momentum levels."""
from levels import *
def level_inverse(M,a):
    rows=(ID(16)-M).tolist()
    f,g,D=a['f'],a['g'],a['D']
    L=AM([rows[i]+[-f[i,0],-g[i,0]] for i in ROWS]+[r+[0,0] for r in D.tolist()]
         +[[int(i==k) for i in range(18)] for k in (0,7)])
    U=L.inv()
    check(norm(U)<A('1e10'),'augmented system')
    return U
