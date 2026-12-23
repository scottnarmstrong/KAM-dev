"""Independent test of the direct method before a long numerical run."""
from build import *
import numpy as np
from fractions import Fraction


def reference(freq):
    """Solve the first implicit step with independent multiprecision operations."""
    with mp.workdps(96):
        n=8
        m,q,v=values()
        c,a,b,d=tableau()
        h=mp.mpf(1)/freq
        q0=mp.matrix([[q[k]+x*h*v[k] for k in range(30)] for x in c])
        approx=q0
        for iteration in range(40):
            f=mp.matrix(n,30)
            for i in range(10):
                for j in range(i):
                    for row in range(n):
                        p=[approx[row,3*i+k]-approx[row,3*j+k] for k in range(3)]
                        dist=mp.sqrt(sum(t*t for t in p))
                        for k in range(3):
                            z=p[k]/dist**3
                            f[row,3*i+k]-=m[j]*z
                            f[row,3*j+k]+=m[i]*z
            y=q0+h**2*a*f
            change=max(abs(y[i,k]-approx[i,k]) for i in range(n) for k in range(30))
            approx=y
            if change<mp.mpf('1e-58'):break
        else:raise ValueError('implicit stages did not converge')
        x=[q[k]+h*v[k]+h**2*sum(f[i,k]*d[i] for i in range(n)) for k in range(30)]
        w=[v[k]+h*sum(f[i,k]*b[i] for i in range(n)) for k in range(30)]
        return x+w,iteration+1


def state(raw):
    need(len(raw)==120,'coordinate count')
    a=[Fraction(float.fromhex(r)) for r in raw]
    return np.array([x+y for x,y in zip(a[::2],a[1::2],strict=True)],dtype=object)


def relative(s):
    v=s.reshape(2,10,3)
    return (v[:,1:]-v[:,:1]).reshape(54)


def fixed(source,t):
    with source.open('rb') as f:raw=f.read(16+54*24)
    need(raw[:16]==b'SS901'+bytes(3)+(128*t).to_bytes(8,'little'),'checkpoint date')
    return np.array([Fraction(int.from_bytes(raw[16+k*24:40+k*24],'little',signed=True),
                           1<<(160 if k<27 else 155)) for k in range(54)],dtype=object)


def run(home,filed):
    home.mkdir(exist_ok=False,parents=True)
    identity=verify()
    checks=[]
    for freq,r,f in [(128,6,6),(256,6,5)]:
        n=250*freq
        text=subprocess.check_output([OUT/'direct','--test',str(n),str(freq),str(r),str(f)],text=True)
        (home/f'test{freq}.log').write_text(text)
        one,more,last,back=text.splitlines()
        start=state(one.split()[1:])
        x,iterations=reference(freq)
        with mp.workdps(65):
            first=float(max(abs(mp.mpf(q.numerator)/q.denominator-a) for q,a in zip(start,x,strict=True)))
        need(first<1e-27,'first step')
        final=state(last.split()[1:])
        needed=json.loads((ROOT/'reports/overlap.json').read_text())['archive']['results/main/t250.bin']
        need(sha(filed)==needed, 'use the original 250-year checkpoint')
        diff=abs(relative(final)-fixed(filed,250))
        check=dict(steps_per_year=freq,reference_iterations=iterations,
                   first_step_max=first,steps=n,end_checkpoint=sha(filed),
                   position_AU=float(max(diff[:27])),speed_AU_year=float(max(diff[27:])))
        for s in (more,back):check.update(dict(zip(s.split()[::2],map(float,s.split()[1::2]),strict=True)))
        need(check['reverse']<1e-21 and check['iterations']<1e-21,'iteration or round trip')
        # Preserve the C++ iteration diagnostic separately from the settings.
        check['iteration_counts']=[r,f]
        checks.append(check)
        print(check,flush=True)
    need(checks[0]['position_AU']<2e-18 and
         checks[1]['position_AU']<checks[0]['position_AU']/10000,'step refinement')
    need(identity==verify(),'modified build')
    (home/'result.json').write_text(json.dumps(dict(build=identity,checks=checks),indent=2)+'\n')


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out',type=Path)
    parser.add_argument('checkpoint',type=Path,help='early/t250.bin from checkpoints.py')
    args=parser.parse_args()
    run(args.out,args.checkpoint)
