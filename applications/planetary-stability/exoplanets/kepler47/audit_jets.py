"""Independent coefficient, force and observable tests at selected K47 dates."""
from report import *
import subprocess, tempfile
sys.path.insert(0,str(BASE/'validate'))
import independent
from configure import generate

def build(source,out,sanitize=False,opt='-O2'):
    flags=['g++',opt,'-march=native','-std=c++20','-fno-math-errno','-mprefer-vector-width=512',
           '-DSTATE_DEG=66','-DFRAME_DEG=36','-DKEEP_ANNUAL']
    if sanitize:
        flags+=['-fsanitize=undefined','-fno-sanitize-recover=all']
    else:
        flags+=['-fwrapv']
    subprocess.run(flags+[str(source),'-o',str(out)],check=True)

def compile_dump(tmp,sanitize=False):
    generate(tmp)
    s=(BASE/'validate'/'dump.cpp').read_text()
    # Report the enclosure for this one step, not for its predecessors.
    check(s.count('auto z=y;')==1,'dump interface')
    s=s.replace('auto z=y;', 'auto z=y; a=Trial{};')
    s=s.rstrip()[:-1]+'''
    for(auto x:a.nodes.mn)std::fprintf(stderr," %lld",(long long)x);
    for(auto x:a.nodes.mx)std::fprintf(stderr," %lld",(long long)x);
    for(auto x:a.nodes.turns)std::fprintf(stderr," %lld",(long long)x);
    std::fprintf(stderr,"\\n");
}\n'''
    (tmp/'dump.cpp').write_text(s)
    build(tmp/'dump.cpp',tmp/'dump',sanitize)

def audit(ck,exe,skip,half=0):
    # The independent implementation expects parameters in AU^3/year^2,
    # then divides by 1024. Pass the corresponding scaled values.
    mass1024=[1024*m for m in M]
    # Capture diagnostic fields from one actual invocation.
    args=[str(exe),str(ck),str(skip),str(half)]
    result=subprocess.run(args,capture_output=True,check=True)
    raw=list(map(int,result.stderr.split()))
    check(len(raw)==60,'jet observables')
    tape=exe.parent/'raw'
    tape.write_bytes(result.stdout)
    reader=exe.parent/'reader'
    reader.write_text('#!/bin/sh\nexec cat "$(dirname "$0")"/raw\n')
    reader.chmod(0o700)
    p,m,h,X,Y,SW,J,A=independent.load(ck,skip,half,reader,bodies=4)
    check((p,m)==(P,DG),'degree')
    full=independent.exact(p,m,h,X,Y,SW,J,A,True,mass1024)
    sample=independent.direct(X,Y,h,mass1024)
    sample_E,sample_D=defects(tuple([-151,-151,-151,-87,-91,-87,-87]*4+[-89,3,6]))
    check(sample['sample_max_accel']<sample_E and sample['sample_max_tangent_row']<sample_D,'sample defects')
    # Evaluate the full polynomial exactly at dyadic dates. Use only a
    # square root enclosure for the orbital energy.
    def fields(k):
        x=[sum(R(z[i],1<<160)*R(k,16)**n for n,z in enumerate(X)) for i in range(N)]
        v=[sum(R(z[i]*(n<<h),1<<160)*R(k,16)**(n-1)
               for n,z in enumerate(X) if n) for i in range(N)]
        def relative(row,j):
            return [row[3*j+i]-(alpha*row[i] if j else 0) for i in range(3)]
        dot=lambda a:sum(z*z for z in a)
        for j in range(4):
            q,u=relative(x,j),relative(v,j)
            s,V2=dot(q),dot(u)
            g=M[0]+M[1]+(M[j+1] if j else 0)
            hvec=[q[i-2]*u[i-1]-q[i-1]*u[i-2] for i in range(3)]
            for r in (lower_root(s,10**40),upper_root(s,10**40)):
                ia=2/r-V2/g
                vals=[s,ia,1-dot(hvec)*ia/g,hvec[2],dot(hvec[:2]),q[2],V2]
                for i,z in enumerate(vals,7*j):
                    check(raw[i]*GRID<=z<=raw[28+i]*GRID,('observable',k,j,i))
            yield q
    a=list(fields(0))
    for k in (1,4,8,12,15):list(fields(k))
    c=list(fields(16))
    for j in range(4):
        check(raw[56+j]==int(a[j][1]<0<c[j][1] and a[j][0]>0),'section')
    return dict(checkpoint=ck.name,skip=skip,half=half,**sample,**full)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('folder',type=Path)
    p.add_argument('samples',nargs='+',help='year:tick[:half]')
    p.add_argument('--sanitize',action='store_true')
    arg=p.parse_args()
    with tempfile.TemporaryDirectory() as d:
        compile_dump(Path(d),arg.sanitize)
        for word in arg.samples:
            y,*part=map(int,word.split(':'))
            print(json.dumps(audit(arg.folder/f't{y}.bin',Path(d)/'dump',*part)))
