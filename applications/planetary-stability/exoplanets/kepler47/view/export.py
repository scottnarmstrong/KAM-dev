"""Produce a local, self-contained view of the first and last Julian years."""
from pathlib import Path
import sys, tempfile, subprocess as sp
VIEW=Path(__file__).resolve().parent
sys.path.insert(0,str(VIEW.parent))
from report import *
from configure import generate

ROOT=HERE/'results/250'
ARCH=ROOT/'run'
TIMES=(0,249)
BANDS={'b':('0.2787','0.2879'),'d':('0.6794','0.7160'),'c':('0.9196','1.0064')}

def collect():
    with tempfile.TemporaryDirectory() as work:
        tmp=Path(work)
        generate(tmp)
        check((tmp/'sources.sha256').read_bytes()==(ROOT/'sources.sha256').read_bytes(),'solver')
        exe=tmp/'sample'
        sp.run(['g++','-std=c++20','-O3','-march=native','-mprefer-vector-width=512','-fwrapv',
                '-DSTATE_DEG=66','-DFRAME_DEG=36','-I',tmp,VIEW/'sample.cpp','-o',exe],check=True)
        for year in TIMES:
            raw=sp.check_output([exe,ARCH/f't{year}.bin',tmp])
            check(checkpoint(tmp,year+1)==checkpoint(ARCH,year+1),'endpoint')
            check(len(raw)==(STEPS+1)*N*24,'frame count')
            (VIEW/f'q{year}.bin').write_bytes(raw)

def year_data(year,block):
    raw=(VIEW/f'q{year}.bin').read_bytes()
    check(len(raw)==(STEPS+1)*N*24,'length')
    check(raw[:24*N]==checkpoint(ARCH,year)[16:16+24*N] and
        raw[-24*N:]==checkpoint(ARCH,year+1)[16:16+24*N],'positions')
    result=[]
    prev=None
    counts=[0]*4
    for i in range(STEPS+1):
        a=raw[i*N*24:(i+1)*N*24]
        q=[R(int.from_bytes(a[j:j+24],'little',signed=True),2**162) for j in range(0,len(a),24)]
        q=[[R(0)]*3]+[q[j:j+3] for j in range(0,N,3)]
        center=[alpha*t for t in q[1]]
        xyz=[[x-y for x,y in zip(row,center)] for row in q]
        for j in (2,3,4):
            lo,hi=map(R,BANDS[NAMES[j]])
            check(lo**2 < sum(x*x for x in xyz[j]) < hi**2,'sample in band')
        if prev is not None:
            for j in range(1,5):
                if prev[j][1]<0<xyz[j][1] and prev[j][0]>0:counts[j-1]+=1
        # Order the coordinates as x,z,y of the paper. Convert to AU
        # on a 10^-8 grid. The display is an illustration.
        result.append([round(x*10**8) for a,b1,c in xyz for x in (a,b1,-c)])
        prev=xyz
    check(counts==block['turns'],'yearly ray crossing counts')
    return result

def render():
    report=run(ARCH,ROOT/'input.txt',R('1e-23'))
    for body,(lo,hi) in BANDS.items():
        a,c=report['orbits'][body]['radius_AU']
        check(R(lo)<a<c<R(hi),'outward rounding')
    check(report['stellar_radius_about_center_AU_max']<R('.062'),'star zone')
    blocks=read(ARCH/'run.log')
    data=[year_data(i,blocks[i]) for i in TIMES]
    html=(VIEW/'viewer.html.in').read_text()
    for key,value in [('BANDS',BANDS),('DATA',data),('YEARS',TIMES)]:
        check(html.count('@@'+key+'@@')==1,'template')
        html=html.replace('@@'+key+'@@',json.dumps(value,separators=(',',':')))
    (VIEW/'kepler47.html').write_text(html)

if __name__=='__main__':
    if '--collect' in sys.argv:collect()
    if '--data-only' not in sys.argv:render()
