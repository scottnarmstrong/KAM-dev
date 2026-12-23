"""Verify the HR 8799 panels and save the Gauss data for the twist test.

The evolving local state and linear variation are recentered at exact
dyadics. Consecutive exact local flows need only meet up to small jumps.
"""
from basics import *
from series import panel
def powers():
    x,w=nodes(GAUSS)
    return AM([[t**j for t in x] for j in range(N+1)])
def sample(polys,U):
    q,y,z=polys
    columns=list(q)
    for F in (y,z):
        columns.extend(map(list,zip(*(t.entries() for t in F))))
    check(len(columns)==POINTS,'sampling length')
    m=AM(columns)*U
    data=bytearray()
    for a in m.transpose().entries():
        v=int((a.mid()*2**BITS).floor().unique_fmpz())
        check(abs(a-A((v,-BITS)))<A((1,1-BITS)),'sampling error')
        data.extend(v.to_bytes(WIDTH,'little',signed=True))
    check(len(data)==WIDTH*GAUSS*POINTS,'packing')
    return data

def generate(proposal,out,count=PANELS):
    setup()
    check(N==112 and HP==8 and RATIO==5 and GAUSS==34 and BITS==176 and WIDTH==24,
        'panel settings')
    check(A('0.001')*HP*(N+1)*A(RATIO)**(-N-1)+A('1e-80')<A('1e-77'),'state transition')
    check(20000*HP*(N+1)*A(RATIO)**(-N-1)+16*A('1e-80')<A('1e-71'),'matrix transition')
    U=powers()
    x=center(proposal)[:16]
    F=ID(16);G=ID(8)
    start=time.monotonic()
    stats=[]
    path=out/'gauss.bin'
    with path.open('xb') as f:
        for i in range(count):
            (x,F,G,rad),polys,data=panel(x,F,G)
            f.write(sample(polys,U))
            stats.append([float(t) for t in data]+[float(rad)])
            if (i+1)%10==0 or i+1==count:
                print(i+1,round(time.monotonic()-start,2),['%.6g'%v for v in stats[-1]],flush=True)
    check(count==PANELS,'trial run')
    last=dict(sampling_digest=digest(path),proposal_digest=digest(proposal),panel_count=count,
              precision=ctx.prec,flint=flint.__version__,x=savearr(AM([x])),F=savearr(F),G=savearr(G))
    (out/'endpoint.json').write_text(json.dumps(last,indent=2)+'\n')
    (out/'diagnostics.json').write_text(json.dumps(stats)+'\n')
    print('min S',min(t[0] for t in stats),'maxima',list(map(max,zip(*stats))),flush=True)
if __name__=='__main__':generate(Path(sys.argv[1]),Path(sys.argv[2]))
