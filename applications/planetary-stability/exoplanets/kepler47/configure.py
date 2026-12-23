"""Specialize the SS9 dyadic step validator without touching its sources."""
from binary import *
from contextlib import redirect_stdout
sys.path.insert(0,str(BASE/'validate'))
from initial import emit

FILES = 'fixed.hpp sparse.hpp nominal.hpp jac.hpp transport.hpp tails.hpp vertices.hpp driver.cpp'.split()
def sub(s,old,new,n=1):
    check(s.count(old)==n,'source has changed: '+old)
    return s.replace(old,new)

def generate(dst):
    dst.mkdir(parents=True,exist_ok=True)
    (dst/'model.json').write_text(json.dumps(desc(),indent=2)+'\n')
    with (dst/'initial.h').open('w') as f,redirect_stdout(f):
        print('// Kepler-47, 1/4 AU, 1461/1024 days.')
        emit('initial_q',sum(Q,[]));emit('initial_v',sum(V,[]))
        emit('kappa',[M[0]]);emit('mass_fraction',[x/M[0] for x in M[1:]])
        print('constexpr i64 bary_weight = %d;'%round(alpha*2**50))
        mus=[M[0]+M[1]+(M[j] if j>1 else R(0)) for j in range(1,5)]
        print('constexpr i64 inverse_mu[4] = {%s};'%','.join(str(round(2**50/t)) for t in mus))
    (dst/'bands.hpp').write_bytes((HERE/'bands.hpp').read_bytes())
    for name in FILES:
        s=(BASE/'validate'/name).read_text()
        if name=='fixed.hpp':
            # Match the final empty line of the archived specialization.
            s=s.rstrip()+'\n\n'
            s=sub(s,'BODIES=9, N=27, K=54, EDGES=45','BODIES=4, N=12, K=24, EDGES=10')
            s=sub(s,'STEPS=128',f'STEPS={STEPS}')
            s=sub(s,'j=9 denotes Sun','j=4 denotes the primary')
        if name=='transport.hpp':
            s=sub(s,'int LD=56','int LD=24')
            s=sub(s,'unroll 7','unroll 3',4)
            s=sub(s,'e<7','e<3',4)
            s=sub(s,'lo[7]{},hi[7]{},mid[7]{}','lo[3]{},hi[3]{},mid[3]{}')
        if name=='tails.hpp':
            s=sub(s,'l<9?1:l<17?2','l<4?1:l<7?2')
            s=sub(s,'l<BODIES?76:16','l<BODIES?93:264')
        if name=='vertices.hpp':
            s=sub(s,'namespace ss {\nconstexpr int elements_n=27;','#include "bands.hpp"\nnamespace ss {')
            s=sub(s,'struct Nodes {','struct Nodes : Bands {')
            s=s[:s.index('    i64 mn[')]+s[s.index('    void frame('):]
            s=s[:s.index('    void note(')]+'    void add(const Path&,const Frame& f){frame(f);}\n'+s[s.index('    void display('):]
        if name=='driver.cpp':
            s=sub(s,'0x3130395353ULL',hex(MAGIC)+'ULL',2)
            s=sub(s,'SS9 1 %d','K47 1 %d')
            s=sub(s,'1280000000ULL','10240000000ULL',2)
            s=sub(s,'run-ss9','run-k47')
            s=sub(s,'    a.bounds=next;', '    a.bounds=next;\n    a.nodes.enclose(orbit);')
            s=sub(s,'    std::printf("\\nTAIL");',
                  '    std::printf("\\nTURNS");\n    for(auto count:n.turns)std::printf(" %" PRIu64,count);\n    std::printf("\\nTAIL");')
        (dst/name).write_text(s)
    names=FILES+['initial.h','model.json','bands.hpp']
    (dst/'sources.sha256').write_text(''.join(hashlib.sha256((dst/n).read_bytes()).hexdigest()+'  '+n+'\n' for n in sorted(names)))

if __name__=='__main__':
    generate(Path(sys.argv[1]) if len(sys.argv)>1 else HERE/'generated')
