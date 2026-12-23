"""Generate exact dyadic initial data. Round ties to even using Fraction."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from model import M,Q,V
def emit(name,data):
    print(f'const Real {name}[]={{')
    for x in data:
        z=round(x*(1<<160))
        assert abs(z)<1<<191 and abs(x*(1<<160)-z)<=1
        print(f'  make_real({z>>128},0x{(z>>64)%(1<<64):016x}ULL,0x{z%(1<<64):016x}ULL),')
    print('};')
if __name__=='__main__':
    print('// SS9-1969. AU, unit of time 1/32 Julian year. See src/model.py.')
    emit('initial_q', sum(Q,[]));emit('initial_v',[v/32 for v in sum(V,[])])
    emit('kappa',[M[0]/1024]);emit('mass_fraction',[x/M[0] for x in M[1:]])
