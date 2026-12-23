"""Record three outward-rounded observables at each anniversary."""

from pathlib import Path
from report import check
from interval import UNIT
from collect import digests
import hashlib,struct,json

ROOT=Path(__file__).resolve().parents[1]
SCALE=1<<30
D=UNIT//SCALE
KEYS=('sin_phi','cos_phi','cos_omega')
PACK=struct.Struct('<iii')
def sample(row,full):
    return struct.pack('<55q',*row) if full else struct.pack('<13q',row[0],*row[22:28],*row[49:55])
def encode(z):
    def one(name):
        x=z[name]
        a=x.lo//D
        check(-2*SCALE<a<2*SCALE and x.hi<=(a+2)*D,'observable precision')
        return a
    return PACK.pack(*(one(n) for n in KEYS))
class Record:
    def __init__(self,out,years,full):
        self.out=out
        check(full,'annual ten-body data required')
        self.full=full
        self.years=years
        self.step=1 if full else 5
        self.count=0
        self.rows=hashlib.sha256()
    def __enter__(self):
        self.out.mkdir(parents=True,exist_ok=False)
        self.file=(self.out/'samples.bin').open('xb')
        return self
    def add(self,row,z):
        check(row[0]==self.step*self.count,'observation epochs')
        self.rows.update(sample(row,self.full))
        self.file.write(encode(z))
        self.count+=1
    def __exit__(self,typ,val,tb):
        self.file.close()
        if typ is not None:return
        check(self.years==(self.count-1)*self.step,'time span')
        info=dict(full=self.full,years=self.years,step=self.step,count=self.count,keys=KEYS,
                 scale=SCALE,right_slack=2,source=self.rows.hexdigest())
        (self.out/'meta.json').write_text(json.dumps(info,indent=2)+'\n')
        files=[Path(__file__).resolve()]
        files+=[ROOT/'validate'/n for n in ('resonance.py','interval.py','annual.py','report.py')]
        files+=[ROOT/'src/model.py']
        digests(files,self.out/'inputs.sha256')
        digests([p for p in self.out.iterdir() if p.is_file()],self.out/'outputs.sha256')
