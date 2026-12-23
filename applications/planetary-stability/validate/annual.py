"""Read and audit the optional annual observable file independently of the ODE."""
import struct,hashlib
from pathlib import Path
from report import checkpoint,check
from interval import I,UNIT,BITS

REC = struct.Struct('<55q')

def _chunks(path,n,complete,digest):
    """Keep annual analysis equally practical for a million-year input."""
    with path.open('rb') as src:
        while n:
            want=min(n,1024*REC.size)
            raw=src.read(want)
            check(len(raw)==want, 'annual file size')
            if digest is not None:digest.update(raw)
            yield from REC.iter_unpack(raw)
            n-=want
        check(not complete or not src.read(1),'annual file size')

def records(paths, meta, save=False):
    """The log specifies how far data may be read. Overlaps agree exactly."""
    if len(paths) != len(meta):
        raise ValueError('annual metadata')
    last = None
    for folder,item in zip(paths,meta):
        start, end = item['start'], item['through']
        # A writer may have flushed part of an unreported block in prefix mode.
        n = REC.size*(end + 1 - start)
        f = folder/'annual.bin'
        digest=hashlib.sha256() if save else None
        cuts = {int(p.stem[1:]):p for p in folder.glob('t*.bin') if p.stem[1:].isdigit()}
        if start not in cuts or (item['complete'] and end not in cuts):
            raise ValueError('annual endpoint missing')
        for year,row in enumerate(_chunks(f,n,item['complete'],digest),start):
            check(row[0]==year,'annual record time')
            if year in cuts:
                raw = checkpoint(folder,year)
                want = tuple(int.from_bytes(raw[i:i+24],'little',signed=True)>>104
                             for i in range(16,16+54*24,24))
                check(row[1:]==want,'annual record disagrees with '+str(cuts[year]))
            if year==start and last is not None:
                check(row==last,'annual file join')
                continue
            last=row
            yield row
        if save:item['annual_sha256']=digest.hexdigest()

def coords(row,i):
    # The report verifies a phase component error <= 1e-15 at every node.
    # After adding the 2^-56 annual floor it remains < 2^-49.
    def get(x):
        return I(x<<(BITS-56)).inflate(UNIT>>49)
    if i<1 or i>9: raise ValueError(i)
    ix = 1+3*(i-1)
    return tuple(map(get,row[ix:ix+3])),tuple(map(get,row[ix+27:ix+30]))
