"""Reproduce an independently selectable section of a stored SS9 integration.

Check all reported integers, both binary endpoints and every saved annual
sample. A replay starting after year zero checks a segment conditional on
its supplied starting checkpoint. To check the entire result, start at
zero and replay every segment, including the contiguous later runs.
"""
from pathlib import Path
import tempfile, json, os, sys, subprocess, argparse, hashlib
from report import BASE,check,read,initial,checkpoint,sha
from annual import REC
from typing import NamedTuple,Callable

class Layout(NamedTuple):
    log: tuple
    snapshot: str
    stride: int
    record_bytes: int
    epoch: Callable
    load: Callable
    extra: Callable | None = None

SS9=Layout(('SS9',128,9),'annual.bin',1,REC.size,initial,checkpoint)

def slices(folder,prefix=False,layout=SS9):
    """Split only at checkpoints that are also completed block boundaries."""
    blocks,info=read(folder,prefix,layout.log)
    sy=layout.log[1]
    saved={int(f.stem[1:]) for f in folder.glob('t*.bin') if f.stem[1:].isdigit()}
    start=info['start']
    check(start in saved,'missing first checkpoint')
    out=[]
    prev=0
    for i,r in enumerate(blocks):
        year=r['end']//sy
        if year not in saved:continue
        width=blocks[prev]['end']//sy-start
        check(all((b['end']-b['start'])==sy*width for b in blocks[prev:i]) and
              (r['end']-r['start'])<=sy*width,'nonuniform reporting inside a segment')
        check(start%layout.stride==year%layout.stride==width%layout.stride==0,'snapshot alignment')
        out.append((start,year,width,prev,i+1))
        start=year
        prev=i+1
    check(not info['complete'] or start==info['through'],'missing last checkpoint')
    return info,out

def bytes_at(f,offset,n):
    with open(f,'rb') as s:
        s.seek(offset)
        z=s.read(n)
        check(len(z)==n,'short read '+str(f))
        return z

def replay(folder, starts, exe=BASE/'run-main', frame=BASE/'inputs/frame.txt', prefix=False,layout=SS9):
    info,parts=slices(folder,prefix,layout)
    selected=[p for p in parts if starts is None or p[0] in starts]
    check(bool(selected) and (starts is None or len(selected)==len(starts)),
          'choose completed checkpoint ranges with --list')
    stored=(folder/'run.log').read_bytes().splitlines(keepends=True)
    for start,end,width,i,j in selected:
        left=layout.load(folder,start)
        right=layout.load(folder,end)
        if start==0:check(left==layout.epoch(frame),'incorrect start at epoch')
        with tempfile.TemporaryDirectory(prefix='ss9-replay-') as name:
            tmp=Path(name)
            cmd=['nice','-n','19',str(exe.resolve()),str(frame.resolve()),str(end-start),
                 str(width),str((j-i)*width),name]
            if start:cmd.append(str((folder/f't{start}.bin').resolve()))
            with (tmp/'run.log').open('xb') as f:
                subprocess.run(cmd,stdout=f,check=True)
            data,meta=read(tmp,False,layout.log)
            check(meta['start']==start and meta['through']==end and len(data)==j-i,'time bounds')
            check(layout.load(tmp,start)==left and layout.load(tmp,end)==right,'endpoint differs')
            annual=(tmp/layout.snapshot).read_bytes()
            check(len(annual)==((end-start)//layout.stride+1)*layout.record_bytes,'replay sample size')
            index=(start-info['start'])//layout.stride
            aa=bytes_at(folder/layout.snapshot,index*layout.record_bytes,len(annual))
            check(annual==aa,'annual states differ')
            ref=stored[1+4*i:1+4*j]
            got=(tmp/'run.log').read_bytes().splitlines(keepends=True)[1:-1]
            if ref!=got:
                k=next((k for k,(a,b) in enumerate(zip(ref,got)) if a!=b),None)
                raise ArithmeticError(f'block summary differs at relative line {k}. '
                     'Endpoints and annual samples match. Check compiler and inverse proposals.')
            extra=layout.extra(folder,tmp,start,end) if layout.extra else {}
            yield dict(type='identical segment',run=info['path'],start=start,end=end,
                blocks=len(data),steps=sum(q['steps'] for q in data),executable=sha(exe),
                left=hashlib.sha256(left).hexdigest(),right=hashlib.sha256(right).hexdigest(),
                summaries=hashlib.sha256(b''.join(got)).hexdigest(),
                annual=hashlib.sha256(annual).hexdigest(),**extra)

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('folder',type=Path)
    g=a.add_mutually_exclusive_group(required=True)
    g.add_argument('--list',action='store_true',help='show available start and end years')
    g.add_argument('--from-year',type=int,nargs='+')
    g.add_argument('--all',action='store_true',help='full replay, can take many hours')
    a.add_argument('--prefix',action='store_true',help='allow checkpoints from an ongoing run')
    a.add_argument('--exe',type=Path,default=BASE/'run-main')
    a.add_argument('--frame',type=Path,default=BASE/'inputs/frame.txt')
    o=a.parse_args()
    if o.list:
        meta,parts=slices(o.folder,o.prefix)
        for t,u,width,i,j in parts:print(t,u)
        return
    for line in replay(o.folder,o.from_year,o.exe,o.frame,o.prefix):
        print(json.dumps(line),flush=True)
if __name__=='__main__':main()
