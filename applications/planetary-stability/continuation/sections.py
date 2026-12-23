"""Replay complete checkpoint ranges in either ten-body format."""
from chain import Path,ROOT,FRAME,EXECUTABLE,check,sha,read,initial,checkpoint,REC,rel
import argparse,subprocess,tempfile,hashlib,json
from replay import bytes_at

def sections(path,prefix=False):
    data,m=read(path,prefix)
    saved={int(f.stem[1:]) for f in path.glob('t*.bin') if f.stem[1:].isdigit()}
    start=m['start'];i=0
    check(start in saved,'initial checkpoint')
    out=[]
    for j,row in enumerate(data,1):
        end=row['end']//128
        if end not in saved: continue
        width=data[i]['end']//128-start
        check(all((r['end']-r['start'])==128*width for r in data[i:j-1]) and
              row['end']-row['start']<=128*width,'block width')
        out.append((start,end,width,i,j))
        i=j;start=end
    check(start==m['through'],'terminal checkpoint')
    return m,out

def repeat(path,starts=None,prefix=False,exe=None):
    info,parts=sections(path,prefix)
    year=info['start']
    if exe is None: exe=EXECUTABLE[info['scheme']]
    if starts is not None:
        parts=[p for p in parts if p[0] in starts]
        check(parts and len(parts)==len(starts),'missing or repeated section')
    rows=(path/'run.log').read_bytes().splitlines(keepends=True)
    for a,c,w,i,j in parts:
        left=checkpoint(path,a);right=checkpoint(path,c)
        if a==0:check(left==initial(FRAME),'epoch')
        with tempfile.TemporaryDirectory(prefix='ss9-repeat-') as name:
            folder=Path(name)
            cmd=['chrt','-i','0','nice','-n','19',str(exe.resolve()),str(FRAME),
                 str(c-a),str(w),str(w*(j-i)),name]
            if a:cmd.append(str((path/f't{a}.bin').resolve()))
            with (folder/'run.log').open('xb') as f:subprocess.run(cmd,stdout=f,check=True)
            data,m=read(folder)
            check((m['start'],m['through'],m['scheme'])==(a,c,info['scheme']),'replay scheme or dates')
            check(checkpoint(folder,a)==left and checkpoint(folder,c)==right,'replay endpoint')
            raw=bytes_at(path/'annual.bin',(a-year)*REC.size,(c-a+1)*REC.size)
            check(raw==(folder/'annual.bin').read_bytes(),'replay annual samples')
            block=rows[1+4*i:1+4*j]
            check(block==(folder/'run.log').read_bytes().splitlines(keepends=True)[1:-1],
                  'replay extrema')
            yield dict(type='identical segment',run=info['path'],start=a,end=c,blocks=j-i,
                       steps=sum(z['steps'] for z in data),scheme=m['scheme'],executable=sha(exe),
                       left=hashlib.sha256(left).hexdigest(),right=hashlib.sha256(right).hexdigest(),
                       summaries=hashlib.sha256(b''.join(block)).hexdigest(),
                       annual=hashlib.sha256(raw).hexdigest())

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('path',type=Path)
    opt=a.add_mutually_exclusive_group(required=True)
    opt.add_argument('--list',action='store_true')
    opt.add_argument('--all',action='store_true')
    opt.add_argument('--from-year',type=int,nargs='+')
    a.add_argument('--prefix',action='store_true')
    args=a.parse_args()
    if args.list:
        for lo,hi,*_ in sections(args.path,args.prefix)[1]:print(lo,hi)
    else:
        for z in repeat(args.path,args.from_year,args.prefix):print(json.dumps(z),flush=True)
