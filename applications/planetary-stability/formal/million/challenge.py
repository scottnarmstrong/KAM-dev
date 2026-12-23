"""Run Lean's arithmetic tests at specified independent numerical samples."""
from review import *


def selected(path,first=0,end=None):
    data=json.loads((path/'cases.json').read_text())
    rows=data['rows']
    need(data['type']=='independent dyadic initial conditions from numerical survey','case type')
    need(len(rows)==data['representative_count']==data['interval_count']+1,'case counts')
    need(rows[-1]['terminal'] and all(not r['terminal'] for r in rows[:-1]),'terminal sample')
    times=[r['tick'] for r in rows]
    need(times==sorted(set(times)) and SEAM<=times[0]<times[-1]<=LIMIT,'invalid time sequence')
    need(first>=0 and first<len(rows)-1 and (end is None or first<end<len(rows)),'sample indices')
    files=[]
    for r in rows[first:(end if end is not None else -1)]:
        t=r['tick']
        name=f'events/at{t}.bin' if t%STRIDE else f'knots/t{t//128}.bin'
        f=path/name
        need(r['file']==name and r['year']==t/128,'unexpected sample location')
        need(f.stat().st_size==16+54*24+16*54**2 and sha(f)==r['sha256'],'changed '+str(f))
        with f.open('rb') as fd:
            need(fd.read(16)==b'SS901'+bytes(3)+t.to_bytes(8,'little'),'sample clock')
        files.append(f)
    return files


def verify_cases(path,out,first,end,replay):
    files=selected(path,first,end)
    res=review(files,out,replay)
    res.update(cases=sha(path/'cases.json'),first=first,stop=first+len(files))
    return res


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('cases',type=Path)
    p.add_argument('out',type=Path)
    p.add_argument('--first',type=int,default=0)
    p.add_argument('--end',type=int,help='exclusive case number')
    p.add_argument('--ticks',type=int,default=1)
    p.add_argument('--group',type=int,default=64)
    p.add_argument('--full',action='store_true')
    p.add_argument('--audit',action='store_true')
    p.add_argument('--replay',action='store_true')
    a=p.parse_args()
    files=selected(a.cases,a.first,a.end)
    if not a.audit:run(files,a.out,a.ticks,a.group,not a.full)
    res=verify_cases(a.cases,a.out,a.first,a.end,a.replay)
    if not a.audit:b.dump(a.out/'coverage.json',res)
    else:
        saved=json.loads((a.out/'coverage.json').read_bytes())
        need({**saved,'proposals_replayed':a.replay}==res,'inconsistent results')
