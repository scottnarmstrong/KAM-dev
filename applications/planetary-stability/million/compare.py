"""Independent comparisons of the floating-point survey with real checkpoints."""
import argparse
import hashlib
from survey import *
from model import arrays


def inspect(d):
    info=json.loads((d/'result.json').read_bytes())
    check({p.name for p in d.iterdir()}=={'result.json',*info['data']},'unexpected file')
    for s,h in info['data'].items():check(sha(d/s)==h,'changed survey data '+s)
    preview=summary(d)
    check(all(info.get(k)==v for k,v in preview.items()),'extrema summary')
    meta,grid,knots,b,e=parse(d)
    check(all(sha(ROOT/k)==h for k,h in meta['inputs'].items()),'source or start changed')
    return meta,grid,knots,b,e


def invariants(grid):
    # Direct physical energy and angular momentum from barycentric positions.
    g=np.asarray([float(x) for x in M])
    energy=[];moment=[]
    for j in range(0,len(grid),4096):
        xyz=grid[j:j+4096,1:].reshape(-1,2,9,3)
        w=np.concatenate([np.zeros((len(xyz),2,1,3)),xyz],axis=2)
        w-=(w*g[None,None,:,None]).sum(axis=2,keepdims=True)/g.sum()
        q,v=w[:,0],32*w[:,1]
        h=(g*(v*v).sum(axis=2)).sum(axis=1)/2
        for i in range(1,10):
            for l in range(i):
                h-=g[i]*g[l]/np.linalg.norm(q[:,i]-q[:,l],axis=1)
        energy.append(h)
        moment.append((np.cross(q,v)*g[None,:,None]).sum(axis=1))
    e=np.concatenate(energy)
    m=np.concatenate(moment)
    return dict(count=len(grid),max_relative_energy_change=float(abs(e/e[0]-1).max()),
        max_relative_angular_momentum_change=float(np.linalg.norm(m-m[0],axis=1).max()/np.linalg.norm(m[0])))


def compare(d,path,through=None):
    meta,grid,knots,b,e=inspect(d)
    first=meta['start']
    if through is None:through=meta['through']
    f=meta['frequency']
    check(first<through<=meta['through'] and (through-first)%250==0,'overlap dates')
    check((ROOT/meta['checkpoint']).resolve()==(path/f't{first}.bin').resolve() or
          (ROOT/meta['checkpoint']).read_bytes()==checkpoint(path,first),'different first state')
    saved={}
    def read(file,n=None):
        with file.open('rb') as s:raw=s.read(n)
        saved[relative(file)]=dict(length=len(raw),sha256=hashlib.sha256(raw).hexdigest())
        return raw
    k=knots[knots[:,0]<=through*f]
    y=k[:,0].astype(int)//f
    originals=[]
    for t in y:
        raw=read(path/f't{t}.bin')
        check(raw==checkpoint(path,int(t)),'checkpoint structure')
        originals.append(unpack(raw))
    source=np.asarray(originals,dtype=float)
    F=source[:,:,1:]
    G=k[:,N+1:].reshape(-1,N,N)
    p,q=np.linalg.inv(F),np.linalg.inv(G)
    def norm(a):return np.linalg.norm(a,np.inf,axis=(-2,-1))
    def ext(value,years):
        i=int(np.argmax(value))
        return dict(year=float(years[i]),maximum=float(value[i]))
    # Include exactly the original header and complete blocks on this overlap.
    with (path/'run.log').open('rb') as r:
        raw=b''.join(r.readline() for _ in range(1+4*((through-first)//25)))
    check(read(path/'run.log',len(raw))==raw,'progress changed')
    lines=raw.decode('ascii').splitlines()
    check(int(lines[0].split()[5])==128*first,'initial clock')
    records=np.array([list(map(int,l.split()[1:])) for l in lines[1::4]])
    check(np.array_equal(records[:,1],np.arange(first+25,through+1,25)*128),'record dates')
    obs=read(path/'annual.bin',(through-first+1)*440)
    yearly=np.frombuffer(obs,dtype='<i8').reshape(-1,55)
    check(np.array_equal(yearly[:,0],np.arange(first,through+1)),'observations')
    part=grid[grid[:,0]<=through*f]
    dif=abs(part[:,1:]-yearly[::5,1:]*2.**-56)
    exact=records[:,4:6].astype(float)*np.array([2.**-48,2.**-29])
    approx=b[:len(records),1:3]
    dates=part[:,0]/f
    return dict(method='floating check against integer SS9A outputs',start=first,through=through,
        frames=len(k),blocks=len(records),positions=len(part),frequency=f,source=saved,
        survey=sha(d/'result.json'),max_difference=dict(
            position_AU=ext(dif[:,:27].max(axis=1),dates),
            velocity_AU_per_year=ext(dif[:,27:].max(axis=1)*32,dates),
            checkpoint_scaled=ext(abs(k[:,1:N+1]-source[:,:,0]).max(axis=1),y),
            frame_norm=ext(norm(F-G),y),inverse_relative=ext(norm(p-q)/norm(p),y),
            change_from_identity=ext(norm(p @ G - np.eye(N)),y)),
        norms=dict(integrator_max=exact.max(axis=0).tolist(),survey_max=approx.max(axis=0).tolist(),
            max_relative_difference_per_block=abs(approx/exact-1).max(axis=0).tolist(),
            note='block norm samples have different clocks when the validated integrator subdivides a tick'),
        overlap=invariants(part),whole_survey=invariants(grid))


if __name__=='__main__':
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('survey',type=Path)
    args.add_argument('reference',type=Path)
    args.add_argument('--through',type=int)
    args.add_argument('--out',type=Path)
    o=args.parse_args()
    res=compare(o.survey,o.reference,o.through)
    if o.out:save(o.out,res)
    print(json.dumps({k:v for k,v in res.items() if k!='source'},indent=2))
