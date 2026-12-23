"""Optional compressed storage for grid records.

The worker still emits the standard files with the original checker. Only
the placement of these files changes. After an interrupted calculation,
completed annual results can be recovered from individual temporary packs.
"""
import collections, hashlib, lzma, struct
from kit import *

MAGIC=b'SS9-PACK-01\n'
MAX_FILE=64<<20
MAX_RAW=192<<20
FILTERS=[dict(id=lzma.FILTER_LZMA2,preset=0,dict_size=1<<20)]


def filenames(span):
    mod=g.module(*span)
    return ('record.json',mod+'.lean',mod+'.log','left.txt',mod+'.olean','right.txt')


def serialize(signature,records):
    body=bytearray(MAGIC+bytes.fromhex(signature))
    for span,source in records:
        body.extend(struct.pack('<QQ',*span))
        for filename in filenames(span):
            f=source/filename
            length=f.stat().st_size
            need(0<length<=MAX_FILE and len(body)+length+4<=MAX_RAW,'unexpected file size')
            content=f.read_bytes()
            need(len(content)==length,'record changed during storage')
            body.extend(struct.pack('<I',length))
            body.extend(content)
    return hashlib.sha256(body).digest()+lzma.compress(body,filters=FILTERS)


def unpack(file,signature,spans,out):
    need(32<file.stat().st_size<=2*MAX_RAW,'unexpected pack size')
    raw=file.read_bytes()
    stream=lzma.LZMADecompressor(format=lzma.FORMAT_XZ,memlimit=64<<20)
    body=stream.decompress(raw[32:],max_length=MAX_RAW+1)
    need(len(body)<=MAX_RAW and stream.eof and not stream.unused_data and
         raw[:32]==hashlib.sha256(body).digest(),'damaged pack '+str(file))
    at=0
    def take(n):
        nonlocal at
        need(n>=0 and at+n<=len(body),'truncated pack')
        first=at
        at+=n
        return body[first:at]
    need(take(len(MAGIC))==MAGIC and take(32)==bytes.fromhex(signature),'wrong plan')
    for span in spans:
        need(struct.unpack('<QQ',take(16))==span,'wrong interval')
        folder=out/g.module(*span)
        folder.mkdir(parents=True)
        for filename in filenames(span):
            length=struct.unpack('<I',take(4))[0]
            need(0<length<=MAX_FILE,'invalid packed length')
            (folder/filename).write_bytes(take(length))
    need(at==len(body),'extra entries in pack')


def save(file,signature,records):
    """Atomic no-clobber publication in the destination filesystem."""
    records=list(records)
    need(bool(records),'cannot archive an empty group')
    data=serialize(signature,records)
    file.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=file.parent,prefix='.packing-') as name:
        pending=Path(name)/'new'
        pending.write_bytes(data)
        with tempfile.TemporaryDirectory() as test:
            dst=Path(test)
            unpack(pending,signature,[s for s,p in records],dst)
            for span,p in records:
                need(all((dst/g.module(*span)/f).read_bytes()==(p/f).read_bytes()
                         for f in filenames(span)),'pack round trip failed')
        os.link(pending,file)
    return len(data)


def group(grid,level,slot):
    width=LEAVES if level==0 else 1
    need(0<=level<len(grid.levels) and 0<=slot*width<grid.levels[level],'bad group')
    return [(grid.part(level,i),grid.children(level,i))
            for i in range(slot*width,min((slot+1)*width,grid.levels[level]))]


def address(grid,span):
    """Give singletons carried to another level their original storage index."""
    k=span[0]//grid.unit-grid.offset
    for level in range(len(grid.levels)):
        if grid.part(level,k)==span:
            return level,k//LEAVES if level==0 else k
        k//=grid.fanout
    raise ValueError('unknown interval '+str(span))


def packed(root,key):
    level,slot=key
    return root/f'level{level}'/f'slot{slot:05d}.xz'


class Access:
    """A local unpacking cache bounded independently of the duration."""
    def __init__(self,w,base,folder=None):
        self.w=w
        self.base=base
        self.root=folder if folder is not None else w.home/'compact'
        self.temp=base/'active'
        self.cache=collections.OrderedDict()
        self.pending=set()

    def path(self,span):
        name=g.module(*span)
        if span in self.pending:return self.temp/name
        key=address(self.w.grid,span)
        if key not in self.cache:
            while len(self.cache)>=2*self.w.grid.fanout+4:
                _,d=self.cache.popitem(last=False)
                shutil.rmtree(d)
            d=self.base/f'cache-{key[0]}-{key[1]}'
            members=group(self.w.grid,*key)
            unpack(packed(self.root,key),self.w.signature,[s for s,k in members],d)
            self.cache[key]=d
        self.cache.move_to_end(key)
        return self.cache[key]/name


@contextlib.contextmanager
def access(w,folder=None):
    original=w.path
    with tempfile.TemporaryDirectory() as name:
        a=Access(w,Path(name),folder)
        w.path=a.path
        try:yield a
        finally:w.path=original


def store_group(w,level,slot,root=None,copy=False):
    """Run a single task. The copy option archives already verified standard records."""
    members=group(w.grid,level,slot)
    first=slot*(LEAVES if level==0 else 1)
    key=(level,slot)
    carried=[len(ch)==1 for _,ch in members]
    source=w.path
    with access(w,root) as a:
        dst=packed(a.root,key)
        if any(carried):
            need(len(members)==1 and all(carried),'unexpected carried group')
            w.verify(members[0][0])
            return
        if dst.exists():
            for span,kids in members:w.verify(span,kids)
            print('Reused',dst.name,flush=True)
            return
        a.pending={s for s,children in members}
        def partial(span):
            return dst.with_suffix('.partial')/(g.module(*span)+'.xz')
        for s,kids in members:
            if copy:
                a.temp.mkdir(exist_ok=True)
                shutil.copytree(source(s),w.path(s))
                w.verify(s,kids)
            elif partial(s).exists():
                unpack(partial(s),w.signature,[s],a.temp)
                w.verify(s,kids)
        if not copy:
            default=w.store
            def preserve(tmp,span,mod,n,code,children,leaves):
                default(tmp,span,mod,n,code,children,leaves)
                if len(members)>1:
                    w.verify(span,children)
                    save(partial(span),w.signature,[(span,w.path(span))])
            w.store=preserve
            try:w.run(level,first,len(members))
            finally:w.store=default
        for span,kids in members:w.verify(span,kids)
        if not level:w.connection(None,[s for s,kids in members])
        size=save(dst,w.signature,[(s,w.path(s)) for s,kids in members])
        print('Saved',len(members),'records in',size,'bytes',flush=True)
        if len(members)>1 and not copy:
            for span,kids in members:partial(span).unlink(missing_ok=True)
            try:dst.with_suffix('.partial').rmdir()
            except FileNotFoundError:pass


def audited(w,parent,root=None):
    """Standard full audit with bounded unpacking space. Retain the checked root."""
    from conclusion import segment,Segment
    with access(w,root):
        part=segment(w)
        out=parent/part.name
        shutil.copytree(part.folder,out)
        resident=Segment(part.first,part.last,part.steps,out,part.leaves,part.center)
        need(resident.describe()==part.describe(),'root changed during audit')
    return resident


def conclude_compact(year,check):
    from conclusion import physical
    need(0<year<=HORIZON and year%SPAN==0,'target is a multiple of 50000 years')
    reference=seeds(year)
    with tempfile.TemporaryDirectory() as name:
        parts=[audited(worker(i,True,reference=reference),Path(name))
               for i in range(year//SPAN)]
        need(sum(len(p.leaves) for p in parts)==year,'missing annual decisions')
        return physical(WORK/f'certified{year}',parts,check)


def smoke(whole):
    """Interrupt a leaf task and check recovery, the joins and negative cases."""
    from conclusion import physical
    class Interrupted(Exception):pass
    width=32 if whole else 1
    with tempfile.TemporaryDirectory() as name:
        d=Path(name)
        h=d/'trial'
        g.plan(h,0,4*width,width,3,[DATA/'early'])
        w=g.worker(h,d,True)
        folder=w.home/'compact'
        base=w.store
        touched=[]
        def interrupt(tmp,span,*args):
            if len(touched)==2:raise Interrupted
            touched.append(span)
            base(tmp,span,*args)
        w.store=interrupt
        try:
            store_group(w,0,0)
        except Interrupted:pass
        else:raise ValueError('interruption test did not interrupt')
        leaf=packed(folder,(0,0))
        need(not leaf.exists() and len(list(leaf.with_suffix('.partial').glob('*.xz')))==2,
             'missing restart data')
        def resume(tmp,span,*args):
            need(span not in touched,'recomputed a finished result')
            touched.append(span)
            base(tmp,span,*args)
        w.store=resume
        store_group(w,0,0)
        need(len(touched)==4 and leaf.exists() and not leaf.with_suffix('.partial').exists(),
             'unexpected restart')
        store_group(w,0,0)
        for level,k in enumerate(w.grid.levels[1:],1):
            for slot in range(k):
                store_group(w,level,slot)
                store_group(w,level,slot)
        w.store=base
        root=audited(w,d/'resident')
        need(len(root.leaves)==4 and root.first==0 and root.last==4*width,'wrong audit root')
        if whole:
            first=physical(d/'test',[root])
            again=physical(d/'test',[root],True)
            need(first['olean']==again['olean'] and first['axioms']==again['axioms'],'reimport')
        raw=leaf.read_bytes()
        filename=d/'sample'
        for i,bad in enumerate([raw[:7],raw[:-1],raw+b'!',bytes([raw[0]^1])+raw[1:],
                                raw[:200]+bytes([raw[200]^4])+raw[201:],raw,raw]):
            filename.write_bytes(bad)
            spans=[s for s,kids in group(w.grid,0,0)]
            sig=w.signature
            if i==5:sig='ad'*32
            if i==6:spans.reverse()
            try:unpack(filename,sig,spans,d/f'wrong{i}')
            except (ValueError,lzma.LZMAError):pass
            else:raise ValueError('accepted invalid pack '+str(i))
        print('Passed resumption, singleton, two levels of joins and seven rejection tests.')


def early_keys(years):
    need(type(years) is int and LEAVES<=years<=SAVE and years%LEAVES==0,
         'prefix must be a multiple of 25 years between 25 and 250')
    return [(0,i) for i in range(years//LEAVES)]+[(1,i) for i in range(years//WIDTH)]


def early(w,years,origin=None,replay=False,expected=None):
    """Check a short prefix of the production grid anchored at the epoch."""
    from conclusion import physical,Segment
    keys=early_keys(years)
    need(w.grid.describe()==layout(0).describe() and len(keys)<=2*WIDTH,
         'need a bounded prefix of the first production stage')
    home=WORK/f'first{years}'
    with access(w,origin):
        annual=[w.grid.part(0,i) for i in range(years)]
        records={s:w.verify(s,[]) for s in annual}
        w.connection(None,annual)
        upper=[]
        for i in range(years//WIDTH):
            s,children=group(w.grid,1,i)[0]
            r=w.verify(s,children)
            ends=w.connection(s,children)
            need(all(b.digest(v)==r['artifacts'][k] for k,v in ends.items()) and
                 r['steps']==sum(records[c]['steps'] for c in children),'invalid prefix join')
            upper.append(s)
            records[s]=r
        if replay:
            need(all(records[s]['trimmed'] for s in annual),'starter replay format')
            with tempfile.TemporaryDirectory() as name:
                d=Path(name)
                with g.propose(w.home/'checkpoints/t0.bin',0,years*TICK,d/'log',True) as feed:
                    for s in annual:
                        r=records[s]
                        wire=d/'proposal.txt'
                        left,right,n=feed.take(s[1],wire)
                        need(n==r['steps'] and sha(wire)==r['proposal'] and
                             wire.stat().st_size==r['bytes'] and
                             left==(w.path(s)/'left.txt').read_bytes() and
                             right==(w.path(s)/'right.txt').read_bytes(),'starter replay mismatch')
                        wire.unlink()
            print('Reproduced',sum(records[s]['bytes'] for s in annual),'bytes of proposals.')
        parts=[Segment(*s,records[s]['steps'],w.path(s),w.grid.leaves(*s),w.center)
               for s in upper+annual[len(upper)*WIDTH:]]
        proof=physical(home,parts,check=(home/'LongCertified').exists())
        audit=physical(home,parts,check=True)
        need(audit['years']==audit['native_decisions']==years and
             audit['steps']==sum(records[s]['steps'] for s in annual),'incomplete prefix')
        output=home/'verified.json'
        checks=[proof]
        if expected is not None:checks.append(expected)
        if output.exists():checks.append(read(output))
        for v in checks:
            for k in ('years','steps','native_decisions','roots','engine','axioms','olean','theorems'):
                need(audit[k]==v[k],'different prefix proof '+k)
        if not output.exists():b.dump(output,audit)
    return audit


def prefix(years):
    """Only make higher joins. All required annual decisions must exist."""
    keys=early_keys(years)
    w=worker(0,True)
    with access(w):
        for i in range(years):w.verify(w.grid.part(0,i),[])
    for level,i in keys:
        if level:store_group(w,level,i)
    return early(w,years)


def starter(replay):
    """Check and install an optional initial prefix in compact storage."""
    origin=DATA/'starter'
    cfg=read(DATA/'identity.json').get('starter')
    need(cfg and sha(origin/'verified.json')==cfg['record'],'starter identity')
    expected=read(origin/'verified.json')
    years=expected['years']
    keys=early_keys(years)
    need(cfg['years']==years==expected['native_decisions'] and expected['engine']==g.pin.verify(),
         'starter name, length or checker')
    files={str(packed(origin,k).relative_to(origin)):sha(packed(origin,k)) for k in keys}
    need(files==cfg['files'],'starter file changed')
    w=create(0)
    early(w,years,origin,replay,expected)
    for k in keys:
        target=packed(w.home/'compact',k)
        digest=files[str(packed(origin,k).relative_to(origin))]
        if not target.exists():
            target.parent.mkdir(parents=True,exist_ok=True)
            with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
                temp=Path(tmp)/'copy'
                shutil.copyfile(packed(origin,k),temp)
                need(sha(temp)==digest,'starter copy failed')
                os.link(temp,target)
        need(sha(target)==digest,'incompatible existing compressed record')
    print(f'Checked and installed {years} annual proofs and {years//WIDTH} joins for work with --compact.')
