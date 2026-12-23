"""Pin the independent long-horizon evaluator and its Lean environment."""
from paths import *
import argparse,shutil,json,hashlib


def objects(targets):
    pending=list(targets)
    done=set()
    while pending:
        mod=pending.pop()
        if mod in done:continue
        done.add(mod)
        local=mod.startswith('SS9L.')
        path=mod.replace('.','/')
        src=(OUT if local else FORMAL)/(path+'.lean')
        obj=(OUT/'objects' if local else FORMAL/'build')/path
        yield src
        yield obj.with_suffix('.olean')
        for extra in ('.ir','.olean.private','.olean.server','.ir.sig'):
            item=obj.with_suffix(extra)
            if item.is_file():yield item
        pending.extend(re.findall(r'^(?:public )?(?:meta )?import (SS9L?\.[\w.]+)',src.read_text(),re.M))


def artifacts():
    required=set(objects(['SS9L.Reach','SS9L.Samples','SS9L.Local','SS9L.Robust','SS9L.SizeResult']))
    required.update([FORMAL/'lean-toolchain',BASE/'blocks.py',BASE/'cluster.py',FORMAL/'build.py',
                     OUT/'producer.sha256',OUT/'libMillion.so'])
    for line in (OUT/'producer.sha256').read_text().splitlines():
        h,rel=line.split('  ',1)
        p=root/rel
        need(p.is_file() and sha(p)==h,'changed producer file '+rel)
        required.add(p)
    for f in HERE.iterdir():
        if f.is_file() and f.suffix in ('.sh','.py','.lean'):required.add(f)
    return sorted(required)


def identify():
    lean,version=b.toolchain()
    pack=Path(os.environ.get('SS9_PACKAGES',FORMAL/'.lake/packages')).resolve()
    lib=subprocess.check_output(['git','-C',pack/'mathlib','rev-parse','HEAD'],text=True).strip()
    need(lib=='56a005855ea17e0b0958f73ec801ae140b0a1679','Mathlib revision')
    return dict(toolchain=version,lean=sha(lean),
                library=sha(lean.parent.parent/'lib/lean/libleanshared.so'),mathlib=lib)


def freeze(dest):
    need(dest.resolve()!=root,'use an independent directory')
    paths=artifacts()
    dest.mkdir(parents=True,exist_ok=False)
    hashes={}
    for f in paths:
        rel=str(f.relative_to(root))
        target=dest/rel
        target.parent.mkdir(parents=True,exist_ok=True)
        need(f.is_file() and not f.is_symlink(),'unexpected file '+rel)
        h=sha(f)
        shutil.copy2(f,target)
        need(h==sha(target),'changed during copy '+rel)
        hashes[rel]=h
    b.dump(dest/'engine.json',dict(environment=identify(),files=hashes))
    print(len(paths),'files',sum(f.stat().st_size for f in paths),'bytes',sha(dest/'engine.json'))


def verify(full=True):
    path=root/'engine.json'
    obj=json.loads(path.read_text())
    need(obj['environment']==identify(),'Lean environment changed')
    if full:
        files=artifacts()
        need(set(str(f.relative_to(root)) for f in files)==set(obj['files']),'changed engine list')
    else:
        files=[OUT/'libMillion.so',OUT/'propose',OUT/'fixed/emit',OUT/'adaptive/emit',BASE/'blocks.py',
               BASE/'cluster.py',HERE/'pin.py',HERE/'paths.py',HERE/'grid.py']
    for f in files:
        need(sha(f)==obj['files'][str(f.relative_to(root))],'changed engine '+str(f))
    return sha(path)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out',nargs='?',type=Path,help='omit to verify a frozen engine')
    a=parser.parse_args()
    if a.out:freeze(a.out)
    else:print(verify())
