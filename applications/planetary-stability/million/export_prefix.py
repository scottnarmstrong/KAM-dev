#!/usr/bin/env python3
"""Make a compact starter for the same proof engine from a trusted production kit.

Run ./run prefix N in the kit first. The destination contains pack/level0,
pack/level1 and verified.json. An optional --replay regenerates witnesses.
It does not run the compiled Lean arithmetic decisions again.
"""
import argparse
import json
from pathlib import Path
import shutil
import sys
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("kit",type=Path)
    parser.add_argument("destination",type=Path)
    parser.add_argument("--years",type=int,default=250)
    parser.add_argument("--replay",action="store_true")
    parser.add_argument("--audit",action="store_true",help="only check an existing export")
    args = parser.parse_args()
    kit = args.kit.resolve()
    target = args.destination.absolute()
    if not args.audit and (target.exists() or target.is_symlink()):
        raise FileExistsError(target)
    sys.path.insert(0,str(kit/"tools"))
    import compact as c
    c.need(c.KIT==kit and not c.read(c.DATA/"identity.json").get("pilot",False),
           "need a production kit")
    keys = c.early_keys(args.years)
    worker = c.worker(0,True)
    result = c.WORK/f"first{args.years}"/"verified.json"
    stamp = c.read(result)
    c.need(stamp["engine"]==c.g.pin.verify() and
           stamp["years"]==stamp["native_decisions"]==args.years,"wrong prefix")
    files = {Path("verified.json"):result}
    for key in keys:
        src = c.packed(worker.home/"compact",key)
        files[Path("pack")/src.relative_to(worker.home/"compact")] = src
    hashes = {k:c.sha(v) for k,v in files.items()}

    def verify(path):
        c.need({f.relative_to(path) for f in path.rglob("*") if f.is_file()}==set(files),
               "unexpected or missing files")
        c.need(all(not (path/f).is_symlink() and c.sha(path/f)==val for f,val in hashes.items()),
               "a prefix file changed")
        c.early(worker,args.years,path/"pack",args.replay,stamp)
        c.need(all(c.sha(source)==hashes[k] for k,source in files.items()),
               "source changed during export")

    if args.audit:
        verify(target)
    else:
        target.parent.mkdir(parents=True,exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target.parent) as tmp:
            out = Path(tmp)/"starter"
            for rel,src in files.items():
                (out/rel).parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(src,out/rel)
            verify(out)
            if target.exists() or target.is_symlink():
                raise FileExistsError(target)
            out.rename(target)
    print(json.dumps(dict(years=args.years,accepted_steps=stamp["steps"],files=len(files),
                          checked_import=True,proposals_replayed=args.replay)))


if __name__=="__main__":
    main()
