"""Freeze the projection checker together with its proof files and checkpoints."""
from pathlib import Path
import argparse, os, shutil
import freeze
from turns import b, FORMAL, HERE, EXTRAS, check, dependencies

def copy(dest):
    before=dependencies()
    freeze.freeze(dest)
    root=FORMAL.parent
    files=[root/'exoplanets/kepler47/results/250/run/run.log',EXTRAS/'libK47Turn.so',
           EXTRAS/'lib.sha256',*(HERE/'Turn').glob('*.lean')]
    for folder in (EXTRAS,EXTRAS/'Turn'):
        files.extend(folder.glob('*.olean*'))
        files.extend(folder.glob('*.ir'))
    with (dest/'sources.sha256').open('a') as manifest:
        for path in sorted(files):
            rel=path.relative_to(root)
            output=dest/rel
            output.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(path,output)
            digest=b.sha(output)
            check(digest==b.sha(path),'changed dependency')
            print(digest+'  '+str(rel),file=manifest)
    check(dependencies()==before,'changed proof package')
    print('Copied',len(files),'additional files',before['extra'],flush=True)

if __name__=='__main__':
    os.umask(0o077)
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dest',type=Path)
    copy(parser.parse_args().dest.resolve())
