"""Pin the prebuilt K47 evaluator and all 250 checkpoints for a separate run."""
from certify import *
from specialize import HERE

def freeze(dest):
    check(not dest.exists(),'destination exists')
    before=dependencies()
    checkout=FORMAL.parent
    inputs=[FORMAL/'build.py',FORMAL/'lean-toolchain',FORMAL/'native/blocks.py']
    inputs+=[*HERE.glob('*.py'),*HERE.glob('*.sh'),*HERE.glob('*.lean')]
    inputs+=[OUT/p for p in ('emit','propose','emit.cpp','propose.rs','producer.sha256',
             'libK47Check.so','library.sha256')]
    ex=checkout/'exoplanets/kepler47'
    inputs+=[ex/'binary.py',ex/'table7.txt']
    inputs+=[ex/'results/250/run'/f't{i}.bin' for i in range(251)]
    for folder in ('K47','K47N','objects','generated'):
        inputs+=[p for p in (OUT/folder).rglob('*') if p.is_file()]
    dest.mkdir(parents=True)
    records=[]
    for src in sorted(set(inputs)):
        rel=src.relative_to(checkout)
        target=dest/rel
        target.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(src,target)
        if os.access(src,os.X_OK):target.chmod(0o750)
        h=b.sha(target)
        check(h==b.sha(src),'inconsistent copy')
        records.append(f'{h}  {rel}\n')
    check(dependencies()==before,'changed engine')
    (dest/'sources.sha256').write_text(''.join(records))
    print('K47 frozen',len(records),'files',before,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('dest',type=Path)
    freeze(p.parse_args().dest.resolve())
