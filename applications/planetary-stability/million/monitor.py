"""Run the same survey with additional read-only pointwise diagnostics."""
import survey
from survey import *
import os

DIR=ROOT/'million'
BIN=FLOW.parent
PROGRAM=BIN/'monitored'
STAMP=BIN/'monitored.json'
NATIVE=['c++','-std=c++20','-march=native','-O3','-fno-math-errno','-ffp-contract=fast',
        '-mprefer-vector-width=512','-Wall','-Wextra','-Wpedantic','-Werror']


def prepared():
    code=(DIR/'survey.cpp').read_text()
    for before,after in [
        ('int run(const char* input',(DIR/'geometry.hpp').read_text()+'\nint run(const char* input'),
        ('    Sample u,best[metrics];','    Geometric monitor(path);\n    Sample u,best[metrics];'),
        ('        system.sample(u.x,u.F);','        system.sample(u.x,u.F);\n        monitor.inspect(u,system);'),
        ('if(l && (y%25==0||l==total))shortTerm.save(blocks,u.tick);',
         'if(l && (y%25==0||l==total)){shortTerm.save(blocks,u.tick);monitor.flush(u.tick);}'),
        ('    for(auto out:{knots','    monitor.finish();\n    for(auto out:{knots')]:
        check(code.count(before)==1,'wrong insertion point')
        code=code.replace(before,after)
    return code


def identity():
    files=[DIR/'survey.cpp',DIR/'survey.py',DIR/'geometry.hpp',DIR/'monitor.py',
           PROGRAM.with_suffix('.cpp'),PROGRAM]
    return {relative(f):sha(f) for f in files}


def build():
    BIN.mkdir(parents=True,exist_ok=True)
    cpp=PROGRAM.with_suffix('.cpp')
    cpp.write_text(prepared())
    args=NATIVE+[relative(cpp),'-o',relative(PROGRAM)]
    subprocess.run(args,cwd=ROOT,check=True)
    with STAMP.open('w') as f:json.dump(dict(inputs=identity(),cmd=args,
        compiler=subprocess.check_output([NATIVE[0],'--version'],text=True).splitlines()[0]),
        f,indent=2)


def verify():
    check(json.loads(STAMP.read_text())['inputs']==identity(),'modified instrumented build')
    check(prepared()==PROGRAM.with_suffix('.cpp').read_text(),'different C++ source')
    return sha(STAMP)


def execute(a):
    first=verify()
    orig=survey.FLOW
    survey.FLOW=PROGRAM
    try:survey.run(a)
    finally:survey.FLOW=orig
    check(verify()==first,'changed during computation')
    meta=dict(build=first,result=sha(a.out/'result.json'),inputs=identity())
    save(a.out.with_suffix('.monitor.json'),meta)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    sub=p.add_subparsers(dest='action',required=True)
    sub.add_parser('build')
    z=sub.add_parser('run')
    z.add_argument('path',type=Path)
    z.add_argument('start',type=int)
    z.add_argument('through',type=int)
    z.add_argument('out',type=Path)
    z.add_argument('--frequency',type=int,default=128)
    z.add_argument('--inverse-stride',type=int,default=1)
    z.add_argument('--window',type=int,default=1000)
    a=p.parse_args()
    if a.action=='build':build()
    else:execute(a)
