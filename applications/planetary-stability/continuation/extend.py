"""Advance the adaptive ten-body integrator from an exact saved checkpoint.

Runs synchronously into a fresh path. A changed basis is optional and is
recomputed before launch. The operator must supply the entire earlier chain
to the audit, including when a new basis was used here.
"""
from chain import Path,ROOT,rel,FRAME,LONG,EXECUTABLE,read,sha,check,dependencies,proposal,checkpoint
from chain import DUAL,parallel_dependencies,engine_check,check_manifest
from fractions import Fraction as R
import json,os,sys,resource,subprocess,argparse

def hash_list(files):
    return ''.join(f'{sha(f)}  {rel(f)}\n' for f in sorted(set(files)))

def launch(start,years,out,basis=None,width=25,save=250,dual=False):
    start=start.resolve();out=out.resolve()
    check(0<width<=years and width<=save<=10**7 and years%save==save%width==0,'report and checkpoint grid')
    check(not out.exists() and out.is_relative_to(ROOT),'new output directory')
    check(start.is_relative_to(ROOT) and start.stem[1:].isdigit(),'checkpoint file')
    t=int(start.stem[1:])
    check(start.name==f't{t}.bin' and t+years<=10**7,'checkpoint date')
    old=checkpoint(start.parent,t)
    files=dependencies('SS9A')+[start,Path(__file__).resolve(),ROOT/'continuation/chain.py']
    exe=DUAL if dual else EXECUTABLE['SS9A']
    if dual:files+=parallel_dependencies()
    job=dict(start=rel(start),through=t+years,scheme='SS9A',engine='dual' if dual else 'serial')
    change=None
    if basis is not None:
        basis=basis.resolve()
        new,change=proposal(old,basis)
        check(change['year']==t and not change['identical'],'expected a real change of basis')
        folder=out/'join'
        job.update(original=rel(start),basis=rel(basis))
        files+=[basis,ROOT/'validate/rebase.py']
        start=folder/start.name
        job['start']=rel(start)
    out.mkdir(parents=True)
    if change:
        folder.mkdir()
        (folder/'join.json').write_text(json.dumps(change,indent=2,default=str)+'\n')
        start.write_bytes(new)
        files+=[start,folder/'join.json']
    before=hash_list(files)
    (out/'source.sha256').write_text(before)
    args=[rel(exe),rel(FRAME),str(years),str(width),str(save),rel(out),rel(start)]
    job['arguments']=args
    (out/'invocation.json').write_text(json.dumps(job,indent=2)+'\n')
    def limit():
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        resource.setrlimit(resource.RLIMIT_AS,(350000*1024,350000*1024))
    with (out/'timing.log').open('xb') as err,(out/'run.log').open('xb') as log:
        proc=subprocess.run(['/usr/bin/time','-v','chrt','-i','0','nice','-n','19',*args],
                            cwd=ROOT,stdout=log,stderr=err,preexec_fn=limit)
    check(hash_list(files)==before,'dependency changed during execution')
    (out/'exit').write_text(str(proc.returncode)+'\n')
    check(proc.returncode==0,'integration failed, inspect '+rel(out/'timing.log'))
    blocks,info=read(out)
    check(info['scheme']=='SS9A' and info['start']==t and info['through']==t+years,'unexpected run log')
    check(engine_check(job,(out/'timing.log').read_text(),check_manifest(out/'source.sha256'),
                       128*years)==exe,'solver diagnostics')
    check(checkpoint(out,t)==start.read_bytes(),'starting data mismatch')
    checkpoint(out,t+years)
    print(json.dumps(info,indent=2))
    print('Check the comparison on the entire sequence starting at year zero.')

if __name__=='__main__':
    os.umask(0o027)
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('start',type=Path)
    a.add_argument('years',type=int,help='additional Julian years')
    a.add_argument('out',type=Path)
    a.add_argument('--basis',type=Path,help='epoch basis for the first change from inputs/frame.txt')
    a.add_argument('--report',type=int,default=25)
    a.add_argument('--save',type=int,default=250)
    a.add_argument('--dual',action='store_true',help='overlap the nominal and tangent calculations')
    args=a.parse_args()
    launch(args.start,args.years,args.out,args.basis,args.report,args.save,args.dual)
