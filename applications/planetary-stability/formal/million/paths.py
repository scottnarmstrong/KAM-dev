"""Arithmetic proofs on a grid aligned to 250-year checkpoints.

Intervals use absolute 1/128-year ticks. Force an explicit match to the
checked change of basis at the seam. The proposal file cannot choose an
alternative frame at any of the three endpoints in the change-of-basis proof.
"""
from pathlib import Path
import contextlib,os,sys,subprocess,re,importlib.util
import tempfile
from generate import HERE,FORMAL,OUT
root=FORMAL.parent
TICK=128
LOW=TICK*125000
SEAM=TICK*150000
LIMIT=TICK*1000000
STRIDE=TICK*250
BASE=FORMAL/'native'
sys.path.insert(0,str(BASE))

def fresh(name):
    spec=importlib.util.spec_from_file_location('long_'+name,BASE/(name+'.py'))
    obj=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

# Set the search path and executable of the private worker instance. No
# changes are made to the original SS9 modules or to the imported proof terms.
b=fresh('blocks')
need=b.need
sha=b.sha
b.LIMIT=LIMIT
b.BIN=OUT
b.LIB=OUT/'libMillion.so'
prior=b.lean_path
b.lean_path=lambda:os.pathsep.join([str(OUT/'objects'),prior()])

def module(lo,hi):
    need(0<=lo<hi<=LIMIT and not lo<SEAM<hi,'a part cannot span the basis change')
    return f'LongFrom{lo}To{hi}'

def declared(s):
    need(re.fullmatch('LongFrom[0-9]+To[0-9]+',s),'not a proof module')
    return f'_private.{s}.0.{s}.{b.SUFFIX}'

b.decide_name=declared

def middle(file):
    raw=file.read_bytes()
    need(len(raw)==16+54*24+16*54*54 and raw[:8]==b'SS901'+bytes(3)
         and int.from_bytes(raw[8:16],'little')==SEAM,'checkpoint at the handover')
    values=[str(int.from_bytes(raw[i:i+24],'little',signed=True)) for i in range(16,16+54*24,24)]
    return '(fun k ↦ (['+','.join(values)+'] : List Int)[k]?.getD 0)'

def side(name,t,center):
    d=f'decode (include_str "{name}.txt")'
    if t==0:
        return '{ '+d+' with frame := SS9.Join.Later.first }'
    if t==SEAM:
        need(center is not None,'missing change of coordinates')
        frame='last' if name=='right' else 'later'
        return '{ '+d+' with frame := SS9.Join.Later.'+frame+', state := '+center+' }'
    return d

def source(lo,hi,n,children=(),center=None):
    mod=module(lo,hi)
    imports=''.join('import '+m+'\n' for m in children)
    if not children:imports+='public meta import SS9L.SizePath\n'
    if lo==0 or SEAM in (lo,hi):
        imports+='public import SS9.Join150\n'
        if not children:imports+='public meta import SS9.Join150\n'
    head=f'''module
public import SS9L.SizePath
{imports}
public section
namespace {mod}
open SS9L

@[expose] def left : SS9.Wide.Node := {side('left',lo,center)}
@[expose] def right : SS9.Wide.Node := {side('right',hi,center)}

'''
    fun=f'{lo} {hi} {n} left right'
    if not children:
        head+=f'''private def raw : String := include_str "proposal.txt"
private theorem passed : accept Size.test {lo} {hi} {n} left right raw.toUTF8 = true := by
  native_decide

'''
        proof='Size.accepted passed'
    else:
        def combine(parts):
            if len(parts)==1:return parts[0]+'.valid'
            i=len(parts)//2
            return '(Size.Part.join '+combine(parts[:i])+' '+combine(parts[i:])+')'
        need(len(children)>=2,'join needs children')
        proof=combine(children)
    return head+f'''theorem valid : Size.Part {fun} :=
  {proof}

#print axioms valid
end {mod}
end
'''

def finish(lo,hi):
    early=module(0,lo or hi)
    modules=[early]+([module(lo,hi)] if lo else [])
    end=hi//TICK
    need(hi%TICK==0 and lo in (0,SEAM),'final date')
    imports=''.join('import '+m+'\n' for m in modules)
    head=f'''module
public import SS9L.SizeResult
import Mathlib.Tactic.NormNum
{imports}
public section
namespace LongCertified
open SS9L SS9

'''
    if lo:
        later=modules[1]
        apply=f'{early}.valid.later {later}.valid ⟨rfl,rfl,rfl,rfl⟩'
    else:apply=f'{early}.valid.early'
    return head+f'''theorem nearby (x₀ : State 3) (box : ‖x₀ - initial‖ ≤ 1/10^32) :
    Size.Detailed x₀ {end} := by
  have H := {apply} (by decide) x₀ box
  norm_num at H
  exact H

theorem epoch : Size.Detailed initial {end} :=
  nearby initial (by simp)

#print axioms nearby
#print axioms epoch
end LongCertified
end
'''

@contextlib.contextmanager
def propose(file,lo,hi,log,trim=True):
    module(lo,hi)
    start=lo//STRIDE*STRIDE
    need(start<=lo<hi<=start+STRIDE,'must stay within a single saved interval')
    with file.open('rb') as f:
        need(f.read(8)==b'SS901'+bytes(3) and int.from_bytes(f.read(8),'little')==start,
             'wrong file clock')
    args=[OUT/('adaptive' if lo>=LOW else 'fixed')/'emit',file,str(lo-start),str(hi-lo)]
    cmd=[OUT/'propose','--framed']+(['--trim'] if trim else [])
    with log.open('wb') as fd,subprocess.Popen(args,stdout=subprocess.PIPE,stderr=fd) as emit:
        try:
            with subprocess.Popen(cmd,stdin=emit.stdout,stdout=subprocess.PIPE,stderr=fd) as rust:
                emit.stdout.close()
                try:
                    data=b.Proposals(rust.stdout,lo,hi)
                    yield data
                    data.finish()
                finally:
                    if rust.poll() is None and not rust.stdout.closed: rust.stdout.close()
                need(rust.wait()==0,'Rust proposal failed')
            need(emit.wait()==0,'replay failed')
        finally:
            if emit.poll() is None:emit.terminate()

def pilot(file,lo,hi,work,trim=True,center=None):
    need(hi-lo<=128,'use a single-year pilot')
    if SEAM in (lo,hi) and not center:center=middle(root/'results/to150000/t150000.bin')
    work.mkdir(parents=True,exist_ok=False)
    mod=module(lo,hi)
    with propose(file,lo,hi,work/'producer.log',trim) as data:
        left,right,n=data.take(hi,work/'proposal.txt')
    (work/'left.txt').write_bytes(left)
    (work/'right.txt').write_bytes(right)
    code=source(lo,hi,n,center=center)
    log,stats=b.compile_module(b.toolchain()[0],work,mod,code,{},True)
    b.check_log(log,[mod+'.valid'],[mod],True)
    record=dict(module=mod,path=str(file),sha256=sha(file),start=lo,stop=hi,steps=n,trim=trim,
                hint=sha(work/'proposal.txt'),stats=stats)
    b.dump(work/'sample.json',record)
    (work/'proposal.txt').unlink()
    print(mod,n,stats,flush=True)

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file',type=Path)
    parser.add_argument('start',type=int)
    parser.add_argument('stop',type=int)
    parser.add_argument('folder',type=Path)
    parser.add_argument('--full',action='store_true')
    a=parser.parse_args()
    pilot(a.file,a.start,a.stop,a.folder,not a.full)
