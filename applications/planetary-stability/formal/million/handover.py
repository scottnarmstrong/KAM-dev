"""Replay a small interrupted example on both sides of the actual basis change.

No witness is supplied for the omitted intervals. The final statement
makes both missing pieces explicit.
"""
from paths import *
import json

def example(folder,dirs):
    records=[json.loads((d/'sample.json').read_text()) for d in dirs]
    arts={r['module']:d/(r['module']+'.olean') for r,d in zip(records,dirs,strict=True)}
    A,B,C,D=[r['module'] for r in records]
    need([A,B,C,D]==[module(0,128),module(SEAM,SEAM+128),module(21760000,21760128),
                      module(SEAM-4,SEAM)],'unexpected intervals')
    code='module\npublic import SS9L.SizeResult\n'+''.join('public import '+m+'\n' for m in arts)+f'''
public section
namespace Handover
open SS9L SS9

theorem same : Interface {A}.left {D}.right {B}.left :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem interrupted {{n m : ℕ}}
    (firstPart : Size.Part 128 19199996 n {A}.right {D}.left)
    (secondPart : Size.Part 19200128 21760000 m {B}.right {C}.left) :
    Size.Detailed initial 170001 := by
  have P := ({A}.valid.join firstPart).join {D}.valid
  have Q := ({B}.valid.join secondPart).join {C}.valid
  have h := P.later Q same (by decide) initial (by simp)
  norm_num at h
  exact h

#print axioms interrupted
end Handover
end
'''
    folder.mkdir(exist_ok=True,parents=True)
    log,stats=b.compile_module(b.toolchain()[0],folder,'Handover',code,arts,False)
    b.check_log(log,['Handover.interrupted'],list(arts))
    print(log,stats)


if __name__=='__main__':
    folder=Path(sys.argv[1])
    example(folder/'interface',[folder/d for d in 'abcd'])
