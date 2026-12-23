"""Independent failure cases for the count, endpoint and section predicates."""
from turns import *

def test(archive):
    with tempfile.TemporaryDirectory() as d:
        tmp=Path(d)
        n=base.propose(archive,0,20,tmp,True)
        counts=measure(tmp/'proposal.txt',n,0,20)
        check(n==20 and counts==[1,0,0,0],'test data')
        code="""module
public import Turn.Code
public meta import Turn.Code

open K47N K47N.Turn K47.Packed

private def left := decode (include_str "left.txt")
private def right := decode (include_str "right.txt")
private def raw := (include_str "proposal.txt").toUTF8

example : acceptTurns Bulk.test 0 20 20 left right ⟨1,0,0,0⟩ raw = true := by native_decide
example : acceptTurns Bulk.test 0 20 20 left right ⟨0,0,0,0⟩ raw = false := by native_decide
example : acceptTurns Bulk.test 0 20 20 left right ⟨1,1,0,0⟩ raw = false := by native_decide
example : acceptTurns Bulk.test 0 21 20 left right ⟨1,0,0,0⟩ raw = false := by native_decide
example : acceptTurns Bulk.test 0 20 20 left left ⟨1,0,0,0⟩ raw = false := by native_decide
example : acceptTurns Bulk.test 0 20 20 right right ⟨1,0,0,0⟩ raw = false := by native_decide
example : signTest 0 = false := by native_decide
example : wide 0 0 unitDen 0 = false := by native_decide
example : wide unitDen 0 (unitDen/10) 0 = false := by native_decide
example : turning unitDen 0 0 (-unitDen) 2 = false := by native_decide
example : turning unitDen 0 0 unitDen 2 = true := by native_decide
"""
        log,stamp=b.compile_module(b.toolchain()[0],tmp,'SurveyReject',code,{},True)
        check(not log.strip(),log[:600])
        print('Two positive and nine negative tests passed',stamp)

if __name__=='__main__':
    os.umask(0o077)
    test(FORMAL.parent/'exoplanets/kepler47/results/250/run')
