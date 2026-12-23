"""Import the exported K47 result without the native library and list axioms."""
from certify import *

def audit(archive,out):
    plan=json.loads((out/'plan.json').read_text())
    check(not plan['start'],'need an anchored proof')
    hi=plan['stop']
    run(archive,out,0,hi,plan['unit'],plan['trim'],True)
    base=out/'K47Certified'
    record=json.loads((base/'record.json').read_text())
    n=record['n']
    code=f"""module
import K47Certified
open K47N K47

example : Verified {n} {2*hi} := K47Certified.accepted

example : Stable initial ({hi}/1024) := K47Certified.epoch

example (x : State 3) (box : ‖x - initial‖ ≤ 1/10^24) :
    Stable x ({hi}/1024) := K47Certified.orbit x box

#print axioms K47Certified.accepted
#print axioms K47Certified.orbit
#print axioms K47Certified.epoch
"""
    with tempfile.TemporaryDirectory() as d:
        log,stamp=b.compile_module(b.toolchain()[0],Path(d),'K47Audit',code,
            {'K47Certified':base/'K47Certified.olean'},False)
    check_axioms(log,['K47Certified.'+x for x in ('accepted','orbit','epoch')],record['leaves'])
    print('Independent import passed',n,'steps,',hi,'ticks,',len(record['leaves']),'native decisions',stamp)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('archive',type=Path)
    p.add_argument('out',type=Path)
    a=p.parse_args()
    audit(a.archive.resolve(),a.out.resolve())
