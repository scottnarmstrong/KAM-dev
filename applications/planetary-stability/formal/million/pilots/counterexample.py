"""Compile and freshly import two counterexamples to the 1,000-fold extrapolation."""
import argparse
import json
import lzma
from pathlib import Path
import tempfile
from tabulate import Record, engine, HERE

DATA = HERE.parents[2]/"reports/survey/stress"
NAME = "FrameExamples"
IMPORTS = "open SS9L.Sensitivity SS9L.Obstruction\n"


def text(rows):
    a,b = ["#["+",".join(map(str,row["x"]))+"]" for row in rows]
    return f'''module
public import FrameExample
public meta import FrameExample
public section
namespace {NAME}
{IMPORTS}
@[expose] def first := entry (include_str "s0")
@[expose] def last := entry (include_str "s1")
private def x : Array Int := {a}
private def y : Array Int := {b}

private theorem passed : (check first x && check last y) = true := by native_decide

theorem at247000 : ¬ Stable first := failure (Bool.and_eq_true_iff.mp passed).1
theorem at250000 : ¬ Stable last := failure (Bool.and_eq_true_iff.mp passed).2

#print axioms at247000
#print axioms at250000
end {NAME}
end
'''


def run(a):
    z = engine(a.engine)
    b = z.b
    examples = DATA/"examples.json"
    d = json.loads(examples.read_bytes())
    rows = d["examples"]
    z.need([r["year"] for r in rows]==[247000,250000] and
           all(len(r["x"])==54 and all(type(i) is int for i in r["x"]) for r in rows),
           "incorrect witness list")
    a.output.mkdir(exist_ok=a.audit)
    origin = Record(z,a.output/"original",{},a.audit,"Sensitivity")
    meta = dict(method=z.sha(Path(__file__)),examples=z.sha(examples),
                original=z.sha(origin.root/"manifest.json"))
    t = Record(z,a.output/"negative",meta,a.audit,"FrameExample")
    pairs = []
    for r in rows:
        key = str(r["year"])+".txt.xz"
        wire = lzma.decompress((DATA/key).read_bytes())
        z.need(b.digest(wire)==d["encoding"][key],"different pair")
        pairs.append(wire)

    def inputs(path):
        for i,s in enumerate(pairs):
            (path/f"s{i}").write_bytes(s)

    targets = [NAME+".at"+str(r["year"]) for r in rows]
    t.check_module(NAME,text(rows),targets,[NAME],True,inputs)
    for i,s in enumerate(pairs):
        z.need((t.root/NAME/f"s{i}").read_bytes()==s,"changed input")
    code = "module\nimport "+NAME+"\n"+IMPORTS
    for target,source in zip(targets,("first","last"),strict=True):
        code += f"example : ¬ Stable {NAME}.{source} := {target}\n#print axioms {target}\n"
    with tempfile.TemporaryDirectory() as work:
        log,stats = b.compile_module(t.lean,Path(work),"ReviewExamples",code,t.arts,False)
        b.check_log(log,targets,[NAME])
    path = t.root/"import.txt"
    if not a.audit:
        path.write_text(log)
    z.need(path.read_text()==log,"different imported assumptions")
    print("PASS  two refutations of the 1,000-fold bound",stats)


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("engine",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--audit",action="store_true")
    run(p.parse_args())
