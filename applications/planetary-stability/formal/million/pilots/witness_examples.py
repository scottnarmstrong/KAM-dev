"""Check ordinary and subdivided ticks and nine deliberately incorrect variants."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

CASES = [("EpochProbe",0,1,"early/t0.bin"),
         ("LateProbe",127968143,2,"independent/t999750.bin")]
WORDS = {"position":0,"basis":27,"radial":1485,"jacobian":1530}
TESTS = ["short","full","duration","count","end","inverse","trailing",*WORDS]


def change_sign(wire,left,word):
    """Negate one nonzero packed polynomial, keeping the word length and all other bytes."""
    if not wire.startswith(left) or wire[len(left)] not in b"12":
        raise ValueError("unrecognized tick")
    pos = len(left)+1
    for _ in range(word+1):
        a,b = wire[pos]-48,wire[pos+1]-48
        if not (0<=a<64 and 0<=b<64):
            raise ValueError("word prefix")
        sign = pos+1
        pos += 2+10*((64*a+b)//2)
    if pos>len(wire) or not any(c!=48 for c in wire[sign+1:pos]):
        raise ValueError("expected a nonzero polynomial")
    altered = bytearray(wire)
    altered[sign] ^= 1
    return bytes(altered),sign


def inputs(g,folder,start,n,seed):
    data = {}
    files = {}
    for kind in ("short","full"):
        f = folder/(kind+".txt")
        with g.propose(seed,start,start+1,folder/(kind+".log"),kind=="short") as stream:
            data[kind] = stream.take(start+1,f)
        files[kind] = f.read_bytes()
    left,right,steps = data["short"]
    g.need(data["short"]==data["full"] and n==steps and files["short"]!=files["full"],
           "different endpoints, unexpected step count or no shortening")
    files.update(left=left,right=right,trailing=files["short"]+b"0")
    changes = {}
    for k,index in WORDS.items():
        files[k],changes[k] = change_sign(files["short"],left,index)
    for k,raw in files.items():
        (folder/(k+".txt")).write_bytes(raw)
    return dict(seed=g.sha(seed),tick=start,steps=n,sign_byte=changes,
                bytes={k:len(v) for k,v in files.items()},
                hashes={k:g.b.digest(v) for k,v in files.items()})


def code(g,name,tick,n):
    calls = []
    for case in TESTS:
        file = case if case in ["short","full","trailing",*WORDS] else "short"
        stop = tick+(2 if case=="duration" else 1)
        count = n-(1 if case=="count" else 0)
        end = "left" if case=="end" else "right"
        if case=="inverse":
            end = "{ right with inverse := fun _ ↦ 0 }"
        calls.append(f'accept Size.test {tick} {stop} {count} left {end} '
                     f'(include_str "{file}.txt").toUTF8')
    results = ", ".join(["true","true"]+["false"]*(len(TESTS)-2))
    terms = ",\n   ".join(calls)
    return f'''/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.SizePath
public meta import SS9L.SizePath
public import SS9.Join150
public meta import SS9.Join150

/-!
# Acceptance of a short witness and specific changes to its data
-/
@[expose] public section
namespace {name}
open SS9L

def left : SS9.Wide.Node := {g.side("left",tick,None)}
def right : SS9.Wide.Node := {g.side("right",tick+1,None)}

/-- In order, {", ".join(TESTS)}. -/
def verdicts : List Bool :=
  [{terms}]

private theorem passed : verdicts = [{results}] := by native_decide

theorem observed : verdicts = [{results}] := passed

#print axioms observed
end {name}
end
'''


def run(a):
    sys.path.insert(0,str(a.engine.resolve()/"formal/million"))
    import pin as g
    g.need(g.root==a.engine.resolve(),"wrong engine")
    engine = g.verify()
    lean,version = g.b.toolchain()
    out = a.output.resolve()
    out.mkdir()
    records = {}
    for name,start,n,origin in CASES:
        with tempfile.TemporaryDirectory() as tmp:
            d = Path(tmp)
            data = inputs(g,d,start,n,a.inputs/origin)
            src = code(g,name,start,n)
            log,stats = g.b.compile_module(lean,d,name,src,{},True)
            target = name+".observed"
            g.b.check_log(log,[target],[name],True)
            obj = d/(name+".olean")
            check = f"module\nimport {name}\n#print axioms {target}\n"
            with tempfile.TemporaryDirectory() as other:
                replay,cost = g.b.compile_module(lean,Path(other),"ImportProbe",check,{name:obj},False)
                # Outside this module Lean prints the fully qualified private name.
                qualified = f"_private.{name}.0.{name}."+g.b.SUFFIX
                g.need(replay.count(qualified)==1,"unexpected decision name "+replay)
                g.b.check_log(replay.replace(qualified,g.b.SUFFIX),[target],[name],True)
            (out/(name+"-import.txt")).write_text(replay)
            (out/(name+".txt")).write_text(src)
            (out/(name+"-assumptions.txt")).write_text(log)
            data.update(olean=g.sha(obj),source=g.b.digest(src.encode()),audit=g.b.digest(log.encode()),
                        compile=stats,import_audit=g.b.digest(replay.encode()),independent_import=cost)
            records[name] = data
            print(name,start,n,stats,cost,flush=True)
    g.need(engine==g.verify(),"engine changed")
    result = dict(engine=engine,lean=version,driver=g.sha(Path(__file__)),tests=TESTS,
                  expected=[True,True]+[False]*(len(TESTS)-2),records=records)
    (out/"results.json").write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
    print("Both cases agreed with all",len(TESTS),"expected outcomes.")


if __name__=="__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("engine",type=Path)
    p.add_argument("inputs",type=Path)
    p.add_argument("output",type=Path)
    run(p.parse_args())
