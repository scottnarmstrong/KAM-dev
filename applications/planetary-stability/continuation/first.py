"""Start the fixed-degree external calculation from the exact printed epoch.

The five-year test writes annual checkpoints. Production lengths are
multiples of 250 years up to 125,000. Use extend.py for later intervals.
"""
from pathlib import Path
import argparse
import os
import subprocess as sp

from chain import ROOT, FRAME, EXECUTABLE, dependencies, check, read, rel, provenance
from extend import hash_list


def launch(out, years):
    out = out.resolve()
    check(out.is_relative_to(ROOT) and not out.exists(), "select a fresh path inside this application")
    short = years==5
    check(short or 0<years<=125000 and years%250==0, "use 5 or a positive multiple of 250")
    width, save = (1,1) if short else (25,250)
    inputs = dependencies("SS9") + [Path(__file__).resolve(), ROOT/"continuation/build.sh"]
    before = hash_list(inputs)
    out.mkdir(parents=True)
    (out/"source.sha256").write_text(before)
    call = ["/usr/bin/time","-v","chrt","-i","0","nice","-n","19","./"+rel(EXECUTABLE["SS9"]),
            rel(FRAME),str(years),str(width),str(save),rel(out)]
    print("Starting",years,"years from the epoch",flush=True)
    with (out/"run.log").open("xb") as log, (out/"timing.log").open("xb") as err:
        result = sp.run(call,cwd=ROOT,env=dict(os.environ,LC_ALL="C"),stdout=log,stderr=err)
    (out/"exit").write_text(str(result.returncode)+"\n")
    check(result.returncode==0 and hash_list(inputs)==before,"run failed or inputs changed")
    blocks, info = read(out)
    check(info["scheme"]=="SS9" and info["start"]==0 and info["through"]==years,
          "fixed-degree coverage")
    if not short:
        provenance(out,blocks,info,True)
    print("Integrated",len(blocks),"blocks. Check the comparison with chain.py.")


if __name__=="__main__":
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out",type=Path)
    parser.add_argument("years",type=int)
    args = parser.parse_args()
    launch(args.out,args.years)
