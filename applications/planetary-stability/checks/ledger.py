"""Verify the integer ledger, the scope of each theorem, and the recorded imports."""
import argparse
import hashlib
import lzma
import re
import sys
from .common import BASE, DATA, PILOTS, c, check, record

ROOT = DATA/"ledger"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def declarations(year,summary):
    """Match each line, including the open local conditions printed by Lean."""
    mod = "Joint"+str(year//1000)
    files = summary["files"]
    r = summary["results"][mod]
    src = ROOT/(mod+".txt")
    log = ROOT/(mod+"Import.txt")
    check(c.digest(src)==files[mod]["source"] and
          c.digest(log)==files[mod+"Import"]["log"] and
          c.digest(ROOT/(mod+"Import-source.txt"))==files[mod+"Import"]["source"],
          "ledger declarations or audit")
    raw = log.read_text().splitlines()
    extra = {0:" does not depend on any axioms",
             1:" depends on axioms: [propext]",
             3:" depends on axioms: [propext, Classical.choice, Quot.sound]"}
    names = "first second complete counts lengths limits matrices forward ready motion epoch neptune_pluto"
    targets = ["SS9.Log."+mod+"."+s for s in names.split()]
    check(targets==r["goals"] and
          raw[:12]==["'"+name+"'"+extra[n] for name,n in
                     zip(targets,(0,0,0,3,0,0,0,1,1,3,3,3),strict=True)],
          "assumptions of "+mod)
    body = "\n".join(raw[12:])
    check(body.count("SS9.Log.Window.Input")==4 and
          body.count("SS9.Log.Window.Interface z w 19355898")==2 and
          body.count("SS9.Log."+mod+".distances.Motion")==2 and
          f"SS9.initial {year}" in body and
          "(box : ‖x₀ - SS9.initial‖ ≤ 1 / 10 ^ 32)" in body,
          "local hypotheses of the conditional statement")
    if year<250000:
        # The older emitter kept the range data in Record170 or Record200.
        original = (DATA/f"conditional-{year}.txt").read_text().splitlines()
        normal = "\n".join(original).replace("Record"+str(year//1000)+".distances",mod+".distances")
        check(normal.splitlines()==[raw[i] for i in (0,1,8,9,10,11,12,13,14,15,-2,-1)],
              "change from the historical declaration")
    integration = record(f"integration-{year}")
    check(r["conditional_motion"] and r["integration"]==c.digest(DATA/f"integration-{year}.json") and
          r["years"]==year and r["blocks"]==integration["blocks"]==year//25 and
          r["end"]==[128*year,integration["steps"],integration["half_steps"]] and
          r["split"]==150000 and r["at_change"]==[19200000,19355898,311796],
          "ledger timeline")
    lo,hi = [r["bounds_millionths_AU"][k] for k in ("lo","hi")]
    check(len(lo)==len(hi)==45 and all(0<a<b for a,b in zip(lo,hi)) and
          f"{lo[44]} / 10 ^ 6 < SS9.Edge.len (q 7 - q 8)" in raw[-1] and
          raw[-1].endswith(f"< {hi[44]} / 10 ^ 6"),"conditional distance limits")


def records(full=False):
    summary = record("ledger/summary")
    y = summary["through"]
    check(y==250000,"incomplete ledger")
    env,files = summary["environment"],summary["files"]
    check(set(env["sources"])==set(env["compiled"]) and
          env["lean"].startswith("Lean (version 4.35.0,") and
          env["mathlib"]=="56a005855ea17e0b0958f73ec801ae140b0a1679" and
          all(sha==c.digest(PILOTS/k) for k,sha in env["drivers"].items()),"ledger engine")
    for mod,sha in env["sources"].items():
        name = BASE/"formal"/(mod.replace(".","/")+".lean") if "." in mod else PILOTS/(mod+".lean")
        check(c.digest(name)==sha,"ledger rule "+mod)
    for r in record(f"integration-{y}")["files"]:
        path = ROOT/"logs"/(r["path"]+".txt.xz")
        raw = lzma.decompress(path.read_bytes())
        check(digest(raw)==r["digest"] and
              len(raw.splitlines())==4*(r["through"]-r["start"])//25+2,
              "archived block words")
        if r["path"]=="to200000":
            piece = b"".join(raw.splitlines(keepends=True)[:3201])
            check(digest(piece)==record("integration-170000")["files"][-1]["digest"],
                  "integer ledger prefix")
    years = [r["years"] for r in summary["results"].values()]
    check(sorted(years)==[n for n in (170000,200000,250000) if n<=y],"statement dates")
    parts = {f"Blocks{n}k" for n in range(0,y//1000,10)}
    modules = parts | {n+s for n in summary["results"] for s in ("","Import")}
    check(set(files)==modules and all(re.fullmatch(r"[a-f0-9]{64}",v["source"]) and
          re.fullmatch(r"[a-f0-9]{64}",v["log" if n.endswith("Import") else "object"]) and
          v["cpu"]>0 and v["wall"]>0 for n,v in files.items()),"ledger module index")
    for year in years:
        declarations(year,summary)
    print(f"PASS  {y//25:,} archived block summaries, imports and conditional motion statements")
    if full:
        generated(summary)


def generated(summary):
    """Regenerate the Lean text independently of the archived proof objects."""
    sys.path.insert(0,str(PILOTS))
    from book_data import blocks, ranges, aggregate, VOLUME, LENGTH
    from book_sources import audit, conclusion, pages, volume
    rows,times = blocks(summary["through"])
    for i in range(len(rows)//VOLUME):
        a,b = i*VOLUME,(i+1)*VOLUME
        code = pages(rows[a:b],times[a:b+1])
        check(digest(code.encode())==summary["files"][volume(i)]["source"],"page translation")
    for mod,values in summary["results"].items():
        y = values["years"]
        n = y//LENGTH
        bounds = values["bounds_millionths_AU"]
        check((bounds["lo"],bounds["hi"])==ranges(aggregate(rows[:n])) and
              list(times[n])==values["end"] and
              conclusion(rows[:n],times[:n+1])==(ROOT/(mod+".txt")).read_text() and
              audit(y)==(ROOT/(mod+"Import-source.txt")).read_text(),"generated theorem "+mod)
    print("PASS  byte-for-byte reconstruction of every generated ledger module")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources",action="store_true",help="also reconstruct the full generated text")
    records(parser.parse_args().sources)
