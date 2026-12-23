"""Recheck the three event lists in Lean without running either simulation.

The columns hold observed sign changes and the external annual brackets.
No claim of a true physical event follows from these tables on their own.
"""
import argparse
import hashlib
import os
from pathlib import Path
import sys
import agreement as ag
from pilots import engine, PROJECT
from tabulate import Record

sys.path.insert(0,str(PROJECT))
from checks.anniversaries import assembled
from checks.common import DATA, check, record


def run(a):
    year = a.year
    folder = "survey/agreement"+("/extended" if year==250000 else "")
    published = record(folder+"/summary")
    table = assembled(year)
    count,n = published["count"],published["n"]
    name,source,goals = ag.sign_source(year,1000000,count,n)
    check(source.encode()==(DATA/folder/"events-statement.txt").read_bytes(),
          "statement from the comparison driver")
    z = engine(a.engine)
    words = Record(z,a.out/"words",{},a.audit)
    setup = dict(cutoff=year,events=n,input_sha256=hashlib.sha256(table).hexdigest(),
                 table_rules=z.sha(words.base/"Tabulated.lean"))
    proof = Record(z,a.out/"paired",setup,a.audit,"Agreement")
    result = proof.check_module(name,source,goals,[name],True,
                                lambda d:(d/"s0").write_bytes(table))
    check((proof.root/name/"s0").read_bytes()==table,"compared words")
    fresh = ag.import_check(proof,name,goals,[name],
            f"example : Reversals {name}.rows {year} 1000000 {count} {n} := {name}.checked")
    expected = record(folder+"/events-result")["files"]
    check(fresh==published["fresh"][0] and result["files"][name+".log"]==expected[name+".log"],
          "comparison assumptions")
    print(f"PASS  {n} reported changes, {count} external matches, "
          f"{published['shared_events']} common events, one compiled decision")
    print("Matching Lean object digest",result["files"][name+".olean"]==expected[name+".olean"])


if __name__=="__main__":
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("engine",type=Path)
    parser.add_argument("out",type=Path)
    parser.add_argument("--year",type=int,choices=(200000,250000),default=250000)
    parser.add_argument("--audit",action="store_true")
    run(parser.parse_args())
