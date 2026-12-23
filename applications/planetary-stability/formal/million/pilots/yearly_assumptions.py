"""Reconstruct the exact assumption reports of the million annual table decisions.

This is a digest check only. No trajectory or compiled decision is evaluated.
"""
from functools import lru_cache
import hashlib
import json
from pathlib import Path

BASE = Path(__file__).resolve().parents[3]
ROOT = BASE/"reports/survey/annual"
SIZE = 2500
COUNT = 400


def need(ok,message):
    if not ok:
        raise ValueError(message)


def groups():
    return [f"YearsFrom{n+int(n>0)}Through{n+SIZE}" for n in range(0,COUNT*SIZE,SIZE)]


@lru_cache(maxsize=2)
def private(first):
    # The first decision also covers t=0, hence the later row offsets
    # in the very first 2,500-year group are one larger.
    return sorted(f"interval{i+int(first and i>0)}._native.native_decide.ax_{j}".encode()
                  for i in range(0,SIZE,100) for j in range(1,101))


def head(name):
    return f"'{name}' depends on axioms: [propext,\n Classical.choice,\n Quot.sound,\n ".encode()


def local(name):
    data = b",\n ".join(private(name==groups()[0]))
    return hashlib.sha256(head(name+".valid")+data+b"]\n").hexdigest()


def joined(targets):
    # Generate one sorted module at a time, never storing the million names.
    h = hashlib.sha256()
    names = groups()
    for target in targets:
        h.update(head(target))
        for i,m in enumerate(sorted(names)):
            if i:
                h.update(b",\n ")
            prefix = f"_private.{m}.0.{m}.".encode()
            h.update(prefix)
            h.update((b",\n "+prefix).join(private(m==names[0])))
        h.update(b"]\n")
    return h.hexdigest()


def verify():
    def read(key):
        return json.loads((ROOT/key).read_bytes())
    summary = read("summary.json")
    leaves = read("leaves.json")
    names = groups()
    need([v["name"] for v in leaves]==names,"missing, reordered or duplicate group")
    need(summary["native_groups"]==COUNT*SIZE==1000000,"expected a million compiled decisions")
    need(summary["records"]==1000001 and summary["group"]==SIZE,"wrong sample count")
    for item in leaves:
        m = item["name"]
        need(item["files"][m+".log"]==local(m),"unexpected local assumptions "+m)
        need(item["files"][m+".olean"]==summary["modules"][m],"wrong leaf object "+m)
    targets = ["Yearly.verified","Yearly.energy"]
    need(summary["targets"]==targets and summary["audit"]==joined(targets),"assembly assumptions")
    print("PASS  expected assumption digests of 400 groups and two million-decision declarations")


if __name__=="__main__":
    verify()
