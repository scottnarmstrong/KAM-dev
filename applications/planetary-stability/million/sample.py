"""Compare the first 250 years of each numerical method to the saved prefixes."""
import argparse
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT/"reports/numerical"


def read(f):
    return json.loads(f.read_bytes())


def require(test, label):
    if not test:
        raise ValueError(label)


def verify(home):
    prefixes = read(DATA/"prefixes.json")
    starts = {"direct":0,"survey":150000}
    for group, first in starts.items():
        src = ROOT/"reports"/("direct.json" if group=="direct" else "variations.json")
        entry = prefixes[group]
        require(entry["source"]==hashlib.sha256(src.read_bytes()).hexdigest(),"run identity")
        run = read(home/group/"result.json")
        require(run["through"]==first+250 and run["steps"]==250*(256 if group=="direct" else 128),
                "run duration")
        for name, row in entry["files"].items():
            f = home/group/name
            require(f.stat().st_size==row["length"] and
                    hashlib.sha256(f.read_bytes()).hexdigest()==row["sha256"],
                    "different numerical output "+name)
        print(group,first,first+250,len(entry["files"]),"matching files")
    tests = read(home/"checks/result.json")["checks"]
    historical = read(DATA/"direct-tests.json")["checks"]
    for row, expected in zip(tests,historical,strict=True):
        for key in ("seconds","us_per_tick"):
            row.pop(key)
            expected.pop(key)
        require(row==expected,"different calibration diagnostics")
    print("Both numerical comparisons passed. No continuous enclosures are inferred.")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder",type=Path)
    verify(p.parse_args().folder)
