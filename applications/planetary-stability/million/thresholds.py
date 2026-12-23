#!/usr/bin/env python3
"""Compare two meanings of a 20 percent safety margin on the sampled inverse norm."""
import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import struct

START = 150_000
STOP = 1_000_000
WIDTH = 25
TICKS = 128
LIMIT = 649_995_000
ROOT = Path(__file__).resolve().parents[1]
ROW = struct.Struct("<15d")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def summarize(table):
    raw = table.read_bytes()
    source = hashlib.sha256(raw).hexdigest()
    report = json.loads((ROOT/"reports/variations.json").read_bytes())
    require(len(raw)==ROW.size*((STOP-START)//WIDTH) and
            source==report["data"]["blocks.f64"], "expected the published block array")
    records, higher, spare = [],[],[]
    for i, row in enumerate(ROW.iter_unpack(raw)):
        end, forward, inverse = row[:3]
        when = row[9]
        require(end==(START+(i+1)*WIDTH)*TICKS and when.is_integer()
                and end-WIDTH*TICKS<=when<=end and 0<Fraction(forward)<=Fraction(11,10)
                and 0<inverse<=LIMIT, "grid or frame limit")
        records.append((inverse,when,i))
        value = Fraction(inverse)
        if 6*value>5*LIMIT:
            higher.append(i)
        if 5*value>4*LIMIT:
            spare.append(i)
    peak, tick, row = max(records,key=lambda item:item[0])
    require(set(higher)<=set(spare), "stronger condition")
    return dict(blocks_sha256=source, first=START, through=STOP, width=WIDTH, rows=len(records),
                proposal_cap=LIMIT, peak=peak, peak_ceiling=math.ceil(peak), peak_row=row,
                peak_year=tick/TICKS, fraction_of_cap=peak/LIMIT,
                increase_until_cap=LIMIT/peak-1, unused_fraction_of_cap=1-peak/LIMIT,
                fail_if_increased_by_one_fifth=higher, fail_one_fifth_unused=spare)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table",type=Path,help="blocks.f64 from the archived variation run")
    parser.add_argument("--check",action="store_true",help="compare with the published list")
    a = parser.parse_args()
    result = summarize(a.table)
    if a.check:
        ref = ROOT/"reports/survey/thresholds.json"
        require(result==json.loads(ref.read_bytes()),"changed threshold data")
        for key in ["fail_if_increased_by_one_fifth","fail_one_fifth_unused"]:
            print(key,len(result[key]))
    else:
        print(json.dumps(result,indent=2,allow_nan=False))


if __name__=="__main__":
    main()
