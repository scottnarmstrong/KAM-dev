"""Cross-check the calendar for the million decisions on numerical data only.

The tick data reproduce the byte string identified in the direct-run
manifest. No coordinates of the annual samples are reconstructed here.
"""
from collections import Counter
import hashlib
import json
import math
import struct
from .common import DATA, check, record

ROOT = DATA/"survey/annual"
LIMIT = 1000000
RATE = 256


def dates(raw):
    words = bytearray()
    last, positive = 0, True
    changes = Counter()
    ticks = []
    for line in raw.splitlines():
        tick,before,after = json.loads(line)
        check(type(tick) is int and last<tick<=RATE*LIMIT,"unordered or out-of-range event tick")
        check(all(type(x) is float and math.isfinite(x) and x!=0 for x in (before,after))
              and (before>0)==positive and (after>0)!=positive,"wrong direction in event pair")
        words.extend(struct.pack("<ddd",tick,before,after))
        # A change at an anniversary belongs to the interval ending there.
        year = (tick-1)//RATE
        changes[year] += 1
        if year==575130:
            ticks.append(tick-year*RATE)
        last,positive = tick,not positive
    direct = record("direct")
    check(direct["through"]==LIMIT and direct["frequency"]==RATE and
          hashlib.sha256(words).hexdigest()==direct["files"]["events.f64"],
          "direct tick list digest")
    summary = record("survey/annual/summary")
    multi = {str(y):n for y,n in changes.items() if n>1}
    check(sum(changes.values())==summary["tick_changes"]==4212 and
          multi==summary["event_bins_with_repeats"]=={"575130":2} and ticks==[100,256],
          "two changes between the same anniversaries")
    odd = {y+1 for y,count in changes.items() if count%2}
    check(len(odd)==summary["sign_changes"]==4210,"changes detectable at anniversaries")
    return odd


def assembled(year):
    """Recreate all 4,212 rows of the two-run comparison in the Lean input format."""
    check(year in (200000,250000),"comparison cutoff")
    events = (ROOT/"ticks.jsonl").read_bytes()
    dates(events)
    first = [json.loads(line) for line in events.splitlines()]
    saved = DATA/"survey/agreement/switches.jsonl"
    later = [json.loads(line) for line in saved.read_bytes().splitlines()]
    document = record(f"radial-{year}-full")
    archive = document["changes"]
    check(document["years"]==year and document["transverse_roots"]==len(archive)
          and not document["unresolved_intervals"],"event year list")
    check(len(first)==4212 and len(later)==3084,"two integrations")
    words,joined = bytearray(),bytearray()
    last = 128*150000
    for i,(t,b,a) in enumerate(first):
        survey = [0,0,0]
        if i>=1128:
            u,left,right = later[i-1128]
            check(type(u) is int and last<u<=128*LIMIT and t in (2*u-1,2*u)
                  and all(type(x) is float and math.isfinite(x) and x!=0 for x in (left,right))
                  and (left>0)==(b>0) and (right>0)==(a>0),"direction and nested times")
            last = u
            survey = [u,left,right]
            words.extend(struct.pack("<ddd",*survey))
        check((i<1128)==(t<=RATE*150000) and (i<len(archive))==(t<=RATE*year),
              "coverage of the three event lists")
        pair = [0,0]
        if i<len(archive):
            pair = archive[i]
            check(pair==[(t-1)//RATE,1 if a>0 else -1],"annual bracket or sign")
        joined.extend(struct.pack("<8d",t,b,a,*survey,*pair))
    check(hashlib.sha256(words).hexdigest()==record("variations")["data"]["switches.f64"],
          "second event file digest")
    # Eleven characters per binary64 word. Each holds six bits with a bias of 48.
    result = bytes(48+((x>>shift)&63) for x, in struct.iter_unpack("<Q",joined)
                   for shift in range(60,-1,-6))
    entry = record("survey/agreement/inputs")[str(year)]
    check(entry==dict(groups=1,events=len(first),paired=len(later),annual=len(archive),
          bytes=len(result),sha256=hashlib.sha256(result).hexdigest()),"Lean table input")
    return result


def verify():
    years = dates((ROOT/"ticks.jsonl").read_bytes())
    for year in (200000,250000):
        assembled(year)
    print("PASS  3,084 nested pairs and 1,782 matching external years and directions")
    print("PASS  4,212 numerical tick events, 4,210 visible at anniversary dates")
    return years


if __name__=="__main__":
    verify()
