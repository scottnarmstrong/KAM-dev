"""Reconstruct the original budget from the calendar and GNU time logs.

The output uses integer centiseconds for the arithmetic. This script
does not import the scheduler or any calculator. Run check.py as well
for the assumptions, pilot identities and a comparison with estimate.py.
"""
from decimal import Decimal
import hashlib
import json
from pathlib import Path
import re

APP = Path(__file__).resolve().parents[1]
COST = APP/"cost"
PILOT = COST/"measurements"
OUTPUT = COST/"calendar/basis.json"
PER_HOUR = 360000


def need(test, what):
    if not test:
        raise ValueError(what)


def read(path):
    return json.loads(path.read_bytes())


def hours(cs):
    return format(Decimal(cs)/PER_HOUR, ".6f")


def timer(folder, task, expected):
    path = folder/(task+".time")
    raw = path.read_bytes()
    lines = [s.strip() for s in raw.decode().splitlines() if s.strip()]
    need(lines[0] == f'Command being timed: "{expected}"' and lines[-1] == "Exit status: 0",
         f"{task} command or exit")
    def field(key):
        value, = (s.split(": ",1)[1] for s in lines if s.startswith(key+" time (seconds): "))
        need(re.fullmatch(r"[0-9]+\.[0-9]{2}",value), "timer precision")
        return int(value.replace(".",""))

    u,s = field("User"),field("System")
    need(u+s>0, "zero timer")
    return dict(file=path.relative_to(APP).as_posix(),sha256=hashlib.sha256(raw).hexdigest(),
                user_cs=u,system_cs=s,total_cs=u+s)


def calendar():
    """Enumerate the workers. Reconstruct their offsets from the preceding save."""
    rows = [json.loads(row) for row in (COST/"calendar/calendar.jsonl").read_text().splitlines()]
    grid = read(PILOT/"stage00.json")["grid"]
    pilot = read(PILOT/"verified.json")
    step = read(PILOT/"advance.json")
    original = read(APP/"reports/external-200000.json")
    ready = original["years"]
    span = pilot["years"]
    stride = step["through"] - step["first"]
    need((span,stride,grid["fanout"],ready)==(25,250,16,200000) and
         original["model"]=="SS9-1969" and original["direction"]=="forward" and
         original["complete"] and original["production"], "model or original inventory")
    counts = [0]*len(grid["jobs"])
    end = replay = 0
    for i,stage in enumerate(rows):
        start,end0 = stage["first_year"],stage["through_year"]
        need((stage["stage"],start,end0-start,stage["width"],stage["years_per_slot"])==
             (i,end,grid["years"],grid["fanout"],span), f"calendar at stage {i}")
        end = end0
        # The first join takes annual results, even though a task emits 25.
        levels = [end-start]
        while levels[-1]>1:
            levels.append((levels[-1]+stage["width"]-1)//stage["width"])
        need(levels==grid["jobs"] and stage["slots"]==[(end-start)//span]+levels[1:],
             "level sizes")
        for j,count in enumerate(stage["slots"]):
            counts[j] += count
        replay += sum(t % stride for t in range(start,end,span))
    need(end==1000000 and counts[0]*span==end and replay%stride==0 and
         (end-ready)%stride==0,"calendar totals")
    return dict(years=end,years_ready=ready,stages=len(rows),years_per_worker=span,
                years_per_save=stride,offsets=list(range(0,stride,span)),
                replay_years=replay,serial_years=end-ready,workers=counts[0],
                joins_by_level=counts[1:],joins=sum(counts[1:]),
                replay_generator_units=replay//stride,serial_generator_units=(end-ready)//stride)


def price(grid, name):
    folder = COST/name
    worker,join = (("work 0 0 0","work 0 1 0") if folder == PILOT else
                   ("benchmark worker","benchmark join"))
    clocks = {k:timer(folder,k,"./run "+cmd) for k,cmd in
              [("worker",worker),("prepare","prepare 150250"),("join",join)]}
    w,g,j = [clocks[k]["total_cs"] for k in ("worker","prepare","join")]
    quantities = dict(prove=grid["workers"]*w,replay=grid["replay_generator_units"]*g,
                      joins=grid["joins"]*j,serial=grid["serial_generator_units"]*g)
    total = sum(quantities.values())
    # Work in centiseconds. Report the largest whole centisecond that fits.
    other = total-quantities["prove"]
    budget = 10000*PER_HOUR
    caps = {str(m):(budget*100//(100+m)-other)//grid["workers"] for m in (0,25)}
    return dict(timers=clocks,component_cs=quantities,total_cs=total,
                active_cpu_hours=hours(total),active_cpu_hours_with_25_percent=hours(Decimal(total)*5/4),
                largest_aligned_worker_cs_at_10000_hours_by_allowance_percent=caps)


def arithmetic(inputs):
    """Match the 18 integer constants in the small Lean file to the raw clocks."""
    path = COST/"Allocation.lean"
    source = path.read_text(encoding="utf-8").splitlines()
    for folder,label in (("measurements","pilot"),("rebuild","repeatRun"),("clean","clean")):
        clocks = inputs[folder]["timers"]
        fields = [f"{clocks[k]['user_cs']} + {clocks[k]['system_cs']}"
                  for k in ("worker","prepare","join")]
        declaration = f"def {label} : Rates := ⟨{', '.join(fields)}⟩"
        need(source.count(declaration)==1,"timer transcription for "+label)
    report = COST/"calendar/arithmetic.txt"
    names = ["counts","accounting","reference","repetitions","updated","cap"]
    expected = [f"'PlanetaryStability.Allocation.{k}' does not depend on any axioms" for k in names]
    need(report.read_text().splitlines()==expected, "assumptions of arithmetic theorems")
    return dict(file=path.relative_to(APP).as_posix(),sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                assumptions=report.relative_to(APP).as_posix(),theorems=names,
                scope="Arithmetic under the stated rates and calendar only")


def render():
    grid = calendar()
    result = dict(model="SS9-1969",direction="forward",
                  quantity="Estimated active CPU time for the continuous proof",
                  status="Conditional projection from 25-year pilots",
                  excluded=["optional crossing count","exoplanets","allocation waits",
                            "initial build","final assembly","independent verification"],
                  calendar="cost/calendar/calendar.jsonl",
                  inventory="reports/external-200000.json",
                  inputs="cost/measurements/",cs_per_cpu_hour=PER_HOUR,grid=grid,
                  measurements=price(grid,"measurements"),
                  excluded_from_original_total=["rebuild","clean"],
                  rebuild=price(grid,"rebuild"),clean=price(grid,"clean"))
    result["arithmetic"] = arithmetic(result)
    return json.dumps(result,indent=2,allow_nan=False)+"\n"


def verify():
    need(render().encode()==OUTPUT.read_bytes(),"recompute cost/calendar/basis.json")
    return read(OUTPUT)


if __name__=="__main__":
    print(render(),end="")
