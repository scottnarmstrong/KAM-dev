#!/usr/bin/env python3
"""Reproduce the CPU budget for SS9-1969. No compilation or external services."""
from pathlib import Path
import argparse
import hashlib
import json
import math
import re

BASE = Path(__file__).resolve().parent
DATA = BASE / "measurements"
YEARS = 1_000_000
TICK = 128
STAGE = 50_000
# bundle.py needs both frames at the change before issuing any production plan.
MINIMUM_KIT_YEARS = 150_000
SLOT = 25
SAVE = 250
FANOUT = 16


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_bytes())


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def cpu_time(path):
    raw = path.read_text()
    require(raw.count("Command being timed:") == 1 and
            raw.rstrip().endswith("Exit status: 0"), f"failed timer in {path.name}")
    times = re.findall(r"^\s*(User|System) time \(seconds\): ([0-9.]+)$", raw, re.M)
    require([k for k, _ in times] == ["User", "System"], "missing CPU measurements")
    # GNU time prints hundredths of seconds. The wall time is a separate field.
    return round(sum(float(t) for _, t in times), 2)


def worker_identity(leaves, join, plan_hash, rows):
    """Check all twenty-five reports and the first 16-way join."""
    names = [f"LongFrom{TICK*i}To{TICK*(i+1)}" for i in range(SLOT)]
    require([leaf["name"] for leaf in leaves] == names and len(rows)==len(names),
            "unexpected annual names")
    previous = None
    for i, leaf in enumerate(leaves):
        a,b,count,stats = rows[i]
        require(leaf["plan"] == plan_hash and not leaf["children"] and leaf["trimmed"]
                and (a,b) == (TICK*i,TICK*(i+1)) and leaf["steps"] == count
                and leaf["stats"] == stats and TICK<=count<=2*TICK, "annual record")
        files = leaf["artifacts"]
        require(previous is None or files["left.txt"] == previous, "different common endpoint")
        previous = files["right.txt"]
        require(leaf["bytes"]>0 and re.fullmatch("[0-9a-f]{64}",leaf["proposal"]) and
                all(re.fullmatch("[0-9a-f]{64}",x) for x in files.values()), "witness digest")
    require(join["name"] == f"LongFrom0To{TICK*FANOUT}" and join["plan"] == plan_hash
            and join["children"] == names[:FANOUT] and
            join["steps"] == sum(x["steps"] for x in leaves[:FANOUT]) and
            join["artifacts"]["left.txt"] == leaves[0]["artifacts"]["left.txt"] and
            join["artifacts"]["right.txt"] == leaves[FANOUT-1]["artifacts"]["right.txt"],
            "first join children or endpoints")


def measurements():
    env = read(DATA / "environment.json")
    engine = DATA / "engine.json"
    require(digest(engine) == env["engine_sha256"] and
            all(env[k] == v for k,v in read(engine)["environment"].items()), "engine inventory")
    proof = read(DATA / "verified.json")
    raw = read(DATA / "record.json")
    pack = read(DATA / "compressed.json")
    for key in ("engine", "steps", "years", "roots", "native_decisions", "olean", "axioms"):
        require(proof[key] == pack[key], f"compressed proof disagrees on {key}")
    require(proof["engine"] == env["engine_sha256"] and
            proof["native_decisions"] == proof["years"] == SLOT and
            proof["steps"] == 3230 and proof["roots"][0]["last"] == TICK*SLOT,
            "unexpected pilot")
    require(all(v == proof[k] for k, v in raw["identity"].items()), "incorrect identity")
    for file, key in [("conclusion.txt", "LongCertified.lean"),
                      ("assumptions.txt", "LongCertified.log")]:
        require(digest(DATA / file) == raw["artifacts"][key], "changed proof record")
    require(proof["axioms"] == digest(DATA / "assumptions.txt"), "assumption digest")
    expected = {"propext", "Classical.choice", "Quot.sound"}
    for i in range(SLOT):
        m = f"LongFrom{TICK*i}To{TICK*(i+1)}"
        expected.add(f"_private.{m}.0.{m}.passed._native.native_decide.ax_1_1")
    reports = re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]",
                         (DATA / "assumptions.txt").read_text())
    require([k for k, _ in reports] == proof["theorems"], "missing theorem report")
    for key, values in reports:
        names = [name.strip() for name in values.split(",")]
        require(len(names) == len(expected) and set(names) == expected, key)
    rows = re.findall(r"^LongFrom(\d+)To(\d+) (\d+) (\{.*\})$",
                      (DATA / "worker.log.txt").read_text(), re.M)
    years = [(int(a), int(b), int(n), json.loads(s)) for a,b,n,s in rows if int(b)-int(a)==TICK]
    require([(a,b) for a,b,_,_ in years] == [(TICK*i, TICK*(i+1)) for i in range(SLOT)]
            and sum(n for _,_,n,_ in years) == proof["steps"], "worker coverage")
    original = DATA / "stage00.json"
    plan = read(original)
    require(plan["engine"]["signature"] == proof["engine"] and
            plan["grid"]["jobs"] == [STAGE,3125,196,13,1] and
            plan["grid"]["start"] == 0 and plan["grid"]["stop"] == TICK*STAGE and
            plan["grid"]["anchored"] and plan["grid"]["fanout"] == FANOUT and
            plan["grid"]["unit"] == TICK, "wrong historical stage")
    archive = read(BASE.parent / "reports/overlap.json")["archive"]
    require(plan["checkpoints"] == {str(j):archive[f"results/main/t{j*SAVE}.bin"]
                                    for j in range(STAGE//SAVE)}, "stage zero inputs")
    leaves = read(DATA / "annual.json")
    worker_identity(leaves,read(DATA / "join.json"),digest(original),years)
    require(sum(x["bytes"] for x in leaves)==2300542570, "annual proposal bytes")
    ready = read(BASE.parent / "reports/external-200000.json")
    require(ready["years"] == env["checkpoint_years"] == 200000 and ready["complete"]
            and ready["production"] and ready["direction"] == "forward", "checkpoint supply")
    advance = read(DATA / "advance.json")
    require((advance["first"], advance["through"]) == (150000,150000+SAVE) and
            advance["source"] == env["checkpoint_at_150000"] and
            advance["output"] == env["checkpoint_at_150250"] and
            2*advance["steps"] == 2*SAVE*TICK + advance["half_steps"], "generator pilot")
    work, prep, join = (cpu_time(DATA / (name+".time")) for name in ("worker", "prepare", "join"))
    require(0 < prep-advance["cpu"] < 2 and
            0 < sum(s["cpu"] for _,_,_,s in years) <= work, "timer consistency")
    return dict(worker=work, prepare=prep, join=join, ready=ready["years"],
                bytes_slot=env["compressed_slot_bytes"], bytes_join=env["compressed_join_bytes"])


def compact_sample(samples):
    """Price the aligned proof work by subtracting 25 replay years from a loaded slot."""
    raw = (DATA/"compact-worker.log.txt").read_text()
    rows = re.findall(r"^LongFrom(\d+)To(\d+) (\d+) (\{.*\})$", raw, re.M)
    require([(int(a),int(b)) for a,b,n,s in rows] ==
            [(TICK*i,TICK*(i+1)) for i in range(SLOT,2*SLOT)] and
            sum(int(n) for a,b,n,s in rows) == 3238, "compact alignment")
    require(json.loads(raw.splitlines()[1])["engine"] ==
            read(DATA/"environment.json")["engine_sha256"], "compact engine")
    seconds = cpu_time(DATA/"compact-worker.time")
    cost = seconds - samples["prepare"]*SLOT/SAVE
    require(0 < sum(json.loads(s)["cpu"] for a,b,n,s in rows) < cost, "compact timer")
    return dict(samples, worker=cost, compact_including_replay=seconds)


def layout():
    require(YEARS % STAGE == STAGE % SAVE == SAVE % SLOT == 0, "alignment")
    levels = []
    m = STAGE
    while m > 1:
        m = math.ceil(m / FANOUT)
        levels.append(m)
    offsets = [(s*SLOT) % SAVE for s in range(STAGE//SLOT)]
    return YEARS//STAGE, levels, offsets


def estimate(measured, workers=128, margin=0., ready=None, speed=1., generator_speed=1.):
    """Sum process CPU and simulate synchronous waves with one separate generator."""
    if ready is None:
        ready = measured["ready"]
    require(type(workers) is int and 1 <= workers <= 65536, "number of proof workers")
    require(0 <= ready <= YEARS and ready % STAGE == 0, "need a complete stage boundary")
    require(0.01 <= speed <= 100 and 0.01 <= generator_speed <= 100 and
            0 <= margin <= 500, "speed or allowance")
    n, levels, offsets = layout()
    hours = (1+margin/100)/3600
    base = measured["worker"]*hours/speed
    replay_year = measured["prepare"]*hours/SAVE/speed
    serial_year = measured["prepare"]*hours/SAVE/generator_speed
    join = measured["join"]*hours/speed
    slots = [base+offset*replay_year for offset in offsets]
    subtotal = dict(prove=n*len(offsets)*base, replay=n*sum(offsets)*replay_year,
                    joins=n*sum(levels)*join, serial=(YEARS-ready)*serial_year)
    total = sum(subtotal.values())
    require(math.isclose(total,n*(sum(slots)+sum(levels)*join)+subtotal["serial"]),
            "independent sum over work items disagrees")
    stage = sum(max(slots[i:i+workers]) for i in range(0,len(slots),workers))
    stage += sum(math.ceil(q/workers)*join for q in levels)
    def inputs_ready(i):
        required = max(MINIMUM_KIT_YEARS,i*STAGE)
        return max(0,required-ready)*serial_year

    finish = 0.
    for i in range(1,n+1):
        finish = max(finish, inputs_ready(i))+stage
    delay = max(0., finish-n*stage)
    # A shift of the whole worker reservation by delay eliminates gaps.
    require(all(inputs_ready(k+1) <= delay+k*stage+1e-8
                for k in range(n)), "reservation shift did not work")
    return dict(years=YEARS, ready=ready, stages=n, slots_per_stage=len(offsets),
                join_counts_per_stage=levels, replay_years=n*sum(offsets),
                proof_workers=workers, worker_speed=speed, generator_speed=generator_speed,
                allowance_percent=margin, cpu_by_component=subtotal, cpu_hours=total,
                proof_cpu_per_stage=(total-subtotal["serial"])/n, first_stage_inputs_hours=inputs_ready(1),
                elapsed_hours=finish, delayed_start_hours=delay,
                delayed_reservation_core_hours=n*stage*workers+subtotal["serial"],
                immediate_reservation_core_hours=finish*workers+subtotal["serial"],
                packed_gb=n*(measured["bytes_slot"]*len(slots) +
                             measured["bytes_join"]*sum(levels))/1e9)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=128, help="in addition to one generator")
    parser.add_argument("--margin", type=float, default=0, help="extra percent on every duration")
    parser.add_argument("--ready", type=int, help="year at a completed 50,000-year checkpoint boundary")
    parser.add_argument("--speed", type=float, default=1., help="worker throughput / pilot throughput")
    parser.add_argument("--generator-speed", type=float, default=1., help="same ratio for serial input generation")
    parser.add_argument("--compact-pilot", action="store_true",
                        help="replace proof rate with the loaded compact task, subtracting its replay")
    parser.add_argument("--json", action="store_true", help="machine-readable outputs")
    a = vars(parser.parse_args())
    emit = a.pop("json")
    samples = measurements()
    if a.pop("compact_pilot"):
        samples = compact_sample(samples)
        if not emit:
            print("Loaded compact worker, subtracting 25 years of generator replay")
    z = estimate(samples, **a)
    if emit:
        print(json.dumps({"measured":samples, "projection":z}, indent=2, allow_nan=False))
        return
    print(f"One-way SS9 proof, {YEARS:,} years, {z['ready']:,} years of checkpoints")
    print(f"Pilot seconds, user + system   worker {samples['worker']:,.3f}   "
          f"advance {samples['prepare']:.2f}   join {samples['join']:.2f}")
    print(f"{z['stages']} stages, {z['slots_per_stage']:,} worker tasks per stage, "
          f"joins {z['join_counts_per_stage']}")
    print(f"Replay {z['replay_years']:,} years, allowance {z['allowance_percent']:g}%")
    for label, h in z["cpu_by_component"].items():
        print(f"  {label:12} {h:10,.3f} CPU-hours")
    print(f"Total           {z['cpu_hours']:10,.3f} CPU-hours")
    print(f"One proof stage {z['proof_cpu_per_stage']:10,.3f} CPU-hours")
    if z["first_stage_inputs_hours"]:
        print(f"Build inputs through year 150,000 before production  {z['first_stage_inputs_hours']:.2f} h")
    print(f"{z['proof_workers']} workers and one generator, {z['elapsed_hours']:.2f} hours elapsed")
    print(f"Reservation after {z['delayed_start_hours']:.2f} h  "
          f"{z['delayed_reservation_core_hours']:,.1f} core-hours including generator")
    print(f"Reservation from time zero  {z['immediate_reservation_core_hours']:,.1f} core-hours")
    print(f"Compressed data estimate  {z['packed_gb']:.1f} GB before overhead")


if __name__ == "__main__":
    main()
