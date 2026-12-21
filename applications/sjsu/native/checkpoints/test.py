#!/usr/bin/env python3
"""Offline pilot, checkpoint and recovery tests with a simulated Slurm scheduler."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import arrays
import coarse
import resume
import suffix
from shooting import Pass
from tools import HERE, ROW, Tools, need, pack, read_row, sha
from demo import example
from diagnose import diagnose
from translate import reading
from engine import Engine


def rejects(call):
    try:
        call()
    except (ValueError, FileNotFoundError):
        return
    raise AssertionError("an invalid request succeeded")


def change(path, call):
    original = path.read_bytes()
    try:
        path.write_bytes(bytes([original[0] ^ 1])+original[1:])
        rejects(call)
    finally:
        path.write_bytes(original)


def schedule(run):
    """Replace the scheduler before invoking bash. Record arguments with NUL separators."""
    text = arrays.script(run, 3, 2, 1)
    subprocess.run(["bash", "-n"], input=text, text=True, check=True)
    data = run.home/"slots"
    data.mkdir()
    stub = r"""
function offline_sbatch() {
    local n=1
    while [[ -e "$RECORD/$n" ]]; do n=$((n+1)); done
    printf '%s\0' "$@" >"$RECORD/$n"
    printf '%s;fixture\n' "$n"
}
"""
    test = text.replace("$(sbatch ", "$(offline_sbatch ")
    need("$(sbatch " not in test, "unexpected scheduler command")
    p = subprocess.run(["bash", "-s", "--", "--account=test"], check=True, input=stub+test,
                       text=True, capture_output=True, env=dict(os.environ, RECORD=str(data)))
    expected = list(arrays.jobs(run.tasks, 3, 2))
    need(p.stdout.splitlines() == [str(i+1) for i in range(len(expected))], "wrong job ids")
    for n, (action, idx, offset, count) in enumerate(expected, 1):
        args = (data/str(n)).read_bytes().decode().split("\0")[:-1]
        deps = [a for a in args if a.startswith("--dependency")]
        need(deps == ([] if n == 1 else [f"--dependency=afterok:{n-1}"]), "bad dependency")
        need("--account=test" in args and f"--array=0-{count-1}%1" in args, "array arguments")
        worker = args[args.index(str(HERE/"worker.sh")):]
        need(worker[-4:] == [action, str(idx), str(offset), str(count)], "worker options")
        for slot in reversed(range(count)):
            subprocess.run(["bash", *worker], env=dict(os.environ, SLURM_ARRAY_TASK_ID=str(slot)),
                           check=True, stdout=subprocess.DEVNULL)
    return run.final()


def diagnostic_tests(e, table, side, length):
    args = (e, table, side, length, 3, 4)
    check = diagnose(*args)
    need(check["rows"] == 4 and check["max_frame"] <= 6, "row diagnostics")
    need(diagnose(*args, piece=2)["piece"] == 2, "wrong piece report")
    rejects(lambda: diagnose(*args, piece=3))
    opposite = "F" if side == "B" else "B"
    rejects(lambda: diagnose(e, table, opposite, length, 3, 4))
    bad = table.with_name("damaged.bin")
    data = table.read_bytes()
    # Corrupt only the final row, keeping the correct file length and signed epoch.
    bad.write_bytes(data[:-ROW]+bytes(ROW))
    rejects(lambda: diagnose(e, bad, side, length, 3, 4))
    rejects(lambda: diagnose(e, bad, side, length, 3, 4, 2))
    bad.write_bytes(data[:-ROW]+data[-2*ROW:-ROW])
    rejects(lambda: diagnose(e, bad, side, length, 3, 4, 2))


def restart_test(e, t, root):
    # Exercise complete chunk persistence without an expensive 2,500-year propagation.
    class Fixture:
        key = "test-run"
        calls = 0

        def advance(self, x, steps, length, full):
            need(steps == 10000 and length == 10 and not full, "wrong proposal options")
            self.calls += 1
            return t.advance(x, 1, length, full)

    mock = Fixture()
    args = (e, mock, root/"resume", "F", 10, None, 3, 2, False)
    first = resume.extend(*args)
    need(first == resume.extend(*args) and mock.calls == 3, "repeated a completed chunk")
    change(root/"resume"/"from-000002"/"endpoints.bin", lambda: resume.extend(*args))
    src = Path(first["path"])
    prefix = root/"partial.bin"
    prefix.write_bytes(src.read_bytes()[:3*ROW])
    new = resume.extend(e, mock, root/"continued", "F", 10, prefix, 3, 2, False)
    need(new["sha"] == first["sha"] and mock.calls == 4, "failed to extend a prefix")


def extension(e, tools, root, side, finish=False):
    """Continue an existing checkpoint and exercise the restart on both sides."""
    source = HERE.parent/"bench"/f"10-{side}.hex"
    prefix = root/f"{side}.bin"
    plan = root/f"{side}-tail"
    prefix.write_bytes(bytes.fromhex(source.read_text(encoding="ascii")))
    need(prefix.stat().st_size == 2*ROW, "expected the first two checkpoints")
    args = (e, tools, plan, side, 10, prefix, 3)
    info = suffix.prepare(*args, chunk=1)
    need(info == suffix.prepare(*args, chunk=1), "different pilot on restart")
    need(info["remaining"] == 2 and info["preserved"] == 1, "wrong sample size")
    need((plan/"rough/epoch.bin").read_bytes() == prefix.read_bytes()[ROW:], "boundary")
    rejects(lambda: suffix.prepare(*args, chunk=2))
    rejects(lambda: suffix.inspect(prefix, 1))
    other = "B" if side == "F" else "F"
    rejects(lambda: suffix.prepare(e, tools, root/"opposite", other, 10, prefix, 3))
    change(prefix, lambda: suffix.prepare(*args, chunk=1))
    change(plan/"coarse/from-000001/samples", lambda: suffix.prepare(*args, chunk=1))
    current = Pass(plan, tools, 0, 1)
    current.verify_inputs()
    rejects(lambda: suffix.join(tools, plan, prefix, 1))
    if finish:
        schedule(current)
        result = suffix.join(tools, plan, prefix, 1)
        need(result == suffix.join(tools, plan, prefix, 1), "nonrepeatable join")
        need(result["new"] == 2 and result["pieces"] == 3, "unexpected size")
        data = Path(result["path"]).read_bytes()
        need(data[:2*ROW] == prefix.read_bytes() and
             data[ROW:] == (plan/"proposed/table.bin").read_bytes(), "changed table")
        change(prefix, lambda: suffix.join(tools, plan, prefix, 1))
        change(Path(result["path"]), lambda: suffix.join(tools, plan, prefix, 1))
        rejects(lambda: suffix.join(tools, plan, prefix, 2))
    print("PASS suffix pilot and restart", side, "completed" if finish else "pilot only")


def signed_records(e):
    from plan import WIDTHS
    from tools import signed_seed
    for side in "FB":
        row = example(e, side)
        text = "STATE 0 " + " ".join(x.to_bytes(w, "big", signed=True).hex()
                                   for x, w in zip(signed_seed(row, side), WIDTHS, strict=True))
        need(reading(text, 0, side) == row, "record conversion")
        rejects(lambda: reading(text, 1, side))
        rejects(lambda: reading(text[:-1], 0, side))


def sizing():
    for length in (10, 100, 1000, 10000):
        tasks = length*400//8
        entries = list(arrays.jobs(tasks, 3, 1000))
        for i in range(4):
            prev = 0
            for action, step, first, n in entries:
                if step != i or action != "job":
                    continue
                need(first == prev and 1 <= n <= 1000, "missing or duplicated batch")
                prev += n
            need(prev == tasks, "wrong task count")
        need(entries[-2:] == [("merge", 3, 0, 1), ("final", 3, 0, 1)], "last dependency")
    rejects(lambda: list(arrays.jobs(1, 0, 1000)))
    rejects(lambda: list(arrays.jobs(1, 1, 0)))


def trial(e, t, root, side, length, scheduled=False):
    data = (e, t, root, side, length, 3)
    coarse.fit(*data, span=1, chunk=2, cycles=1)
    run = Pass(root, t, 0, 1, full=(length == 1000))
    rejects(run.final)
    rejects(lambda: run.job(-1))
    rejects(lambda: run.job(3))
    rejects(lambda: coarse.fit(*data, span=1, chunk=1, cycles=1))
    change(run.source, run.verify_inputs)
    run.job(2)
    run.job(2)
    rejects(run.merge)
    change(run.path/"batch-000002"/"ends.bin", lambda: run.job(2))
    if scheduled:
        record = schedule(run)
    else:
        for i in range(4):
            stage = Pass(root, t, i, 1, run.full)
            for k in range(stage.tasks):
                stage.job(k)
            result = stage.merge()
            need(stage.merge() == result, "non-repeatable merge")
        record = stage.final()
    need(not record["bad_joins"] and record["span_ticks"] == 4, "invalid last comparison")
    table = run.dest/"table.bin"
    change(table, run.final)
    if length == 100 and side == "B":
        diagnostic_tests(e, table, side, length)
    rejects(lambda: Pass(root, t, 0, 2, run.full).final())
    need(sha(table) == record["table"] and table.stat().st_size == 4*ROW, "wrong table")
    with table.open("rb") as f:
        x = read_row(f, 0)
        need(x[:12] == example(e, side)[:12], "wrong direction")
        for k in range(3):
            x = t.advance(x, 4, length, run.full)
            need(x == read_row(f, k+1), "nonzero interior mismatch")
    prefix = root/"test-prefix.bin"
    prefix.write_bytes(pack(example(e, side)))
    rejects(lambda: resume.extend(e, t, root/"opposite", "B" if side == "F" else "F",
                                  length, prefix, 1, 1, False))
    print("PASS", side, length, "after", record["iteration"], "corrections")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tools", type=Path, required=True)
    p.add_argument("--engine", type=Path, required=True)
    p.add_argument("--finish-suffix", action="store_true",
                   help="also generate and join two full new blocks each way, several minutes")
    a = p.parse_args()
    sizing()
    engine = Engine(a.engine, audit=True)
    tools = Tools(a.tools)
    signed_records(engine)
    with tempfile.TemporaryDirectory(prefix="sjsu offline ") as temp:
        restart_test(engine, tools, Path(temp))
        for side in "FB":
            extension(engine, tools, Path(temp), side, a.finish_suffix)
            for length in (10, 100, 1000, 10000):
                trial(engine, tools, Path(temp)/f"{side}-{length}", side, length, length == 100)
    print("PASS checkpoints, corrections, mutations, arrays and offsets")
