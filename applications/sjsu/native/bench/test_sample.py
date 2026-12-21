#!/usr/bin/env python3
"""Check the sample array and dispatch with inert local data. No Lean jobs or scheduler."""
from __future__ import annotations

import json
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import sample
from engine import need, sha
from plan import Shape


def rejected(f):
    try:
        f()
    except ValueError:
        return
    raise AssertionError("an invalid selection was accepted")


def test_slots():
    for length in (1, 10, 100, 1000, 10000):
        for n in (1, 2, 3, 5, 400*length):
            p = SimpleNamespace(shape=Shape(length, n))
            for k in [2, 3, 4, 17, 128]:
                slots = sample.select(p, k, [])
                need(slots == sorted(set(slots)), "unordered or duplicate jobs")
                need(len(slots) == 2*min(k, n), "wrong subset")
                need(slots[:2] == [0, 1] and slots[-2:] == [2*n-2, 2*n-1], "missed boundary")
                ix = [i//2 for i in slots[::2]]
                need([2*i+1 for i in ix] == slots[1::2], "wrong backward jobs")
                gaps = [b-a for a, b in zip(ix, ix[1:])]
                need(not gaps or max(gaps)-min(gaps) <= 1, "uneven spacing")
    rejected(lambda: sample.uniform(1, 1))
    rejected(lambda: sample.uniform(1, 129))


def test_dispatch(path):
    key = "a"*64
    (path/"id").write_text(key+"\n")
    p = SimpleNamespace(shape=Shape(10, 4000), home=path, key=key,
                        engine=SimpleNamespace(key="engine"),
                        spec={"inputs": {"F.bin": "f", "B.bin": "b"}})
    f = dict(side="F", table="f", engine="engine", length=10, unit=10000, pieces=4000,
             rows=4001, frame_row=200, proposed_inverse_row=3999,
             tool=sha(HERE.parent/"checkpoints/Inspect.lean"))
    b = dict(f, side="B", table="b", frame_row=0, proposed_inverse_row=4000)
    slots = sample.select(p, 2, [f, b])
    need(slots == [0, 1, 398, 400, 7996, 7998, 7999], "wrong peak neighbors")
    rejected(lambda: sample.select(p, 2, [b, f, b]))
    for k in f:
        rejected(lambda: sample.select(p, 2, [dict(f, **{k: -1})]))
    rejected(lambda: sample.script(p, slots, 0, 500))
    rejected(lambda: sample.script(p, slots, 7, 6))
    rejected(lambda: sample.script(p, slots+[8000], 7, 50))
    send = sample.script(p, slots, 4, 7)
    subprocess.run(["bash", "-n"], input=send, text=True, check=True)
    words = shlex.split(send.splitlines()[-1])
    need("--array=0-6%4" in words, "wrong array")
    args = words[words.index(str(HERE/"sample.sh")):]
    need(args[1:4] == [str(HERE.parent/"sjsu.py"), str(path), key], "wrong plan")
    stub = path/"record.py"
    stub.write_text("import json,sys\nprint(json.dumps(sys.argv[1:]))\n")
    args[1] = str(stub)

    def invoke(task):
        return subprocess.run(["bash", *args], env=dict(os.environ, SLURM_ARRAY_TASK_ID=str(task)),
                              text=True, capture_output=True)
    for i, n in enumerate(slots):
        r = invoke(i)
        need(r.returncode == 0 and json.loads(r.stdout) ==
             ["job", "--out", str(path), "--stage", "0", "--id", str(n)], "wrong job")
    for invalid in ("", "word", "00", "-1", 7, 1000):
        need(invoke(invalid).returncode != 0, "accepted invalid task")
    (path/"id").write_text("different\n")
    need(invoke(0).returncode != 0, "accepted changed plan")


if __name__ == "__main__":
    test_slots()
    with tempfile.TemporaryDirectory(prefix="SJSU sample ' ") as tmp:
        test_dispatch(Path(tmp))
    print("PASS sample positions, diagnostic neighbors, offsets and rejection cases")
