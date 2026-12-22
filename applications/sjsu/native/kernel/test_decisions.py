#!/usr/bin/env python3
"""Exercise the historical decision checker on the recorded proof and changed inputs."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import decisions
from decisions import require


def declarations(raw):
    names = [""]
    rows = {}
    for line in raw.splitlines(keepends=True):
        if line.startswith(b'{"in":'):
            obj = json.loads(line)
            node = obj["str"] if "str" in obj else obj["num"]
            name = node["str"] if "str" in node else str(node["i"])
            pre = names[node["pre"]]
            names.append((pre + "." if pre else "") + name)
        elif line.startswith((b'{"def":', b'{"thm":', b'{"axiom":')):
            key, data = next(iter(json.loads(line).items()))
            rows[names[data["name"]]] = (line, key, data)
    return rows


def decision(tag):
    return (f"_private.SJSUAdaptive.Block{tag}.0."
            f"SJSUAdaptive.block{tag}._native.native_decide.ax_1_1")


def tests(folder, segment, project):
    raw = decisions.read(segment)
    tools = decisions.toolchain()
    binary = decisions.build(folder, tools)
    decisions.run(tools, binary, raw, project)
    bad = folder / "changed.gz"
    data = segment.read_bytes()
    bad.write_bytes(data[:-1] + bytes([data[-1] ^ 1]))
    try:
        decisions.read(bad)
    except ValueError as ex:
        require("different compressed segment" in str(ex), str(ex))
    else:
        raise AssertionError("altered archive accepted")

    # Send deliberately altered copies directly to Lean after testing the fingerprint guard.
    rows = declarations(raw)

    def change(name, field, replacement):
        line, kind, body = rows[name]
        obj = {kind: {**body, field: replacement}}
        other = json.dumps(obj, separators=(",", ":")).encode() + b"\n"
        require(other != line and raw.count(line) == 1, "mutation setup")
        return raw.replace(line, other)

    def reject(changed, reason, *, local=False, tables=decisions.SCHEDULE):
        cmd = decisions.command(tools, binary, local, tables)
        proc = subprocess.run(cmd, input=changed, cwd=decisions.APP, env=decisions.clean(),
                              capture_output=True)
        require(proc.returncode != 0 and reason.encode() in proc.stderr, str(proc.stderr[:500]))
        print("Rejected:", reason, flush=True)

    for tag, wrong in [("B014", "F014"), ("B399", "B398")]:
        bad_type = rows[decision(wrong)][2]["type"]
        reject(change(decision(tag), "type", bad_type),
               "unexpected decision type SJSUAdaptive.block" + tag)
    wrong = rows["SJSUAdaptive.blockB015"][2]["value"]
    reject(change("SJSUAdaptive.blockB016", "value", wrong),
           "unexpected block proof SJSUAdaptive.blockB016")
    last = "SJSUNative.Through1000000.completed"
    reject(change(last, "type", rows["SJSUAdaptive.blockB399"][2]["type"]),
           "unexpected theorem type " + last)
    (folder / "forward-5bbf63cc.hex").write_bytes(
        (decisions.SCHEDULE / "backward-696d8b15.hex").read_bytes())
    reject(raw, "unexpected definition SJSUProof.forwardData", tables=folder)
    if project:
        name = "SJSUColumns.checkBlock"
        reject(change(name, "value", rows["SJSUTaylor.checkBlock"][2]["value"]),
               "unexpected definition " + name, local=True)
        reject(change(last, "value", rows[last][2]["type"]),
               "declaration type mismatch", local=True)
    print("PASS exact decisions and negative tests")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("segment", type=Path)
    parser.add_argument("--project", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        tests(Path(work), args.segment, args.project)
