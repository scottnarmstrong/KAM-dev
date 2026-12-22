#!/usr/bin/env python3
"""Verify one SJSU proof export with Python and optionally the Lean 4.35.0 kernel."""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
HEADER = {"version": "4.35.0", "githash": "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"}
FILES = ("Proof.lean", "report.log", "proof.ndjson.gz")


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def dependencies(text, tag, claims):
    """Read the terminal Lean reports. Their full lists must agree, up to order."""
    rows = re.findall(r"'([\w.]+)' depends on axioms: \[([^]]*)\]\n", text)
    require("".join(f"'{label}' depends on axioms: [{body}]\n" for label, body in rows)
            == text, "unexpected text in Lean output")
    require(rows and [label for label, _ in rows] == [tag + "." + c for c in claims],
            "different theorem labels")
    expected = None
    for _, body in rows:
        names = [name.strip() for name in body.split(",")]
        actual = set(names)
        require(len(names) == len(actual) and STANDARD < actual, "wrong or duplicate axioms")
        require(expected is None or actual == expected, "different dependency reports")
        expected = actual
    return expected


def match_jobs(info, actual):
    """Match the exact generated names independently of the archived dependency lists."""
    shape, root = info["shape"], info["root"]
    k, n, u = shape["length"], shape["count"], shape["unit"]
    lo, hi, side = root["left"], root["right"], root["side"]
    require(all(type(i) is int for i in (k, n, u, lo, hi)), "noninteger proof dimension")
    require(k in (1, 10, 100, 1000, 10000) and u > 0 and 10000 % u == 0, "plan dimensions")
    require(0 <= lo < hi <= n and n * u <= k * 4000000, "wrong interval")
    require(k != 1 or u == 10000, "wrong original block size")
    require(side in ("", "F", "B"), "wrong time direction")
    if side:
        require(hi > lo + 1, "expected a join")
        suffix = (f"Group{side}{lo:03d}To{hi:03d}" if k == 1 else f"S{side}{lo*u}To{hi*u}")
        reports = ["valid"]
    else:
        require(lo == 0 and hi == n, "incomplete two-sided root")
        if k == 1:
            suffix = f"Through{n*2500}"
            reports = ["completed", "exactOrbit", "physical", "canonical"]
            if n == 400:
                reports += ["eachBlock", "millionCenter", "physicalCube", "canonicalCube",
                            "separation"]
        else:
            suffix = f"Bound{k}At{n*u}"
            reports = ["checked", "physical", "exactOrbit", "canonical", "joint", "separated"]
            if k == 10 and n*u == 40000000:
                reports.append("restarts")
    tag = "SJSUNative." + suffix
    require(info["module"] == tag and info["reports"] == reports, "different reported result")
    labels = [tag + "." + claim for claim in reports]
    require(info["claims"] in (labels[:1], labels), "different exported result")
    count = (hi - lo) * (1 if side else 2)
    require(len(actual) == info["compiled_decisions"] + len(STANDARD) == count + len(STANDARD),
            "different assumption count")
    for direction in side or "FB":
        for i in range(lo, hi):
            leaf = f"Block{direction}{i:03d}" if k == 1 else f"S{direction}{i*u}To{(i+1)*u}"
            name = "SJSUNative." + leaf
            require(f"_private.{name}.0.{name}.passed._native.native_decide.ax_1_1" in actual,
                    "missing compiled decision " + name)


def distinct(pairs):
    result = dict(pairs)
    require(len(pairs) == len(result), "duplicate JSON key")
    return result


def parts(label):
    """The private scope number in generated names is numeric, unlike a string of digits."""
    return tuple(int(k) if k.isdecimal() else k for k in label.split("."))


def lookup(names, index):
    require(type(index) is int and 0 <= index < len(names), "nonexistent name")
    return names[index]


def inspect(stream, claims, assumptions):
    """Check names in the output of the pinned exporter. The kernel checks the terms."""
    targets = {parts(name) for name in claims}
    expected = {parts(name) for name in assumptions}
    require(len(targets) == len(claims) > 0, "missing or duplicate claims")
    names = [()]
    found, axioms = set(), set()
    rows = size = theorems = 0
    h = hashlib.sha256()
    decode = json.JSONDecoder(object_pairs_hook=distinct).decode
    for line in stream:
        rows += 1
        size += len(line)
        h.update(line)
        obj = decode(line.decode("utf-8"))
        require(isinstance(obj, dict), "expected an export object")
        if rows == 1:
            require(set(obj) == {"meta"}, "expected export header")
            meta = obj["meta"]
            require(meta["lean"] == HEADER and meta["format"]["version"] == "3.1.0",
                    "unexpected Lean export format")
        elif "axiom" in obj:
            require(len(obj) == 1, "ambiguous axiom record")
            data = obj["axiom"]
            label = lookup(names, data["name"])
            require(data["isUnsafe"] is False and label not in axioms and label in expected,
                    f"unexpected axiom {label!r}")
            axioms.add(label)
        elif "thm" in obj:
            require(len(obj) == 1, "ambiguous theorem record")
            theorems += 1
            data = obj["thm"]
            label = lookup(names, data["name"])
            if label in targets:
                require("type" in data and "value" in data and label not in found,
                        f"missing or repeated theorem {label!r}")
                found.add(label)
        elif "in" in obj:
            require(type(obj["in"]) is int and obj["in"] == len(names), "nonconsecutive name")
            require(set(obj) in ({"in", "str"}, {"in", "num"}), "ambiguous name record")
            if "str" in obj:
                node = obj["str"]
                name = node["str"]
                require(set(node) == {"pre", "str"} and type(name) is str, "name string")
            else:
                node = obj["num"]
                name = node["i"]
                require(set(node) == {"pre", "i"} and type(name) is int and name >= 0,
                        "name number")
            names.append(lookup(names, node["pre"]) + (name,))
    require(axioms == expected and found == targets, "missing assumptions or claims")
    return dict(lines=rows, bytes=size, theorems=theorems, sha256=h.hexdigest())


def kernel(path, checker):
    """Load just the exported declarations into an empty Lean kernel environment."""
    run = subprocess.run([checker, "--from-export", str(path)], capture_output=True)
    require(run.returncode == 0 and not run.stderr and
            run.stdout.strip() == b"Lean default kernel accepts the solution",
            f"kernel rejected export ({run.returncode}) {run.stdout[:400]} {run.stderr[:400]}")
    print(run.stdout.decode().strip())


def verify(folder, receipt, checker=None):
    raw = (folder / "receipt.json").read_bytes()
    require(hashlib.sha256(raw).hexdigest() == receipt, "receipt fingerprint")
    info = json.loads(raw)
    require(info["files"] == {f: digest(folder / f) for f in FILES}, "different bundle")
    expected = dependencies((folder / "report.log").read_text(encoding="utf-8"),
                            info["module"], info["reports"])
    match_jobs(info, expected)
    with gzip.open(folder / "proof.ndjson.gz", "rb") as stream:
        require(inspect(stream, info["claims"], expected) == info["export"], "different terms")
    print("Selected declarations:", ", ".join(info["claims"]), flush=True)
    print("Standard axioms plus", len(expected) - len(STANDARD), "compiled decisions.", flush=True)
    if checker:
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "terms.ndjson"
            with gzip.open(folder / "proof.ndjson.gz", "rb") as src, path.open("wb") as dst:
                while data := src.read(1024 * 1024):
                    dst.write(data)
            require(digest(path) == info["export"]["sha256"], "terms changed before replay")
            kernel(path, checker)
    else:
        print("Inspection only. Pass --leanchecker to check the proof terms.")
    print("Numerical decisions have not been recomputed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bundle", type=Path, required=True)
    parser.add_argument("--receipt", required=True, help="expected SHA-256 of receipt.json")
    parser.add_argument("--leanchecker", help="path to Lean 4.35.0 leanchecker")
    opts = parser.parse_args()
    verify(opts.bundle, opts.receipt, opts.leanchecker)
