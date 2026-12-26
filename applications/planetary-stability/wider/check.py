#!/usr/bin/env python3
"""Check the implications, or apply them to the two December 26 production roots.

This driver only reads the kit. It never schedules a job, runs a numerical
integration, loads the native evaluator, or creates new annual decisions.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess as sp
import sys
import tempfile
import time

BASE = Path(__file__).resolve().parent
MATHLIB = "56a005855ea17e0b0958f73ec801ae140b0a1679"
STD = {"propext", "Classical.choice", "Quot.sound"}
NATIVE = re.compile(r"_private\.LongFrom(0|[1-9]\d*)To([1-9]\d*)\.0\.LongFrom\1To\2"
                    r"\.passed\._native\.native_decide\.ax_1_1")
TARGETS = ["SS9Wide.result", "WideCheck.fromParts", "SS9Wide.Full.nearby",
           "SS9Wide.Full.family", "SS9Wide.displaced", "SS9Wide.independent",
           "SS9Wide.Limit.uniform_ceiling"]
REC = json.loads((BASE / "tests/published-record.json").read_text())["identity"]


def require(good, reason):
    if not good:
        raise ValueError(reason)


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def assumptions(log, names, count=0):
    """Match the kit's exact expected annual list in bounded memory."""
    with log.open() as f:
        for name in names:
            expected = f"'{name}' depends on axioms:"
            line = f.readline().strip()
            require(line.startswith(expected), f"expected {expected!r}, got {line[:200]!r}")
            seen = bytearray(count)
            standard = set()
            pending = line[len(expected):].lstrip()
            if not pending:
                pending = f.readline().strip()
            require(pending.startswith("["), "missing opening bracket")
            pending = pending[1:]
            while True:
                final = pending.endswith("]")
                if final:
                    pending = pending[:-1]
                for item in pending.split(","):
                    item = item.strip()
                    if not item:
                        continue
                    if item in STD:
                        require(item not in standard, "repeated standard axiom")
                        standard.add(item)
                        continue
                    m = NATIVE.fullmatch(item)
                    require(m is not None, f"unrecognized axiom {item[:200]}")
                    a, b = map(int, m.groups())
                    require(a % 128 == 0 and b == a + 128 and a // 128 < count, "bad annual range")
                    require(not seen[a // 128], "duplicate annual assumption")
                    seen[a // 128] = 1
                if final:
                    break
                pending = f.readline()
                require(pending, "truncated assumption list")
                pending = pending.strip()
            require(standard == STD and all(seen), f"incomplete assumptions for {name}")
        require(not f.read().strip(), "extra output in assumption log")


def roots_at(folder):
    roots = {}
    for r in REC["roots"]:
        name = f"LongFrom{r['first']}To{r['last']}"
        obj = folder / name / (name + ".olean")
        if not obj.is_file():
            obj = folder / (name + ".olean")
        require(obj.is_file(), f"missing original root {obj}")
        require(sha(obj) == r["olean"], f"root differs from the published receipt: {name}")
        roots[name] = obj.resolve()
    return roots


def read_environment(formal, kit):
    toolchain = (formal / "lean-toolchain").read_text().strip()
    require(toolchain == "leanprover/lean4:v4.35.0", "wrong Lean toolchain")
    packages = Path(os.environ.get("SS9_PACKAGES", formal / ".lake/packages")).resolve()
    lib = packages / "mathlib"
    require((lib / ".lake/build/lib/lean/Mathlib").is_dir(), "set SS9_PACKAGES to built dependencies")
    rev = sp.check_output(["git", "-C", lib, "rev-parse", "HEAD"], text=True).strip()
    require(rev == MATHLIB, "wrong Mathlib revision")
    env = dict(os.environ, ELAN_TOOLCHAIN=toolchain, LEAN_NUM_THREADS="1",
               SS9_PACKAGES=str(packages), PYTHONDONTWRITEBYTECODE="1")
    lean = Path(sp.check_output(["elan", "which", "lean"], cwd=formal, env=env, text=True).strip())
    version = sp.check_output([lean, "--version"], env=env, text=True).strip()
    require(version.startswith("Lean (version 4.35.0,"), version)
    obj = formal / "build"
    long = obj / "million"
    sources = json.loads((BASE / "tests/prerequisites.json").read_text())
    for module, digest in sources.items():
        relative = Path(*module.split("."))
        src = long if module.startswith("SS9L.") else formal
        path = (src / relative).with_suffix(".lean")
        if not path.exists():
            path = (formal / relative).with_suffix(".lean")
        require(sha(path) == digest, f"changed dependency {path}")
        dst = long / "objects" if module.startswith("SS9L.") else obj
        target = (dst / relative).with_suffix(".olean")
        require(target.is_file(), f"missing compiled dependency {target}")
        record = obj / "checks" / module / "record.json"
        if record.is_file():
            info = json.loads(record.read_text())
            require(info["input"]["source"] == digest, f"stale build record for {module}")
            require(sha(target) in info["products"].values(), f"stale compiled object {module}")
    if kit:
        require(sha(kit / "engine/engine.json") == REC["engine"], "wrong production engine")
        signed = sp.check_output([sys.executable, "-B", formal / "million/pin.py"],
                                 cwd=formal, env=env, text=True).strip()
        require(signed == REC["engine"], "kit pin verification failed")
    paths = [long / "objects", long, obj, *sorted(packages.glob("*/.lake/build/lib/lean"))]
    return lean, version, env, paths


def modules(elements=False):
    found = set()

    def visit(mod):
        if mod in found:
            return
        src = BASE / (mod.replace(".", "/") + ".lean")
        found.add(mod)
        for ref in re.findall(r"^(?:public )?import (SS9Wide\.[\w.]+)", src.read_text(), re.M):
            yield from visit(ref)
        yield mod, src

    yield from visit("SS9Wide.Result")
    yield from visit("SS9Wide.Baseline")
    if elements:
        yield from visit("SS9Wide.Benchmark")


def run(args):
    os.umask(0o077)
    kit = args.kit.resolve() if args.kit else None
    formal = kit / "engine/formal" if kit else args.formal.resolve()
    roots = roots_at(kit / "work/certified1000000") if kit else {}
    lean, version, env, paths = read_environment(formal, kit)
    print(f"{version}\nVerified SS9 prerequisites and Mathlib {MATHLIB}", flush=True)
    if args.preflight:
        print("Preflight only. No theorems compiled.")
        return
    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="ss9-wide-", dir=out))
    print("Writing fresh results in", work, flush=True)
    libs = work / "lib"
    libs.mkdir()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [libs, *paths]))
    stats = {}

    def check(name, file, targets=None, arts=None, count=0):
        obj = (libs / Path(*name.split("."))).with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        log = work / (name + ".log")
        cmd = [lean, "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
               "-R", BASE if name.startswith("SS9Wide.") else file.parent, "-o", obj]
        if arts is not None:
            setup = work / (name + ".setup.json")
            setup.write_text(json.dumps(dict(name=name, isModule=True, plugins=[], dynlibs=[],
                options={}, importArts={m: [[str(p)], []] for m, p in arts.items()})))
            cmd.append("--setup=" + str(setup))
        start = time.monotonic()
        cost = cpu()
        with log.open("wb") as fd:
            rc = sp.run([*cmd, file], cwd=work, env=env, stdout=fd, stderr=sp.STDOUT).returncode
        if rc:
            with log.open(errors="replace") as f:
                raise RuntimeError(f"{name} failed. See {log}\n{f.read(1600)}")
        if targets:
            assumptions(log, targets, count)
        else:
            require(log.stat().st_size == 0, f"unexpected output: {log}")
        stats[name] = dict(source=sha(file), olean=sha(obj), log=sha(log), seconds=round(
            time.monotonic()-start, 3), cpu_seconds=round(cpu()-cost, 3), native_per_target=count)
        print(f"{name} checked in {stats[name]['seconds']:.1f} s", flush=True)
        return obj

    for mod, src in modules(args.elements):
        check(mod, src)
    guard = check("Implication", BASE / "tests/Implication.lean", TARGETS, {})
    check("ImportImplication", BASE / "tests/ImportImplication.lean", ["WideCheck.fromParts"],
          {"Implication": guard})
    print("Generic implications verified using only the three standard axioms.", flush=True)
    if args.elements:
        names = ["Guard.bands", "Guard.within", "energy_derivative", "eccentricity_derivative",
                 "Benchmark.safe", "million_if_controlled"]
        check("Elements", BASE / "tests/Elements.lean", ["SS9Wide.Elements." + k for k in names])
        print("Element reduction checked. The long-time control hypothesis remains open.", flush=True)
    if roots:
        total = REC["native_decisions"]
        proof = check("LongRelaxed", BASE / "LongRelaxed.lean", ["LongRelaxed.all"], roots, total)
        check("ImportLongRelaxed", BASE / "tests/ImportLongRelaxed.lean",
              ["LongRelaxed.nearby"], {"LongRelaxed": proof}, total)
        require(roots_at(kit / "work/certified1000000") == roots, "root paths changed")
        print("Applied and re-imported the two original roots. All annual assumptions matched.")
    else:
        print("No production roots supplied. The million-year statements remain implications.")
    result = dict(lean=version, mathlib=MATHLIB, production_roots_applied=bool(roots),
                  original=REC if roots else None, modules=stats)
    (work / "record.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print("Record", work / "record.json", flush=True)


def cpu():
    u = resource.getrusage(resource.RUSAGE_CHILDREN)
    return u.ru_utime + u.ru_stime


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    source = p.add_mutually_exclusive_group(required=True)
    source.add_argument("--formal", type=Path, help="already built planetary-stability/formal directory")
    source.add_argument("--kit", type=Path, help="original unpacked kit with its work/certified1000000")
    p.add_argument("--elements", action="store_true", help="also check the orbital-element reduction")
    p.add_argument("--preflight", action="store_true", help="check the environment and inputs only")
    p.add_argument("--output", type=Path, default=Path.cwd(), help="parent for a new check directory")
    run(p.parse_args())
