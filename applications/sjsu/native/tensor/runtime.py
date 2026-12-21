"""Build and fingerprint the optional quadratic checker and standalone proposer."""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import plan
from engine import Engine, IMPORT, get, need, put, sha, stamp, timed


def components(engine):
    """Reuse the original compiled checker for the complete first-order calculation."""
    order = {}
    base = engine.app / ".lake/build"

    def add(name):
        if name in order or name in engine.data["modules"] or name == "Std":
            return
        need(name.startswith("SJSUFull.Tensor."), "new arithmetic dependency " + name)
        stem = Path(*name.split("."))
        source = engine.app / stem.with_suffix(".lean")
        for dep in IMPORT.findall(source.read_text(encoding="utf-8")):
            add(dep)
        order[name] = (source, base / "ir" / stem.with_suffix(".c"),
                       base / "lib/lean" / stem.with_suffix(".olean"))

    add("SJSUFull.Tensor.Scan")
    return order


def identity(e):
    return dict(engine=e.key, project=plan.project_digest(e),
                code={k: [sha(x) for x in v] for k, v in components(e).items()},
                proposal=sha(HERE / "bend.cpp"))


def build(engine, out):
    e = Engine(engine, audit=True)
    need(e.emit is not None, "build an engine with --with-rust or --with-c")
    out = out.resolve()
    need(not out.is_relative_to(e.kam) and not out.is_relative_to(e.home),
         "choose a separate build directory outside the checkout")
    need(not out.exists() or not any(out.iterdir()), "nonempty output path")
    out.mkdir(parents=True, exist_ok=True)
    initial = identity(e)
    leanc = e.lean.with_name("leanc")

    def call(args):
        subprocess.run(args, cwd=out, env=e.env, check=True)

    objects = []
    for name, (_, c, _) in components(e).items():
        obj = out / (name + ".o")
        call([leanc, "-O3", "-fPIC", "-DLEAN_EXPORTING", "-c", c, "-o", obj])
        objects.append(obj)
    lib = out / "libTensor.so"
    call([leanc, "-shared", "-o", lib, *objects, e.lib])
    cxx = shlex.split(os.environ.get("CXX", "c++"))
    flags = shlex.split(os.environ.get("GMP_CFLAGS", ""))
    libs = shlex.split(os.environ.get("GMP_LIBS", "-lgmp"))
    cmd = cxx + ["-std=c++17", "-O3", "-Wall", "-Wextra"] + flags
    cmd += [str(HERE / "bend.cpp"), "-o", "bend"] + libs
    call(cmd)
    need(identity(e) == initial, "build inputs changed")
    put(out / "build.json", dict(inputs=initial, base=str(e.home), command=cmd,
                                proposer=sha(out / "bend"), library=sha(lib)))


class Runtime:
    def __init__(self, path, *, audit=False):
        self.home = path.resolve()
        self.data = d = get(self.home / "build.json")
        self.engine = e = Engine(Path(d["base"]), audit=audit)
        self.key = stamp(d)
        self.bend = self.home / "bend"
        e.lib = self.home / "libTensor.so"
        need(e.key == d["inputs"]["engine"] and e.emit is not None, "wrong base engine")
        need(sha(e.lib) == d["library"] and sha(self.bend) == d["proposer"], "build changed")
        if audit:
            need(identity(e) == d["inputs"], "compiler inputs changed")

    def propose(self, path, n, terms, order):
        cmd = [self.bend, "proposal.txt", "left", "extra", "next", str(n), str(terms), str(order)]
        proc, time = timed(cmd, cwd=path, env=self.engine.env)
        need(proc.returncode == 0, "quadratic proposal failed")
        return time


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--engine", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    args = p.parse_args()
    build(args.engine, args.out)
    print("Built quadratic checker", Runtime(args.out, audit=True).key)
