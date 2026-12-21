"""Build a separate high-precision proposal executable and link the Lean reader."""
from __future__ import annotations

import copy
import os
from pathlib import Path
import shlex
import subprocess

from engine import Engine, HERE, get, need, put, sha, stamp


def inputs(e):
    app = e.app
    path = Path("SJSUFull/Refined/Reader")
    components = [app / path.with_suffix(".lean"), app / ".lake/build/ir" / path.with_suffix(".c"),
                  app / ".lake/build/lib/lean" / path.with_suffix(".olean")]
    if e.data["with_rust"]:
        components.append(e.home / "variation.a")
    return dict(base=e.key, files=[sha(p) for p in components],
                reader=sha(HERE / "refined.py"), weights=sha(HERE / "refined/weights.c"))


def build(e):
    """Call after a normal C or Rust-assisted build. Leave the base engine intact."""
    need(e.emit is not None, "build with --with-rust or --with-c")
    out = e.home / "refined"
    out.mkdir()
    original = inputs(e)
    cc = shlex.split(os.environ.get("CC", "cc")) + ["-std=c11", "-O3", "-Wall", "-Wextra"]
    cc.extend(shlex.split(os.environ.get("GMP_CFLAGS", "")))
    libs = shlex.split(os.environ.get("GMP_LIBS", "-lgmp"))
    sources = [HERE / "c/offer.c", HERE / "refined/weights.c", out / "emit.o"]
    if e.data["with_rust"]:
        sources.extend(["-DUSE_RUST", HERE / "rust/bridge.c", e.home / "variation.a"])
        libs += ["-lpthread", "-ldl", "-lm"]
    leanc = e.lean.with_name("leanc")
    reader = e.app / ".lake/build/ir/SJSUFull/Refined/Reader.c"
    commands = [
        cc + ["-Dpropose=refined_propose", "-c", HERE / "c/emit.c", "-o", "emit.o"],
        cc + sources + ["-o", "emit"] + libs,
        [leanc, "-O3", "-fPIC", "-DLEAN_EXPORTING", "-c", reader, "-o", "reader.o"],
        [leanc, "-shared", "-o", "libReader.so", "reader.o", e.lib],
    ]
    for cmd in commands:
        subprocess.run(cmd, check=True, cwd=out, env=e.env)
    need(inputs(e) == original, "build inputs changed")
    put(out / "build.json", dict(inputs=original, commands=[list(map(str, v)) for v in commands],
                                 emit=sha(out / "emit"), library=sha(out / "libReader.so")))


def attach(base: Engine, *, audit=False):
    """Use a separate key so no proof or proposal cache can cross modes."""
    e = copy.copy(base)
    out = e.home / "refined"
    need((out / "build.json").is_file(), "build with --with-refined")
    d = get(out / "build.json")
    need(d["inputs"]["base"] == base.key, "different base engine")
    if audit:
        need(d["inputs"] == inputs(base), "refinement inputs changed")
    e.emit = out / "emit"
    e.lib = out / "libReader.so"
    need(sha(e.emit) == d["emit"] and sha(e.lib) == d["library"], "changed executable")
    e.key = stamp(d)
    e.proposer = base.proposer+"-refined"
    return e
