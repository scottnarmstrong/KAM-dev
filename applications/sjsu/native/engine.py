"""Build once, outside KAM-dev. All workers use the same Lean installation."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import time

import proposal

HERE = Path(__file__).resolve().parent
PURE = frozenset(("propext", "Classical.choice", "Quot.sound"))
APP = Path("applications/sjsu/validated")
IMPORT = re.compile(r"^(?:(?:public|meta) )*import ([\w.]+)", re.M)


def need(ok, what):
    if not ok:
        raise ValueError(what)


def sha(path):
    h = hashlib.sha256()
    with Path(path).open("rb") as f:
        for b in iter(lambda: f.read(1024 * 1024), b""):
            h.update(b)
    return h.hexdigest()


def stamp(data):
    return hashlib.sha256(json.dumps(data, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def put(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n", encoding="utf-8")


def get(path):
    return json.loads(path.read_text(encoding="utf-8"))


def timed(cmd, *, cwd, env, **kwargs):
    def elapsed():
        u = resource.getrusage(resource.RUSAGE_CHILDREN)
        return u.ru_utime + u.ru_stime
    t = elapsed()
    clock = time.monotonic()
    p = subprocess.run(cmd, cwd=cwd, env=env, **kwargs)
    return p, dict(cpu=round(elapsed() - t, 6), wall=round(time.monotonic() - clock, 6))


def environment():
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    for k in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(k, None)
    return env


def toolchain(app):
    env = environment()

    def output(*cmd):
        return subprocess.check_output(cmd, cwd=app, env=env, text=True).strip()

    lean = Path(output("elan", "which", "lean"))
    version = output(lean, "--version")
    need("version 4.35.0" in version, version)
    paths = output("lake", "env", "printenv", "LEAN_PATH").split(os.pathsep)
    paths = [str((app / x).resolve()) for x in paths if x]
    return dict(lean=str(lean), version=version, paths=paths, binary=sha(lean))


def local_sources(with_rust=False):
    names = ["SJSUNative/DirectPath.lean", "engine.py", "c/emit.c", *proposal.sources(with_rust)]
    return {name: sha(HERE / name) for name in names}


def modules(app, out):
    """Topological order of the integer calculation. No mathematical library in the C build."""
    order = {}

    def add(name):
        if name in order or name == "Std":
            return
        need(name.startswith("SJSUFull.") or name == "SJSUNative.DirectPath", "arithmetic import " + name)
        stem = Path(*name.split("."))
        src, ir, obj = app, app / ".lake/build/ir", app / ".lake/build/lib/lean"
        if name == "SJSUNative.DirectPath":
            src, ir, obj = HERE, out, out
        f = src / stem.with_suffix(".lean")
        for dep in IMPORT.findall(f.read_text(encoding="utf-8")):
            add(dep)
        order[name] = (f, ir / stem.with_suffix(".c"), obj / stem.with_suffix(".olean"))

    add("SJSUNative.DirectPath")
    add("SJSUFull.Feed.Direct")
    add("SJSUFull.TenGyr.Rules")
    add("SJSUFull.Symmetric.Tests")
    add("SJSUFull.Batched.Tests")
    add("SJSUFull.Schedule.Input")
    return order


def sources(app):
    # Both the numerical and mathematical code should match that used for the release.
    paths = [app / name for name in ("SJSUFull.lean", "Audit.lean")]
    paths.extend(sorted((app / "SJSUFull").rglob("*.lean")))
    paths.extend(sorted((app / "SJSUFull").rglob("*.hex")))
    return {str(f.relative_to(app)): sha(f) for f in paths}


def files(order):
    return {name: [sha(x) for x in artifacts] for name, artifacts in order.items()}


def build(kam, out, with_c, with_rust=False):
    kam, out = kam.resolve(), out.resolve()
    app = kam / APP
    need(app.is_dir() and not out.is_relative_to(kam), "use a build directory outside the checkout")
    need(not out.exists() or not any(out.iterdir()), "build directory must be empty")
    out.mkdir(parents=True, exist_ok=True)
    (out / "SJSUNative").mkdir()
    identity = toolchain(app)
    lean = Path(identity["lean"])
    leanc = lean.with_name("leanc")
    env = environment()
    env["LEAN_PATH"] = os.pathsep.join([str(out)] + identity["paths"])

    def call(cwd, *args):
        p = subprocess.run(args, cwd=cwd, env=env, stderr=subprocess.STDOUT,
                           stdout=subprocess.PIPE, text=True)
        need(p.returncode == 0, "build error " + p.stdout[-1800:])
        return p.stdout

    order = modules(app, out)
    origin = sources(app)
    driver = local_sources(with_rust)
    objects = []
    for name, (source, c, obj) in order.items():
        if name == "SJSUNative.DirectPath":
            log = call(HERE, lean, "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                       "-c", c, "-o", obj, source)
            need(not log.strip(), "DirectPath diagnostics " + log[:500])
        need(c.is_file() and obj.is_file(), f"build the opt-in application first, missing {name}")
        part = out / (name + ".o")
        call(app, leanc, "-O3", "-fPIC", "-DLEAN_EXPORTING", "-c", c, "-o", part)
        objects.append(part)
    call(app, leanc, "-shared", "-o", out / "libCheck.so", *objects)
    extra = {}
    commands = []
    if with_c or with_rust:
        commands = proposal.commands(out, "emit", with_rust)
        for cmd in commands:
            call(HERE, *cmd)
        extra = {"emit": sha(out / "emit")}
    data = dict(toolchain=identity, kam=str(kam), modules=files(order), source=stamp(origin),
                driver=driver, with_rust=with_rust, proposal_commands=commands,
                outputs={"libCheck.so": sha(out / "libCheck.so"), **extra})
    need(driver == local_sources(with_rust), "driver changed during build")
    need(sources(app) == origin, "sources changed during build")
    put(out / "build.json", data)
    return data


class Engine:
    """Quick worker checks plus full fingerprinting at preparation and audit."""

    def __init__(self, path, *, audit=False):
        self.home = path.resolve()
        self.data = d = get(self.home / "build.json")
        self.kam = Path(d["kam"])
        self.app = self.kam / APP
        self.key = stamp(d)
        tc = d["toolchain"]
        self.lean = Path(tc["lean"])
        self.env = environment()
        self.env["LEAN_PATH"] = os.pathsep.join([str(self.home)] + tc["paths"])
        self.lib = self.home / "libCheck.so"
        self.emit = self.home / "emit" if "emit" in d["outputs"] else None
        need(type(d["with_rust"]) is bool and (not d["with_rust"] or self.emit is not None),
             "invalid generator selection")
        self.proposer = ("c-gmp-rust" if d["with_rust"] else "c-gmp") if self.emit else None
        need(sha(self.lean) == tc["binary"] and d["driver"] == local_sources(d["with_rust"]),
             "toolchain or driver changed")
        for name, digest in d["outputs"].items():
            need(sha(self.home / name) == digest, "changed executable " + name)
        if audit:
            need(toolchain(self.app) == tc, "changed Lean paths or version")
            need(stamp(sources(self.app)) == d["source"], "application sources changed")
            need(files(modules(self.app, self.home)) == d["modules"], "compiler inputs changed")

    def compile_log(self, cwd, module, arts, native):
        """Return the raw log path for an exact audit by the caller."""
        cwd = cwd.resolve()
        out = cwd / (module + ".olean")
        setup = cwd / "setup.json"
        # Names of public .olean files suffice. Private imports do not need to be rematerialized.
        put(setup, dict(name=module, isModule=True, plugins=[], dynlibs=[], options={},
                        importArts={k: [[str(v.resolve())], []] for k, v in arts.items()}))
        args = [self.lean, "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                "-R", cwd, "-o", out, "--setup=" + str(setup)]
        if native:
            args.append("--load-dynlib=" + str(self.lib))
        args.append(cwd / Path(*module.split(".")).with_suffix(".lean"))
        log = cwd / (module + ".log")
        with log.open("wb") as stream:
            p, record = timed(args, cwd=cwd, env=self.env, stdout=stream, stderr=subprocess.STDOUT)
        if p.returncode:
            with log.open("r", encoding="utf-8", errors="replace") as stream:
                raise ValueError("Lean failed on " + module + " " + stream.read(1250))
        return log, record

    def compile(self, cwd, module, arts, native):
        log, record = self.compile_log(cwd, module, arts, native)
        output = log.read_text(encoding="utf-8")
        need(not re.search(r"(error|warning):", output),
             "Lean failed on " + module + " " + output[:1250])
        return output, record
