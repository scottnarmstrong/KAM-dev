"""Replay a checkpoint and present consecutive proposals to the Lean checker.

The two producer programs have no path into the Lean process except for the
ASCII integers. Only the public theorem, the pinned endpoints and the hashes
of its inputs need to survive each proof. Regeneration is deterministic for
the pinned producer and machine.
"""
import hashlib
import json
import os
import re
import resource
import subprocess as sp
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent
BUILD = FORMAL / "build"
BIN = BUILD / "million"
LIB = BIN / "libMillion.so"
LIMIT = 128000000
STRIDE = 32000
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
SUFFIX = "passed._native.native_decide.ax_1_1"


def need(ok, what):
    if not ok:
        raise ValueError(what)


def digest(x):
    return hashlib.sha256(x).hexdigest()


def sha(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def dump(path, obj):
    path.write_text(json.dumps(obj, sort_keys=True, indent=2) + "\n")


def decide_name(mod):
    need(re.fullmatch(r"LongFrom[0-9]+To[0-9]+", mod), "invalid leaf name")
    return f"_private.{mod}.0.{mod}.{SUFFIX}"


def check_log(text, targets, leaves, local=False):
    """Match all assumptions including the private module and the ordinal."""
    need("warning" not in text and "error" not in text, text[:400])
    expected = STANDARD | ({SUFFIX} if local else {decide_name(m) for m in leaves})
    need(len(expected) == 3 + len(leaves), "repeated decision")
    it = re.finditer(r"'([.\w]+)' depends on axioms:\s*\[([^\]]*)\]", text)
    cursor = 0
    got = []
    for m in it:
        need(not text[cursor:m.start()].strip(), "unexpected compiler output")
        got.append(m[1])
        used = [x.strip() for x in m[2].split(",")]
        actual = set(used)
        need(len(actual) == len(used) and actual == expected,
             "unexpected assumptions on " + m[1] + ", difference " +
             repr(sorted(actual ^ expected)[:6]))
        cursor = m.end()
    need(got == list(targets) and not text[cursor:].strip(),
         "missing audit or unexpected output " + text[:400])


def read(f, n):
    data = f.read(n)
    need(len(data) == n, "truncated proposal")
    return data


def u32(f):
    return int.from_bytes(read(f, 4), "little")


def u64(f):
    return int.from_bytes(read(f, 8), "little")


def endpoint(f, length):
    need(324 <= length < 220000, "invalid endpoint length")
    return read(f, length)


class Proposals:
    def __init__(self, src, start, stop):
        self.src = src
        need(read(src, 4) == b"SS9H" and u64(src) == start, "wrong proposal date")
        self.node = endpoint(src, u32(src))
        self.at = start
        self.stop = stop
        self.count = 0

    def take(self, stop, dst):
        """One temporary proposal file, even for an entire checkpoint replay."""
        need(self.at < stop <= self.stop, "invalid end of batch")
        size = 0
        left = self.node
        with dst.open("xb") as out:
            out.write(left)
            while self.at < stop:
                total = 0
                while total < 2:
                    n = u32(self.src)
                    need(3601 <= n < 2400000, "missing or excessive piece")
                    k = u32(self.src)
                    data = read(self.src, n)
                    tick = data[0] - 48
                    need(tick in (1, 2) and total + tick <= 2, "invalid split tick")
                    total += tick
                    self.node = endpoint(self.src, k)
                    out.write(data)
                    out.write(self.node)
                    size += 1
                    self.count += 1
                self.at += 1
        return left, self.node, size

    def finish(self):
        need(self.at == self.stop and u32(self.src) == 0 and
             u64(self.src) == self.stop and u64(self.src) == self.count and
             self.src.read(1) == b"", "proposal termination")


def lean_path():
    root = Path(os.environ.get("SS9_PACKAGES", FORMAL / ".lake/packages")).resolve()
    libs = sorted(root.glob("*/.lake/build/lib/lean"))
    return os.pathsep.join(map(str, [BIN, BUILD, *libs]))


def toolchain():
    lean = Path(sp.check_output(["elan", "which", "lean"], cwd=FORMAL, text=True).strip())
    version = sp.check_output([lean, "--version"], cwd=FORMAL, text=True).strip()
    need(version.startswith("Lean (version 4.35.0,"), version)
    return lean, version


def usage():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime


def compile_module(lean, tmp, mod, code, arts, native):
    tmp = tmp.resolve()
    src = tmp / (mod + ".lean")
    src.write_text(code)
    setup = tmp / "setup.json"
    dump(setup, dict(name=mod, isModule=True, plugins=[], dynlibs=[], options={},
                     importArts={m: [[str(path.resolve())], []] for m, path in arts.items()}))
    args = [lean, "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
            "-R", tmp, "-o", tmp / (mod + ".olean"), "--setup=" + str(setup)]
    if native:
        args.append("--load-dynlib=" + str(LIB))
    args.append(src)
    begin, cpu = time.monotonic(), usage()
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=lean_path())
    log = tmp / (mod + ".log")
    with log.open("wb") as f:
        p = sp.run(args, cwd=tmp, env=env, stdout=f, stderr=sp.STDOUT)
    stats = dict(cpu=round(usage() - cpu, 4), wall=round(time.monotonic() - begin, 4))
    need(p.returncode == 0, "Lean failed on " + mod + "\n" + log.read_text(errors="replace")[:1100])
    return log.read_text(), stats
