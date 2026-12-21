"""Prepare fixed, indexable checkpoint tables and a deterministic proof tree."""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
from pathlib import Path
import tempfile

import million
import render
import refined
from engine import Engine, HERE, IMPORT, get, need, put, sha, stamp

WIDTHS = (24,) * 12 + (16,) * 144
ROW = sum(WIDTHS)
BLOCK = 10000
VERSION = 1
SIDES = "FB"


def digest(data):
    return hashlib.sha256(data).digest()


def pack(xs):
    need(len(xs) == len(WIDTHS) and all(type(x) is int for x in xs), "expected 156 integers")
    return b"".join(x.to_bytes(w, "little", signed=True) for x, w in zip(xs, WIDTHS))


def unpack(row):
    need(len(row) == ROW, "truncated checkpoint")
    i = 0
    values = []
    for w in WIDTHS:
        values.append(int.from_bytes(row[i:i+w], "little", signed=True))
        i += w
    return values


def directory_hashes():
    paths = sorted(HERE.glob("*.py")) + sorted((HERE / "SJSUNative").rglob("*.lean"))
    paths.append(HERE / "worker.sh")
    return {str(p.relative_to(HERE)): sha(p) for p in paths}


def project_digest(engine):
    """Pin the project imports, including the mathematical modules used only at assembly."""
    inputs = {}
    paths = [engine.home, *(Path(p) for p in engine.data["toolchain"]["paths"])]
    for lib, src in [("SJSUFull", engine.app), ("KAM", engine.kam)]:
        found = [p for p in paths if (p / lib).is_dir() or (p / (lib + ".olean")).exists()]
        expected = src / ".lake/build/lib/lean"
        need(found and all(p.resolve() == expected.resolve() for p in found), "shadowed " + lib)
    for name in ("lean-toolchain", "lakefile.lean", "lake-manifest.json"):
        inputs[name] = sha(engine.app / name)

    def visit(name):
        if name in inputs:
            return
        src = engine.kam if name.startswith("KAM.") else engine.app
        base = Path(*name.split("."))
        f = src / base.with_suffix(".lean")
        obj = src / ".lake/build/lib/lean" / base
        files = {".lean": sha(f), ".olean": sha(obj.with_suffix(".olean"))}
        for ext in (".olean.private", ".olean.server", ".ir"):
            if obj.with_suffix(ext).exists():
                files[ext] = sha(obj.with_suffix(ext))
        inputs[name] = files
        for dep in IMPORT.findall(f.read_text(encoding="utf-8")):
            if dep.startswith(("KAM.", "SJSUFull.")):
                visit(dep)
            else:
                need(dep.split(".")[0] in ("Mathlib", "Std"), "unrecognized dependency " + dep)

    visit("SJSUFull")
    for root in ("SJSUFull.Feed.Window", "SJSUFull.Schedule.Confinement"):
        need(root in inputs, "missing proof dependency " + root)
    return stamp(inputs)


def copy_rows(path, folder, side, count):
    """Streaming copy with one digest per row for constant-cost indexed reads."""
    output = folder / (side + ".bin")
    index = folder / (side + ".idx")
    data = hashlib.sha256()
    hashes = hashlib.sha256()
    with path.open("rb") as src, output.open("xb") as dst, index.open("xb") as idx:
        for i in range(count):
            row = src.read(ROW)
            need(len(row) == ROW, f"{side} missing checkpoint {i}")
            mark = digest(row)
            data.update(row)
            hashes.update(mark)
            dst.write(row)
            idx.write(mark)
        need(src.read(1) == b"", "excess data for " + side)
    return {output.name: data.hexdigest(), index.name: hashes.hexdigest()}


@dataclass(frozen=True)
class Span:
    side: str
    left: int
    right: int
    level: int

    @property
    def leaf(self):
        return self.right == self.left + 1


@dataclass(frozen=True)
class Shape:
    length: int
    count: int
    unit: int = BLOCK
    fan: int = 16
    method: str = "direct"
    symmetric: bool = False
    reserve: bool = False
    batched: bool = False
    refined: bool = False

    def __post_init__(self):
        for x in [self.length, self.unit, self.count, self.fan]:
            need(type(x) is int, "expected integer proof dimensions")
        need(self.length in (1, *render.SETTINGS), "choose 1, 10, 100, 1000 or 10000 million years")
        need(0 < self.unit <= BLOCK and BLOCK % self.unit == 0,
             "piece size must divide 10000 quarter-year intervals")
        need(1 <= self.count and self.ticks <= self.length * 4000000,
             "duration must fit the selected theorem")
        need(2 <= self.fan <= 64, "proof tree fanout must be between 2 and 64")
        need(self.method in ("direct", "c", "auto", "alternate"), "proposal method")
        need(type(self.symmetric) is bool, "expected a Boolean arithmetic selection")
        need(type(self.batched) is bool and not (self.symmetric and self.batched),
             "select one arithmetic implementation")
        need(type(self.reserve) is bool and (not self.reserve or self.length == 1000),
             "second inverse limit available for the billion-year design only")
        need(type(self.refined) is bool, "expected a Boolean refined setting")
        if self.refined:
            need(self.length == 10000 and self.method == "c" and not self.batched
                 and not self.symmetric, "use --refined with --million-years 10000 --method c")
        if self.length == 1:
            need(not (self.symmetric or self.batched), "the fixed schedule uses its own tests")
            need(self.unit == BLOCK and self.method == "direct", "use the embedded million-year plan")

    @property
    def ticks(self):
        return self.unit * self.count

    @property
    def depth(self):
        level = 0
        while self.fan**level < self.count:
            level += 1
        return level

    @property
    def jobs(self):
        return [2*((self.count - 1)//self.fan**i + 1) for i in range(self.depth+1)] + [1]

    def part(self, level, slot):
        need(0 <= level <= self.depth+1 and 0 <= slot < self.jobs[level], "no such job")
        if level == self.depth + 1:
            return Span("", 0, self.count, level)
        width = self.fan**level
        lo = slot//2 * width
        hi = min(self.count, lo+width)
        # A partial final group can consist of just one child. Use that result directly.
        while level and hi-lo <= self.fan**(level-1):
            level -= 1
        return Span(SIDES[slot % 2], lo, hi, level)

    def children(self, p):
        if not p.side:
            return [self.part(self.depth, i) for i in (0, 1)]
        if p.leaf:
            return []
        width = self.fan**(p.level-1)
        return [self.part(p.level-1, 2*(j//width)+SIDES.index(p.side))
                for j in range(p.left, p.right, width)]

    def tag(self, p):
        if not p.side:
            if self.length == 1:
                return f"SJSUNative.Through{2500*self.count}"
            return f"SJSUNative.Bound{self.length}At{self.ticks}"
        if self.length == 1:
            return million.name(p.side, p.left, p.right)
        return render.label(p.side, p.left*self.unit, p.right*self.unit)

    def leaves(self, p):
        return [self.tag(Span(side, k, k+1, 0))
                for side in p.side or SIDES for k in range(p.left, p.right)]

    def options(self, p):
        if not p.side or not p.leaf:
            return ("join",)
        if self.method == "alternate":
            return (("direct", "c")[(p.left+SIDES.index(p.side)) % 2],)
        return ("c", "direct") if self.method == "auto" else (self.method,)


def prepare(home, engine, shape, tables):
    root = home.resolve()
    if shape.refined:
        engine = refined.attach(engine, audit=True)
    need(not root.exists(), "choose a fresh plan directory")
    need(not root.is_relative_to(engine.kam) and not root.is_relative_to(engine.home),
         "keep worker files outside checkout and engine")
    need(set(tables) == (set() if shape.length == 1 else set(SIDES)), "expected both tables")
    need(shape.method == "direct" or engine.emit, "build with --with-c for this proposal method")
    root.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=root.parent, prefix=".preparing-") as tmp:
        base = Path(tmp) / "pending"
        base.mkdir()
        inputs = {}
        for side, path in tables.items():
            inputs.update(copy_rows(path, base, side, shape.count+1))
        spec = dict(version=VERSION, shape=vars(shape), engine=str(engine.home),
                    key=engine.key, inputs=inputs, driver=directory_hashes(),
                    project=project_digest(engine))
        put(base / "plan.json", spec)
        (base / "id").write_text(stamp(spec) + "\n")
        base.rename(root)
    return Plan(root)


class Plan:
    def __init__(self, path, *, audit=False):
        self.home = path.resolve()
        s = self.spec = get(self.home / "plan.json")
        self.key = stamp(s)
        need(self.key == (self.home / "id").read_text().strip(), "plan digest changed")
        need(s["version"] == VERSION and s["driver"] == directory_hashes(), "changed driver")
        self.shape = Shape(**s["shape"])
        self.engine = Engine(Path(s["engine"]), audit=audit)
        if self.shape.refined:
            self.engine = refined.attach(self.engine, audit=audit)
        need(s["key"] == self.engine.key, "engine identity changed")
        if audit:
            need(project_digest(self.engine) == s["project"], "project imports changed")
            for name, value in s["inputs"].items():
                need(sha(self.home / name) == value, "input changed " + name)

    def row(self, side, index):
        need(side in ("F", "B") and 0 <= index <= self.shape.count, "bad checkpoint index")
        with (self.home / (side + ".bin")).open("rb") as src:
            src.seek(ROW * index)
            row = src.read(ROW)
        with (self.home / (side + ".idx")).open("rb") as src:
            src.seek(32 * index)
            need(src.read(32) == digest(row), f"damaged checkpoint {side} {index}")
        return unpack(row)

    def folder(self, p):
        return self.home / "proofs" / str(p.left//256) / self.shape.tag(p)

    def original(self):
        """Identity of the plan with the original limit and otherwise identical inputs."""
        need(self.shape.reserve, "only the reserve plan can receive earlier proofs")
        return stamp(dict(self.spec, shape=dict(self.spec["shape"], reserve=False)))

    def proof(self, p, method, *, carried_from=None):
        s = self.shape
        if carried_from is not None:
            need(p.side and p.leaf and carried_from == self.original(),
                 "only matching original leaves can be reused")
        need(method in s.options(p), "wrong proposal method")
        if not p.side:
            if s.length == 1:
                return million.conclusions(s.count)
            return render.conclusions(s.length, s.ticks, reserve=s.reserve, refined=s.refined)
        cuts = [d.left for d in s.children(p)] + [p.right]
        if s.length == 1:
            data = million.block(p.side, p.left) if p.leaf else million.join(p.side, cuts)
        else:
            x, y = [self.row(p.side, i) for i in [p.left, p.right]]
            if p.leaf:
                data = render.leaf(s.length, p.side, s.unit*p.left, s.unit*p.right,
                                   x, y, method, symmetric=s.symmetric,
                                   reserve=s.reserve and carried_from is None, batched=s.batched,
                                   refined=s.refined)
            else:
                data = render.node(s.length, p.side, [s.unit*i for i in cuts], x, y,
                                   reserve=s.reserve, refined=s.refined)
        return *data, ["valid"]
