"""A single quadratic proof job. Keep only the public module and the replay data."""
from __future__ import annotations

import errno
import math
from dataclasses import asdict
from pathlib import Path
import re
import shutil
import tempfile

import generate
from generate import Span
from inputs import Pin
import jobs
import render
import reports
from engine import PURE, get, need, put, sha
from compare import propose

PRIVATE = re.compile(r"_private\.SJSUNative\.Q(10|100|1000|10{1,4}staged|broad)([FB])([0-9]{1,11})To")
ZERO = {"cpu": 0.0, "wall": 0.0}


def check_report(log, span, unit):
    """Match all names and reject duplicates, missing dependencies and diagnostics."""
    need(type(unit) is int and 0 < unit <= 10000 and span.size % unit == 0, "invalid piece size")
    sides = "FB" if span.side == "both" else span.side
    width = span.size // unit
    count = width * len(sides)
    if count == 1:
        render.check(log.read_text(encoding="utf-8"), span.tag, [span.tag])
        return
    need(log.stat().st_size >= count, "short report")
    with log.open(encoding="utf-8") as stream:
        for claim in generate.CONCLUSIONS if len(sides) == 2 else ["valid"]:
            header = f"'{span.tag}.{claim}' depends on axioms: ["
            text = reports.read_line(stream)
            need(text.startswith(header), "unexpected report heading " + text[:160])
            row = text[len(header):].strip()
            seen, standard, number = bytearray((count+7)//8), set(), 0
            while True:
                need(row and row[-1] in ",]", "truncated assumption list")
                for word in row[:-1].split(","):
                    name = word.strip()
                    if name in PURE:
                        need(name not in standard, "duplicate standard axiom")
                        standard.add(name)
                        continue
                    match = PRIVATE.match(name)
                    need(match, "unexpected assumption " + name[:128])
                    design, side, index = match.groups()
                    i = int(index)
                    pos, offset = divmod(i-span.start, unit)
                    need(design == span.design and side in sides and not offset and 0 <= pos < width,
                         "assumption on another segment")
                    leaf = Span(design, side, i, i+unit)
                    need(name == render.root_of(leaf.tag), "unexpected dependency name")
                    key, bit = divmod(sides.index(side)*width+pos, 8)
                    need(not seen[key] & (1 << bit), "duplicate compiled decision")
                    seen[key] |= 1 << bit
                    number += 1
                if row.endswith("]"):
                    break
                row = reports.read_line(stream)
            need(number == count and standard == PURE, "missing assumption")
        need(stream.read(1) == "", "extra diagnostics")


def sources(folder):
    files = ("Proof.lean", "proof.olean", "report.log")
    return {f: sha(folder / f) for f in files}


def run_leaf(rt, work, span, x, terms, order, retry):
    need(span.side in ("F", "B") and span.size <= 10000, "invalid proof segment")
    need(type(terms) is int and type(order) is int and 0 < terms <= 47 and 0 < order <= 47,
         "invalid lengths")
    need(type(retry) is bool, "retry must be boolean")
    (work / "left").write_bytes(x.chart)
    # Even the ten-million-year quadratic theorem uses the stricter Giga polynomials.
    last, first = propose(rt.engine, work, x.frame(), span.size, 1000, retry)
    second = rt.propose(work, span.size, terms, order)
    import plan
    y = Pin(plan.pack(last), (work / "next").read_bytes())
    witnesses = {f: sha(work / f) for f in ("proposal.txt", "extra")}
    return y, witnesses, first, second


def get_pins(folder, record):
    if record["pins"] is None:
        return None, None
    x, y = [Pin.read(folder / p) for p in ("start.pin", "finish.pin")]
    need(record["pins"] == [x.digest(), y.digest()], "changed endpoint")
    return x, y


def read_record(rt, folder):
    r = get(folder / "record.json")
    s = Span(**r["span"])
    need(folder.name == s.tag and r["engine"] == rt.key, "wrong task or engine")
    need(r["source"] == sources(folder), "recorded files changed")
    x, y = get_pins(folder, r)
    need((x is None) == (s.side == "both"), "missing endpoint")
    check_report(folder / "report.log", s, r["unit"])
    need(r["time"].keys() == {"first", "second", "lean"}, "timing fields")
    for key in ("first", "second", "lean"):
        t = r["time"][key]
        need(t.keys() == ZERO.keys() and all(0 <= z < math.inf for z in t.values()),
             "invalid timing")
        if key == "lean" or r["children"] == []:
            need(t["cpu"] > 0 and t["wall"] > 0, "missing timing")
        else:
            need(t == ZERO, "unexpected generator on a join")
    return s, r, x, y


def read_children(rt, root, parents):
    a, b = [read_record(rt, root / s.tag) for s in parents]
    need([a[0], b[0]] == parents, "missing proof")
    span = generate.union(a[0], b[0])
    unit = a[1]["unit"]
    need(unit == b[1]["unit"], "different sizes of proof pieces")
    if span.side == "both":
        return span, unit, None, None
    need(a[3] == b[2], "different state, frame or chart at the join")
    return span, unit, a[2], b[3]


def deps(root, parents):
    return [{"span": asdict(s), "record": sha(root / s.tag / "record.json")} for s in parents]


def verify(rt, root, span, regenerate=False):
    """Verify one public result and the link to each immediate child."""
    folder = root / span.tag
    s, r, x, y = read_record(rt, folder)
    need(s == span, "wrong segment")
    parents = [Span(**p["span"]) for p in r["children"]]
    need(r["children"] == deps(root, parents), "changed children")
    if parents:
        need(len(parents) == 2 and r["proposals"] is None, "invalid join")
        need((s, r["unit"], x, y) == read_children(rt, root, parents), "join mismatch")
        code = generate.join(*parents, x, y)
    else:
        need(s.side != "both" and s.size == r["unit"], "invalid leaf")
        code = generate.leaf(s, x, y)
        hints = r["proposals"]
        need(set(hints["hash"]) == {"proposal.txt", "extra"} and
             all(re.fullmatch("[0-9a-f]{64}", d) for d in hints["hash"].values()),
             "proposal hashes")
        if regenerate:
            with tempfile.TemporaryDirectory() as tmp:
                final, digests, _, _ = run_leaf(rt, Path(tmp), s, x, **hints["options"])
            need(digests == hints["hash"] and final.digest() == hints["computed"],
                 "different polynomials or endpoint from generator")
    jobs.check_code(folder / "Proof.lean", code)
    return r


def save(rt, root, span, unit, work, parents, x, y, code, proposals, first, second):
    folder, tag = root / span.tag, span.tag
    need(not root.resolve().is_relative_to(rt.engine.kam), "use a result directory outside KAM")
    arts = {s.tag: root / s.tag / "proof.olean" for s in parents}
    dep = deps(root, parents)
    src = jobs.source_file(work, tag)
    src.parent.mkdir()
    src.write_text(code, encoding="utf-8")
    if x is not None:
        (work / "left").write_bytes(x.chart)
        (work / "right").write_bytes(y.chart)
    log, cost = rt.engine.compile_log(work, tag, arts, not parents)
    check_report(log, span, unit)
    jobs.check_code(src, code)
    need(dep == deps(root, parents), "changed children")
    if x is not None:
        need((work / "left").read_bytes() == x.chart and (work / "right").read_bytes() == y.chart,
             "changed chart data")
    if proposals:
        for name, digest in proposals["hash"].items():
            need(sha(work / name) == digest, "changed proposal")
    root.mkdir(exist_ok=True, parents=True)
    with tempfile.TemporaryDirectory(dir=root, prefix=".assembly-") as tmp:
        stage = Path(tmp) / "complete"
        stage.mkdir()
        shutil.copyfile(src, stage / "Proof.lean")
        shutil.copyfile(work / (tag + ".olean"), stage / "proof.olean")
        shutil.copyfile(log, stage / "report.log")
        pins = None
        if x is not None:
            (stage / "start.pin").write_bytes(x.data())
            (stage / "finish.pin").write_bytes(y.data())
            pins = [x.digest(), y.digest()]
        put(stage / "record.json", dict(
            span=asdict(span), unit=unit, engine=rt.key, source=sources(stage), children=dep,
            pins=pins, proposals=proposals, time=dict(first=first, second=second, lean=cost)))
        try:
            stage.rename(folder)
        except OSError as exc:
            if exc.errno not in (errno.ENOTEMPTY, errno.EEXIST):
                raise
    r = verify(rt, root, span)
    need((r["pins"], r["children"], r["proposals"], r["unit"]) ==
         (pins, dep, proposals, unit), "concurrent result differs")
    return r


def leaf(rt, root, span, x, target=None, terms=28, order=13, retry=False):
    """The optional target is a required join. Only Lean decides whether it fits."""
    settings = dict(terms=terms, order=order, retry=retry)
    folder = root / span.tag
    if folder.exists():
        r = verify(rt, root, span)
        u, v = get_pins(folder, r)
        need(not r["children"] and x == u and r["proposals"]["options"] == settings,
             "wrong cached trial")
        need(v == target if target is not None else v.digest() == r["proposals"]["computed"],
             "wrong cached endpoint")
        return r
    with tempfile.TemporaryDirectory(prefix="sjsu-quadratic-") as tmp:
        work = Path(tmp)
        last, hashes, first, second = run_leaf(rt, work, span, x, **settings)
        y = last if target is None else target
        code = generate.leaf(span, x, y)
        hints = dict(hash=hashes, options=settings, computed=last.digest())
        return save(rt, root, span, span.size, work, [], x, y, code, hints, first, second)


def join(rt, root, a, b):
    parents = [a, b]
    span, unit, x, y = read_children(rt, root, parents)
    if (root / span.tag).exists():
        r = verify(rt, root, span)
        need(r["children"] == deps(root, parents), "different join tree")
        return r
    code = generate.join(a, b, x, y)
    with tempfile.TemporaryDirectory(prefix="sjsu-quadratic-") as tmp:
        return save(rt, root, span, unit, Path(tmp), parents, x, y, code, None, ZERO, ZERO)


def audit(rt, root, span, regenerate=False):
    """Walk only the requested proof tree and total the process CPU seconds."""
    cost = {"leaves": 0, "joins": 0, "first": 0., "second": 0., "lean": 0., "join": 0.}

    def visit(s):
        r = verify(rt, root, s, regenerate=regenerate)
        if not r["children"]:
            cost["leaves"] += 1
            for key, t in r["time"].items():
                cost[key] += t["cpu"]
        else:
            cost["joins"] += 1
            cost["join"] += r["time"]["lean"]["cpu"]
            for item in r["children"]:
                visit(Span(**item["span"]))

    visit(span)
    need(cost["leaves"] == cost["joins"]+1, "incomplete tree")
    return cost
