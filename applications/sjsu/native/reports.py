"""Read large Lean reports one line at a time and verify every dependency name."""
from __future__ import annotations

import re

import render
from engine import PURE, need

PREFIX = re.compile(r"_private\.SJSUNative\.S([FB])([0-9]{1,11})To")
MAX_LINE = 8192


def position(name, shape, part):
    """Match the entire generated name, including both endpoints and the private suffix."""
    match = PREFIX.match(name)
    if not match:
        raise ValueError("unexpected assumption " + name[:128])
    side, text = match.groups()
    start = int(text)
    k, offset = divmod(start, shape.unit)
    if offset or not part.left <= k < part.right or (part.side and side != part.side):
        raise ValueError("out-of-range assumption " + name[:128])
    if render.root_of(render.label(side, start, start+shape.unit)) != name:
        raise ValueError("incorrect assumption name " + name[:128])
    base = part.right-part.left if not part.side and side == "B" else 0
    return base + k-part.left


def read_line(stream):
    line = stream.readline(MAX_LINE + 1)
    need(0 < len(line) <= MAX_LINE, "truncated or overlong Lean report")
    return line.strip()


def joined_report(log, tag, claims, shape, part):
    """A bit for each expected leaf. The print order within a claim is immaterial."""
    need(shape.length > 1 and (not part.side or not part.leaf), "expected a long-plan join")
    total = (part.right - part.left) * (1 if part.side else 2)
    need(total > 0 and log.stat().st_size >= total*len(claims), "incomplete assumption list")
    with log.open(encoding="utf-8") as stream:
        for claim in claims:
            prefix = f"'{tag}.{claim}' depends on axioms: ["
            first = read_line(stream)
            need(first.startswith(prefix), "missing or misordered report " + tag + "." + claim)
            row = first[len(prefix):].strip()
            seen = bytearray((total+7)//8)
            standard = set()
            count = 0
            while True:
                need(row and row[-1] in ",]", "malformed axiom report " + tag)
                for word in row[:-1].split(","):
                    name = word.strip()
                    if name in PURE:
                        need(name not in standard, "duplicate standard axiom")
                        standard.add(name)
                    else:
                        slot, bit = divmod(position(name, shape, part), 8)
                        if seen[slot] & (1 << bit):
                            raise ValueError("duplicate compiler assumption " + name)
                        seen[slot] |= 1 << bit
                        count += 1
                if row.endswith("]"):
                    break
                row = read_line(stream)
            need(count == total and standard == PURE, "missing assumption in " + tag + "." + claim)
        need(stream.read(1) == "", "unexpected text after axiom reports")


def check(log, tag, claims, shape, part):
    if shape.length > 1 and (not part.side or not part.leaf):
        joined_report(log, tag, claims, shape, part)
    else:
        render.check(log.read_text(encoding="utf-8"), tag, shape.leaves(part), claims)
