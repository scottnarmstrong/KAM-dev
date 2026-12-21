#!/usr/bin/env python3
"""Check the shape of the final proof at full duration, assuming the two range proofs."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from engine import Engine, PURE, need
import million
import render


def conditional(years):
    """Supply the two paths as explicit hypotheses throughout the final template."""
    ticks = 4_000_000 * years
    if years == 1:
        tag, code, claims = million.conclusions(400)
        parts = [million.name(k, 0, 400) for k in "FB"]
        setup = """variable (hf : Range measured false (input false) 0 400)
variable (hb : Range measured true (input true) 0 400)
include hf hb
"""
    else:
        tag, code, claims = render.conclusions(years, ticks)
        rule = render.SETTINGS[years][0]
        parts = [render.label(k, 0, ticks) for k in "FB"]
        setup = f"""variable {{xf yf xb yb : SJSUTaylor.Tick}}
variable (hf : {rule}.Segment false 0 {ticks} xf yf)
variable (hb : {rule}.Segment true 0 {ticks} xb yb)
include hf hb
"""
    new = tag.replace("SJSUNative.", "ConditionalTemplate.")
    need(new != tag and code.count(tag) == 2, "unexpected final namespace")
    source = code.replace(tag, new)
    for child, label in zip(parts, ["hf", "hb"]):
        name = "import " + child + "\n"
        claim = child + ".valid"
        need(source.count(child) == 2 and name in source and claim in source, child)
        source = source.replace(name, "").replace(claim, label)
    marker = "\ntheorem " + claims[0] + " :"
    need(source.count(marker) == 1, "unexpected first theorem")
    source = source.replace(marker, "\n" + setup + marker)
    intro = "/-! Conditional test of the final template on supplied segments. -/\n"
    source = source[:source.index("/-!")] + intro + source[source.index("public section"):]
    # The template now lives in a section with extra parameters. Pass these to
    # local lemmas explicitly, leaving theorem headers and axiom queries intact.
    refs = r"(?<!theorem )(?<!axioms )(?<!\.)\b(completed|checked|physical)\b"
    source = re.sub(refs, r"(\1 hf hb)", source)
    return new, source, claims


def check(engine, years):
    tag, source, claims = conditional(years)
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        f = work / Path(*tag.split(".")).with_suffix(".lean")
        f.parent.mkdir()
        f.write_text(source, encoding="utf-8")
        log, cost = engine.compile(work, tag, {}, False)
    rows = re.findall(r"'([\w.]+)' depends on axioms: \[([^]]*)\]", log, re.S)
    need([name for name, _ in rows] == [tag + "." + claim for claim in claims],
         "missing conclusion report")
    for name, row in rows:
        names = {q.strip() for q in row.split(",")}
        need(names <= PURE, "unexpected assumption in " + name)
    print(tag, len(rows), "conditional conclusions", cost, flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--engine", type=Path, required=True)
    p.add_argument("--million-years", type=int, choices=[1, *render.SETTINGS])
    opts = p.parse_args()
    tested = Engine(opts.engine, audit=True)
    for length in ([opts.million_years] if opts.million_years else [1, *render.SETTINGS]):
        check(tested, length)
