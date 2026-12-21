#!/usr/bin/env python3
"""Compare three proof routes on the first two blocks under the one-billion-year rules."""
from __future__ import annotations

import argparse
from pathlib import Path
import statistics
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import blocks
import jobs
import plan
import render
import symmetric
from engine import Engine, get, need, put, sha

DESIGN = 1000
KINDS = ("rust", "c", "direct")
DIRECTORIES = {"rust": "1000-symmetric", "c": "1000-c", "direct": "1000-direct"}
SLOTS = {"rust": (0, 1), "c": (1, 0), "direct": (0, 1)}


def shape(kind):
    method = "direct" if kind == "direct" else "c"
    return plan.Shape(DESIGN, 1, method=method, symmetric=True)


def setup(home, engine, kind):
    spec = shape(kind)
    out = home / DIRECTORIES[kind]
    if out.exists():
        p = plan.Plan(out, audit=True)
    else:
        with tempfile.TemporaryDirectory() as temp:
            tables = {s: Path(temp) / s for s in "FB"}
            for side, file in tables.items():
                file.write_bytes(blocks.table(DESIGN, side))
            p = plan.prepare(out, engine, spec, tables)
    need(p.shape == spec and p.engine.key == engine.key, "incompatible timing plan")
    need({s: sha(out / (s+".bin")) for s in "FB"} == blocks.expected(DESIGN), "different inputs")
    return p


def check_engines(c, rust):
    need(c.proposer == "c-gmp" and rust.proposer == "c-gmp-rust", "wrong generator selection")
    for field in ("toolchain", "kam", "modules", "source"):
        need(c.data[field] == rust.data[field], "Lean inputs differ")
    for f, h in c.data["driver"].items():
        need(rust.data["driver"][f] == h, "different shared driver source")
    need(sha(c.lib) == sha(rust.lib), "different Lean shared library")


def measure(pairs):
    common = {}
    base = pairs["c"]
    check_engines(base.engine, pairs["rust"].engine)
    out = dict(settings=DESIGN, steps=plan.BLOCK, years_each_way=2500,
               table=blocks.expected(DESIGN), library=sha(base.engine.lib))
    for k in KINDS:
        p = pairs[k]
        need(p.shape == shape(k), "wrong design")
        for field in ("inputs", "driver", "project"):
            need(p.spec[field] == base.spec[field], "changed proof input")
        need(k != "direct" or p.engine.key == base.engine.key, "wrong direct engine")
        audit = jobs.status(p.home, audit=True)
        need(audit["compiled_decisions"] == 2 and audit["years_each_way"] == 2500, "missing proof")
        leaves, reports = [], {}
        for stage, slot, part in jobs.records(p.shape):
            directory = p.folder(part)
            info = get(directory / "record.json")
            tag = info["name"]
            reports[tag] = sha(directory / "report.log")
            code = (directory / "Proof.lean").read_text(encoding="utf-8")
            if not stage:
                need(info["method"] == p.shape.method, "unexpected computation method")
                literal = code.split("namespace "+tag+"\n")[1].split("private ")[0]
                claim = code.split("theorem valid : ")[1].split(" :=")[0]
                need(common.setdefault(tag, (literal, claim)) == (literal, claim),
                     "different segment or endpoints")
                leaves.append(dict(name=tag, cpu=info["cpu"], lean=info["compiler"]["cpu"],
                                   generator=info["generator"]["cpu"], witness=info["witness"],
                                   source=info["files"]["Proof.lean"]))
            else:
                need(common.setdefault(tag, code) == code, "different final statement")
                join, root = info["cpu"], info["files"]["Proof.lean"]
        out[k] = dict(leaves=leaves, reports=reports, join_cpu=join, root=root,
                      order=["FB"[i] for i in SLOTS[k]])
    check(out)
    return out


def digest(v):
    need(isinstance(v, str) and len(v) == 64 and all(x in "0123456789abcdef" for x in v), "digest")


def check(d):
    need(set(d) == {*KINDS, "settings", "steps", "years_each_way", "table", "library"},
         "missing or extra trial")
    need((d["settings"], d["steps"], d["years_each_way"]) == (1000, 10000, 2500),
         "wrong duration or settings")
    need(d["table"] == blocks.expected(DESIGN), "different input")
    digest(d["library"])
    spec = shape("c")
    names = [spec.tag(part) for _, _, part in jobs.records(spec)]
    ref = d["c"]
    need([v["name"] for v in ref["leaves"]] == names[:2], "incomplete reference pair")
    for k in KINDS:
        item = d[k]
        need(item["order"] == ["FB"[i] for i in SLOTS[k]], "unexpected timing order")
        need([a["name"] for a in item["leaves"]] == names[:2], "different selection")
        need(item["reports"] == ref["reports"] and set(item["reports"]) == set(names),
             "different assumption reports")
        cost = item["join_cpu"]
        need(item["root"] == ref["root"] and type(cost) in (float, int) and 0 < cost < float("inf"),
             "different root or invalid join cost")
        for v in [item["root"], *item["reports"].values()]:
            digest(v)
        for i, leaf in enumerate(item["leaves"]):
            blocks.check_cost(leaf, "direct" if k == "direct" else "c")
            digest(leaf["source"])
            if k == "direct":
                need(leaf["witness"] is None, "direct method used external hints")
            else:
                digest(leaf["witness"])
                other = ref["leaves"][i]
                need(leaf["source"] == other["source"] and leaf["witness"] == other["witness"],
                     "different Lean evaluation or coefficient file")


def calibration():
    data = get(HERE / "billion.json")
    check(data)
    return data


def summaries(d):
    check(d)
    out = {}
    for kind in KINDS:
        r = d[kind]
        means = {k: statistics.mean(a[k] for a in r["leaves"]) for k in ("cpu", "lean", "generator")}
        out[kind] = dict(**means, join=r["join_cpu"], hours=means["cpu"]*800000/3600)
    return out


def show(d):
    r = summaries(d)
    print("Billion-year settings. First 2,500 years each way, same symmetric tests.")
    for name in reversed(KINDS):
        row = r[name]
        print(f"{name}: {row['cpu']:.3f} CPU s/block including {row['generator']:.3f} for proposals. "
              f"Join {row['join']:.3f} s extra. Block projection {row['hours']:,.1f} CPU h.")
    print(f"Rust vs C generation saving {1-r['rust']['generator']/r['c']['generator']:.2%}. "
          f"Whole-block saving {1-r['rust']['cpu']/r['c']['cpu']:.2%}.")
    print(f"Rust vs direct whole-block saving {1-r['rust']['cpu']/r['direct']['cpu']:.2%}.")
    # Same Lean proof source and byte stream. Separate changes in compiler time
    # from changes in generation time on a shared machine.
    common = (r["rust"]["lean"] + r["c"]["lean"])/2
    delta = r["c"]["generator"] - r["rust"]["generator"]
    print(f"Holding Lean at the pooled mean {common:.3f} CPU s/block, "
          f"the generation change alone saves {delta/(common+r['c']['generator']):.2%}, "
          f"or {delta*800000/3600:,.1f} projected CPU h.")


def main():
    q = argparse.ArgumentParser(description=__doc__)
    q.add_argument("--out", type=Path)
    q.add_argument("--c-engine", type=Path)
    q.add_argument("--rust-engine", type=Path)
    args = q.parse_args()
    if not any(vars(args).values()):
        return show(calibration())
    need(all(vars(args).values()), "provide both engines and a scratch directory")
    c, rust = Engine(args.c_engine, audit=True), Engine(args.rust_engine, audit=True)
    check_engines(c, rust)
    home = args.out.resolve()
    need(not any(home.is_relative_to(p) for p in (c.kam, c.home, rust.home)), "use scratch storage")
    home.mkdir(exist_ok=True, parents=True)
    pairs = {k: setup(home, rust if k == "rust" else c, k) for k in KINDS}
    for k, p in pairs.items():
        for slot in SLOTS[k]:
            print("Checking", k, "FB"[slot], flush=True)
            jobs.run(p, 0, slot)
        jobs.run(p, 1, 0)
    data = measure(pairs)
    put(home / "billion.json", data)
    show(data)


if __name__ == "__main__":
    main()
