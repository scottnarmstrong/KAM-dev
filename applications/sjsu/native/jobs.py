"""Check jobs in local scratch. Publish only verified public Lean interfaces and records."""
from __future__ import annotations

import errno
import math
from pathlib import Path
import shutil
import tempfile

import reports
from compare import propose
from engine import get, need, put, sha
from plan import Plan


def source_file(root, tag):
    return root / Path(*tag.split(".")).with_suffix(".lean")


def check_code(path, code):
    need(path.read_bytes() == code.encode("utf-8"), "source mismatch " + str(path))


def versions(folder):
    return {f: sha(folder / f) for f in ("Proof.lean", "proof.olean", "report.log")}


def dependencies(plan, p):
    return {plan.shape.tag(d): sha(plan.folder(d) / "record.json")
            for d in plan.shape.children(p)}


def verify(plan, p, *, regenerate=False):
    """Check a record against the proposed endpoints and its immediate dependencies."""
    folder = plan.folder(p)
    info = get(folder / "record.json")
    tag, code, claims = plan.proof(p, info["method"], carried_from=info.get("carried_from"))
    need(tag == plan.shape.tag(p) == info["name"] and info["plan"] == plan.key,
         "different job " + tag)
    check_code(folder / "Proof.lean", code)
    need(info["files"] == versions(folder), "altered proof " + tag)
    need(info["dependencies"] == dependencies(plan, p), "different inputs " + tag)
    need(all(math.isfinite(x) and x >= 0 for x in (info["cpu"], info["wall"])), "bad timing")
    for label in ("cpu", "wall"):
        val = [info[k][label] for k in ("compiler", "generator")]
        need(all(math.isfinite(x) and x >= 0 for x in val) and sum(val) == info[label],
             "inconsistent timing " + tag)
    reports.check(folder / "report.log", tag, claims, plan.shape, p)
    if info["method"] == "c":
        need(len(info["witness"]) == 64, "missing proposal digest")
        if regenerate:
            with tempfile.TemporaryDirectory() as tmp:
                propose(plan.engine, Path(tmp), plan.row(p.side, p.left),
                        plan.shape.unit, plan.shape.length)
                need(sha(Path(tmp) / "proposal.txt") == info["witness"], "proposal changed " + tag)
    else:
        need(info["witness"] is None, "unexpected proposal")
    return info


def build_one(plan, p, method):
    """Work on node-local storage. Check all conclusions and publish a complete directory."""
    folder = plan.folder(p)
    tag, code, claims = plan.proof(p, method)
    need(plan.shape.tag(p) == tag, "different requested proof")
    deps = dependencies(plan, p)
    arts = {}
    for d in plan.shape.children(p):
        child = verify(plan, d)
        arts[child["name"]] = plan.folder(d) / "proof.olean"
    with tempfile.TemporaryDirectory(prefix="sjsu-") as tmp:
        work = Path(tmp)
        src = source_file(work, tag)
        src.parent.mkdir()
        src.write_text(code, encoding="utf-8")
        gen = {"cpu": 0, "wall": 0}
        digest = None
        if method == "c":
            _, gen = propose(plan.engine, work, plan.row(p.side, p.left),
                             plan.shape.unit, plan.shape.length)
            digest = sha(work / "proposal.txt")
        log, cost = plan.engine.compile_log(work, tag, arts, method != "join")
        reports.check(log, tag, claims, plan.shape, p)
        need(deps == dependencies(plan, p), "children changed during build " + tag)
        check_code(src, code)
        need(method != "c" or digest == sha(work / "proposal.txt"), "changed proposal")
        folder.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=folder.parent, prefix=".publishing-") as temp:
            stage = Path(temp) / "complete"
            stage.mkdir()
            shutil.copyfile(src, stage / "Proof.lean")
            shutil.copyfile(work / (tag + ".olean"), stage / "proof.olean")
            shutil.copyfile(work / (tag + ".log"), stage / "report.log")
            put(stage / "record.json", dict(
                name=tag, plan=plan.key, files=versions(stage), dependencies=deps,
                method=method, witness=digest, compiler=cost, generator=gen,
                cpu=cost["cpu"]+gen["cpu"], wall=cost["wall"]+gen["wall"]))
            try:
                stage.rename(folder)
            except OSError as exc:
                # A concurrent retry may have published the same result. Always recheck it.
                if exc.errno not in (errno.ENOTEMPTY, errno.EEXIST):
                    raise
    return verify(plan, p)


def run(plan, level, slot):
    p = plan.shape.part(level, slot)
    if plan.folder(p).exists() or p.level < level:
        return verify(plan, p)
    allowed = plan.shape.options(p)
    try:
        return build_one(plan, p, allowed[0])
    except ValueError as exc:
        if allowed != ("c", "direct") or plan.folder(p).exists():
            raise
        print("C proposal failed. Trying the same endpoints with Lean.", str(exc)[:280], flush=True)
        return build_one(plan, p, "direct")


def retain(source, target, first, stop):
    """Reuse complete original block proofs in a second plan, rebuilding every join."""
    need(target.original() == source.key, "expected identical original plan and tables")
    need(0 <= first < stop <= target.shape.jobs[0], "invalid leaf slot range")
    saved = skipped = missing = 0
    cpu = 0.0
    for slot in range(first, stop):
        p = target.shape.part(0, slot)
        dest = target.folder(p)
        if dest.exists():
            verify(target, p)
            skipped += 1
            continue
        old = source.folder(p)
        if not old.exists():
            missing += 1
            continue
        data = verify(source, p)
        need(data.get("carried_from") is None, "expected an original block")
        dest.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=dest.parent, prefix=".reuse-") as work:
            stage = Path(work) / "complete"
            stage.mkdir()
            for name in ("proof.olean", "Proof.lean", "report.log"):
                shutil.copyfile(old / name, stage / name)
            need(versions(stage) == data["files"], "original changed during copy")
            put(stage / "record.json", dict(data, carried_from=source.key, plan=target.key))
            stage.rename(dest)
        verify(target, p)
        saved += 1
        cpu += data["cpu"]
    return dict(copied=saved, missing_from_original=missing, existing=skipped,
                copied_cpu_seconds=round(cpu, 4))


def records(shape):
    for level, count in enumerate(shape.jobs):
        for slot in range(count):
            p = shape.part(level, slot)
            if p.level == level:
                yield level, slot, p


def status(home, *, audit=False, regenerate=False):
    plan = Plan(home, audit=audit)
    shape = plan.shape
    missing, done, cpu = 0, 0, 0.0
    carried, old_cpu = 0, 0.0
    methods = {}
    first = []
    for level, slot, p in records(shape):
        if not (plan.folder(p) / "record.json").is_file():
            missing += 1
            if len(first) < 12:
                first.append([level, slot])
        else:
            done += 1
            if audit:
                rec = verify(plan, p, regenerate=regenerate)
                cpu += rec["cpu"]
                if rec.get("carried_from") is not None:
                    carried += 1
                    old_cpu += rec["cpu"]
                key = rec["method"]
                methods[key] = methods.get(key, 0) + 1
    summary = dict(key=plan.key, present=done, missing=missing, first_missing=first)
    if audit:
        need(not missing, "incomplete proof, first missing jobs " + str(first))
        need(sum(v for k, v in methods.items() if k != "join") == 2*shape.count,
             "wrong number of decisions")
        # A concurrent edit must not change the pinned application, driver or inputs.
        need(Plan(home, audit=True).key == plan.key, "plan changed during audit")
        if shape.reserve:
            summary.update(carried_leaves=carried, carried_cpu_seconds=round(old_cpu, 4))
        summary.update(cpu_seconds=round(cpu, 4), methods=methods, years_each_way=shape.ticks/4,
                       compiled_decisions=shape.count*2, conclusion=shape.tag(shape.part(shape.depth+1, 0)))
    return summary
