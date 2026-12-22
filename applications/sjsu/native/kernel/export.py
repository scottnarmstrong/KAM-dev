#!/usr/bin/env python3
"""Export a complete SJSU proof or one joined subtree for a standalone Lean kernel replay."""
from __future__ import annotations

import argparse
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import capture
import private
import verify
from engine import need, put, sha
from plan import Plan


def walk(shape, part):
    for child in shape.children(part):
        yield from walk(shape, child)
    yield part


def stage_objects(plan, part, path, *, copy=False):
    pkg = path / "SJSUNative"
    pkg.mkdir()
    for entry in (plan.engine.home / "SJSUNative").glob("DirectPath.*"):
        if entry.name.endswith((".olean", ".olean.server", ".olean.private", ".ir")):
            (pkg / entry.name).symlink_to(entry.resolve())
    count = 0
    for p in walk(plan.shape, part):
        rec = capture.check(plan, p)
        tag = rec["name"].split(".")
        need(len(tag) == 2 and tag[0] == "SJSUNative", "unknown module")
        folder = plan.folder(p)
        for suffix in ("", ".server"):
            ending = ".olean" + suffix
            src = (folder / ("proof" + ending)).resolve()
            dst = pkg / (tag[1] + ending)
            if copy:
                shutil.copyfile(src, dst)
            else:
                dst.symlink_to(src)
        private.restore(plan, p, rec, pkg / (tag[1] + ".olean.private"))
        count += 1
    return count


def environment(engine, objects):
    env = dict(engine.env, LEAN_SYSROOT=str(engine.lean.parent.parent))
    env["LEAN_PATH"] = os.pathsep.join([str(objects), env["LEAN_PATH"]])
    return env


def dump(engine, objects, tag, claims, target):
    binary = engine.lean.parent / "leanexport"
    env = environment(engine, objects)
    log = objects / "export.log"
    with log.open("wb") as err, target.open("xb") as file:
        with subprocess.Popen([binary, tag, "--", *claims], cwd=objects, env=env,
                              stdout=subprocess.PIPE, stderr=err) as proc:
            try:
                with gzip.GzipFile(filename="", fileobj=file, mode="wb",
                                   mtime=0, compresslevel=4) as gz:
                    shutil.copyfileobj(proc.stdout, gz, 1024 * 1024)
                status = proc.wait()
            except BaseException:
                if proc.poll() is None:
                    proc.terminate()
                raise
    need(status == 0 and log.stat().st_size == 0, "leanexport failed " +
         log.read_text(encoding="utf-8", errors="replace")[:800])
    return sha(binary)


def make(home, dest, stage=None, slot=None, first_only=False):
    plan = Plan(home, audit=True)
    shape = plan.shape
    need((stage is None) == (slot is None), "supply both --stage and --id")
    root = shape.part(shape.depth + 1, 0) if stage is None else shape.part(stage, slot)
    need(not root.side or not root.leaf, "choose a join or the final theorem")
    dest = dest.resolve()
    need(not dest.exists(), "choose a fresh export directory")
    for base in (plan.engine.kam, plan.engine.home, plan.home, Path(__file__).resolve().parents[1]):
        need(not dest.is_relative_to(base.resolve()), "keep exports separate from sources and jobs")
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=dest.parent, prefix=".export-") as tmp:
        base = Path(tmp)
        bundle = base / "bundle"
        bundle.mkdir()
        entries = stage_objects(plan, root, base)
        rec = capture.check(plan, root)
        tag, _, claims = plan.proof(root, rec["method"])
        labels = [tag + "." + claim for claim in (claims[:1] if first_only else claims)]
        for name in ("Proof.lean", "report.log"):
            shutil.copyfile(plan.folder(root) / name, bundle / name)
        expected = verify.dependencies((bundle / "report.log").read_text(encoding="utf-8"),
                                       tag, claims)
        decisions = (root.right - root.left) * (1 if root.side else 2)
        need(len(expected) == len(verify.STANDARD) + decisions, "decision count")
        artifact = bundle / "proof.ndjson.gz"
        binary = dump(plan.engine, base, tag, labels, artifact)
        with gzip.open(artifact, "rb") as stream:
            result = verify.inspect(stream, labels, expected)
        need(Plan(home, audit=True).key == plan.key, "changed plan")
        for p in walk(shape, root):
            capture.check(plan, p)
        need(capture.check(plan, root) == rec, "changed root")
        receipt = dict(module=tag, reports=claims, claims=labels, plan=plan.key, jobs=entries,
                       shape=vars(shape), root=vars(root), compiled_decisions=decisions,
                       leanexport_sha256=binary, export=result,
                       files={name: sha(bundle / name) for name in verify.FILES})
        verify.match_jobs(receipt, expected)
        put(bundle / "receipt.json", receipt)
        key = sha(bundle / "receipt.json")
        bundle.rename(dest)
        return dict(module=tag, claims=labels, compiled_decisions=decisions,
                    compressed_bytes=(dest / artifact.name).stat().st_size, receipt=key)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="plan directory")
    parser.add_argument("--dest", type=Path, required=True, help="new directory for the export")
    parser.add_argument("--stage", type=int, help="optional join stage")
    parser.add_argument("--id", type=int, help="join slot in that stage")
    parser.add_argument("--first-only", action="store_true", help="export just the first claim")
    args = parser.parse_args()
    result = make(args.out, args.dest, args.stage, args.id, args.first_only)
    print(json.dumps(result, sort_keys=True))
