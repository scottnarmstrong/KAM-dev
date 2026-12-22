"""Preserve private Lean objects with an exact, regenerable gap for a large proposal."""
from __future__ import annotations

import gzip
import hashlib
import mmap
from pathlib import Path
import tempfile

from compare import propose
from engine import get, need, put, sha

CONTENT = ("proof.olean.server", "private.gz", "private.json")
CHUNK = 1024 * 1024


def transfer(src, dest, length, digest):
    remaining = length
    while remaining:
        data = src.read(min(CHUNK, remaining))
        need(data, "short input during private object transfer")
        digest.update(data)
        if dest is not None:
            dest.write(data)
        remaining -= len(data)


def locate(path, hint):
    """Treat the entire .olean.private as bytes. Never infer offsets from a Lean data layout."""
    with hint.open("rb") as f:
        start = f.read(1024)
    need(start, "empty proposal")
    with path.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
        offset = data.find(start)
        need(offset >= 0, "proposal not found in private object")
    return offset


def store(src, hint, folder):
    """Check all bytes of the proposed gap. An earlier spurious prefix match fails closed."""
    original = sha(src)
    total = src.stat().st_size
    prefix = locate(src, hint) if hint else 0
    size = hint.stat().st_size if hint else 0
    tail = total - prefix - size
    need(tail >= 0, "proposal does not fit the object")
    hole = hashlib.sha256()
    with src.open("rb") as source, (folder / "private.gz").open("wb") as target:
        with gzip.GzipFile(filename="", fileobj=target, mode="wb", mtime=0, compresslevel=3) as z:
            transfer(source, z, prefix, hashlib.sha256())
            transfer(source, None, size, hole)
            transfer(source, z, tail, hashlib.sha256())
            need(not source.read(1), "changed private object size")
    proposal = sha(hint) if hint else None
    need(not size or hole.hexdigest() == proposal, "different literal in private object")
    put(folder / "private.json", dict(original=original, bytes=total, offset=prefix,
                                      removed=size, proposal=proposal))


def check(folder, rec):
    meta = get(folder / "private.json")
    start, size, total = (meta[k] for k in ("offset", "removed", "bytes"))
    need(all(type(v) is int and v >= 0 for v in (start, size, total)) and start + size <= total,
         "invalid private object extent")
    need(isinstance(meta["original"], str) and len(meta["original"]) == 64, "private object digest")
    need((size > 0) == (rec["method"] == "c") and rec["witness"] == meta["proposal"],
         "different proposal digest or method")
    return meta


def insert(folder, hint, dest, meta):
    """Only hand the exact original bytes to Lean. Never load a partially restored object."""
    if meta["removed"]:
        need(hint.stat().st_size == meta["removed"] and sha(hint) == meta["proposal"],
             "proposal regeneration failed")
    h = hashlib.sha256()
    with gzip.open(folder / "private.gz", "rb") as body, dest.open("xb") as target:
        transfer(body, target, meta["offset"], h)
        if meta["removed"]:
            with hint.open("rb") as middle:
                transfer(middle, target, meta["removed"], h)
        transfer(body, target, meta["bytes"] - meta["offset"] - meta["removed"], h)
        need(not body.read(1), "excess private object data")
    need(h.hexdigest() == meta["original"] == sha(dest), "private object did not reproduce")


def restore(plan, p, rec, dest):
    folder = plan.folder(p)
    meta = check(folder, rec)
    with tempfile.TemporaryDirectory() as temp:
        if meta["removed"]:
            s = plan.shape
            propose(plan.engine, Path(temp), plan.row(p.side, p.left), s.unit, s.length)
        insert(folder, Path(temp) / "proposal.txt", dest, meta)
    return meta["bytes"]
