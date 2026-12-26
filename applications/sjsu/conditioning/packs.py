#!/usr/bin/env python3
"""Finished blocks in a few large files instead of several small ones per block.

native/jobs.py publishes a block as a folder of four files. With a thousand processes that is some
hundred thousand new files and folders an hour, and on a large shared file system the creation of a
folder sometimes never returned; every process of the node then waits for it. So the processes of
a node publish into a copy of the plan in node-local storage (`local`), and one file per node and job in
the shared folder receives the finished blocks, one after the other (`Writer`). Its index has a line
per block: slot, position, size, SHA-256. The order of work needs no file per block either: a node
writes the slots it takes into a file of its own (`Ledger`).

  python3 packs.py unpack --native N --plan PLAN --out FOLDER [--stop S] [--jobs J]

brings the blocks back as folders in FOLDER, best in node-local storage, for the joins and the audit.
Blocks that PLAN holds as folders are copied. Each packed one must match its digest, and every block is then
verified by native/jobs.py, as every record is again in the final audit.
"""
from __future__ import annotations

import argparse
import fcntl
import hashlib
import io
import os
import shutil
import sys
import tarfile
import time
from pathlib import Path

INPUTS = ("plan.json", "id", "F.bin", "F.idx", "B.bin", "B.idx")
FILES = ("Proof.lean", "proof.olean", "record.json", "report.log")
FREE_AFTER = 2400  # seconds until a slot that was taken and not finished is free again


def local(home, folder):
    """A plan folder in node-local storage: the inputs are links, the proofs are its own."""
    folder = Path(folder)
    folder.mkdir(parents=True, exist_ok=True)
    for name in INPUTS:
        if not (folder/name).is_symlink():
            (folder/name).symlink_to(home/name)
    return folder


class Lines:
    """The complete lines of all files in a folder. A second call reads only what is new."""

    def __init__(self, folder, suffix):
        self.folder, self.suffix, self.seen = folder, suffix, {}

    def new(self):
        try:
            with os.scandir(self.folder) as entries:
                files = sorted(e.name for e in entries if e.name.endswith(self.suffix))
        except FileNotFoundError:
            return
        for name in files:
            with (self.folder/name).open("rb") as f:
                f.seek(self.seen.get(name, 0))
                data = f.read()
            end = data.rfind(b"\n")+1
            self.seen[name] = self.seen.get(name, 0)+end
            for line in data[:end].splitlines():
                yield name, line.split()


class Done:
    """Slots in the packs of a stage."""

    def __init__(self, home, stage):
        self.lines, self.slots = Lines(home/f"packs-{stage}", ".idx"), set()

    def update(self):
        self.slots.update(int(x[0]) for _, x in self.lines.new() if len(x) == 4)
        return self.slots


class Ledger:
    """Which slots are being worked on: a file per node and job, with lines `time slot slot ...`.

    A line with the time 0 gives back everything that the file has taken. The lock only avoids double
    work; a slot that two nodes take is proved twice and either proof will do. So nobody waits for it long.
    """

    def __init__(self, home, stage, name):
        self.folder, self.mine = home/f"taken-{stage}", None
        self.name, self.lines, self.taken = name+".txt", Lines(home/f"taken-{stage}", ".txt"), {}

    def update(self):
        for name, x in self.lines.new():
            files = self.taken.setdefault(name, {})
            if x and x[0] == b"0":
                files.clear()
            elif x:
                files.update((int(s), float(x[0])) for s in x[1:])
        young = time.time()-FREE_AFTER
        return {s for files in self.taken.values() for s, t in files.items() if t > young}

    def write(self, text):
        if self.mine is None:
            self.folder.mkdir(exist_ok=True)
            self.mine = os.open(self.folder/self.name, os.O_CREAT | os.O_APPEND | os.O_WRONLY, 0o644)
        os.write(self.mine, text.encode())
        os.fsync(self.mine)

    def take(self, slots, done, start, n):
        """The next n slots from position `start` of the list that nobody has, and the new position."""
        self.folder.mkdir(exist_ok=True)
        lock = os.open(self.folder/"lock", os.O_CREAT | os.O_RDWR, 0o644)
        try:
            for _ in range(60):
                try:
                    fcntl.lockf(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    break
                except OSError:
                    time.sleep(0.5)
            finished, busy, out, i = done.update(), self.update(), [], start
            while i < len(slots) and len(out) < n:
                if slots[i] not in finished and slots[i] not in busy:
                    out.append(slots[i])
                i += 1
            if out:
                self.write(f"{time.time():.0f} {' '.join(map(str, out))}\n")
            return out, i
        finally:
            os.close(lock)


class Writer:
    """One file for the finished blocks of a node. The lock is shared by its processes."""

    def __init__(self, home, stage, name, lock):
        folder = home/f"packs-{stage}"
        folder.mkdir(exist_ok=True)
        flags = os.O_CREAT | os.O_APPEND | os.O_WRONLY
        self.pack, self.idx = (os.open(folder/(name+s), flags, 0o644) for s in (".tar", ".idx"))
        self.lock = lock

    def add(self, slot, folder):
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode="w", format=tarfile.USTAR_FORMAT) as t:
            for name in FILES:
                content = (folder/name).read_bytes()
                info = tarfile.TarInfo(f"{folder.parent.name}/{folder.name}/{name}")  # no owner, no date
                info.size = len(content)
                t.addfile(info, io.BytesIO(content))
            end = t.offset
        data = buf.getvalue()[:end]
        with self.lock:
            place, view = os.fstat(self.pack).st_size, memoryview(data)
            while view:
                view = view[os.write(self.pack, view):]
            os.fsync(self.pack)
            os.write(self.idx, f"{slot} {place} {len(data)} {hashlib.sha256(data).hexdigest()}\n".encode())
            os.fsync(self.idx)
        shutil.rmtree(folder)


def unpacked(pack, place, size, digest, name):
    from engine import need
    with pack.open("rb") as f:
        f.seek(place)
        data = f.read(size)
    need(hashlib.sha256(data).hexdigest() == digest, f"damaged pack {pack.name} at {place}")
    with tarfile.open(fileobj=io.BytesIO(data)) as t:
        members = [t.getmember(f"{name}/{f}") for f in FILES]
        need(all(m.isfile() for m in members), "not a plain file")
        return [t.extractfile(m).read() for m in members]


def bring(task):
    """Unpack or copy one block and verify it. It must be the block that its slot asks for."""
    import jobs
    slot, source, *where = task
    p = plan.shape.part(0, slot)
    dest = plan.folder(p)
    if not dest.exists():
        data = (unpacked(source, *where, f"{dest.parent.name}/{dest.name}") if where else
                [(source/f).read_bytes() for f in FILES])
        stage = dest.parent/f".unpacking-{os.getpid()}"
        stage.mkdir(parents=True, exist_ok=True)
        for name, content in zip(FILES, data):
            (stage/name).write_bytes(content)
        try:
            stage.rename(dest)
        except OSError:  # the same slot from another pack was faster
            shutil.rmtree(stage)
    jobs.verify(plan, p)
    return 1


def main():
    global plan
    from multiprocessing import get_context
    q = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    q.add_argument("action", choices=["unpack"])
    q.add_argument("--native", type=Path, required=True)
    q.add_argument("--plan", type=Path, required=True)
    q.add_argument("--out", type=Path, required=True, help="a plan folder; made with links to the inputs if missing")
    q.add_argument("--stop", type=int, help="only the slots below this one")
    q.add_argument("--jobs", type=int, default=os.cpu_count())
    a = q.parse_args()
    sys.path.insert(0, str(a.native.resolve()))
    from plan import Plan
    a.plan = a.plan.resolve()
    if not (a.out/"plan.json").exists():
        local(a.plan, a.out)
    plan = Plan(a.out)
    tasks = {}
    for name, x in Lines(a.plan/"packs-0", ".idx").new():
        if len(x) == 4 and (a.stop is None or int(x[0]) < a.stop):
            tasks.setdefault(int(x[0]), (int(x[0]), a.plan/"packs-0"/(name[:-4]+".tar"), int(x[1]), int(x[2]),
                                         x[3].decode()))
    listed = {}
    for slot in range(plan.shape.jobs[0] if a.stop is None else a.stop):
        f = a.plan/plan.folder(plan.shape.part(0, slot)).relative_to(plan.home)
        if slot not in tasks:
            if f.parent not in listed:
                listed[f.parent] = set(os.listdir(f.parent)) if f.parent.is_dir() else set()
            if f.name in listed[f.parent]:
                tasks[slot] = slot, f
    with get_context("fork").Pool(a.jobs) as pool:
        n = sum(pool.imap_unordered(bring, [tasks[s] for s in sorted(tasks)], chunksize=16))
    print(f"{n} blocks brought and verified")


if __name__ == "__main__":
    main()
