"""Independent proposals for a quadratic chart along a fixed first-order table."""
from __future__ import annotations

import hashlib
from pathlib import Path
import tempfile

import inputs
import affine
import generate
from runtime import HERE, Runtime, need, get, put, sha, stamp, timed
from compare import propose
import plan

PIN = plan.ROW+inputs.CHART_BYTES
MAP = affine.ROW


def code():
    return {f: sha(HERE / f) for f in ("affine.py", "transfer.py", "inputs.py", "runtime.py",
                                       "generate.py", "bend.cpp", "../compare.py", "../plan.py")}


def indexed(home, name, size, index):
    with (home / (name+".bin")).open("rb") as stream:
        stream.seek(index*size)
        row = stream.read(size)
    with (home / (name+".idx")).open("rb") as stream:
        stream.seek(index*32)
        h = stream.read(32)
    need(len(row) == size and plan.digest(row) == h, "changed row " + str(index))
    return row


def verify(home, files):
    for name, digest in files.items():
        need(sha(home / name) == digest, "changed "+name)


def publish(work, target):
    """Move a complete result into place without replacing another job."""
    try:
        work.rename(target)
    except OSError:
        if not target.is_dir():
            raise


def prepare(rt, home, design, side, path, *, span=10000, stride=10000,
            terms=28, order=13, retry=False):
    """The input is one row per boundary, including the initial and terminal values."""
    need(design in generate.DESIGNS and side in ("F", "B"), "unknown design or side")
    need(0 < stride <= span and span % stride == 0 and 10000 % span == 0, "span or stride")
    need(1 <= terms <= 47 and 1 <= order <= 47, "invalid degree")
    rows, remainder = divmod(path.stat().st_size, plan.ROW)
    count = rows-1
    need(not remainder and 0 < count*span <= generate.DESIGNS[design][-1], "table size")
    need(not home.exists() and not home.resolve().is_relative_to(rt.engine.kam),
         "choose a new scratch directory outside KAM")
    home.parent.mkdir(exist_ok=True, parents=True)
    spec = dict(design=design, side=side, count=count, span=span, stride=stride,
                terms=terms, order=order, retry=retry, runtime=str(rt.home),
                engine=rt.key, driver=code())
    with tempfile.TemporaryDirectory(dir=home.parent) as tmp:
        dst = Path(tmp) / "prepared"
        dst.mkdir()
        spec["input"] = plan.copy_rows(path, dst, "base", rows)
        first = plan.unpack(indexed(dst, "base", plan.ROW, 0))
        need(first[:12] == inputs.base(side)[:12], "wrong initial state or time direction")
        put(dst / "plan.json", spec)
        dst.rename(home)
    return spec


def maps(rt, work, start, end, stop, spec):
    """Check proposed first-order joins and sample the response inside this job."""
    last, first = propose(rt.engine, work, start, spec["span"], 1000, spec["retry"])
    gaps = [max(abs(a-b) for a, b in zip(last[u:v], end[u:v], strict=True))
            for u, v in ((0, 12), (12, 156))]
    need(gaps == [0, 0] or stop % 10000 == 0 and gaps[0] <= 2**30 and gaps[1] <= 2**34,
         "first-order endpoint misses the Giga join limits at quarter " + str(stop))
    cmd = [rt.bend, "--maps", "proposal.txt", "maps", str(spec["stride"]), str(spec["span"]),
           str(spec["terms"]), str(spec["order"])]
    p, second = timed(cmd, cwd=work, env=rt.engine.env)
    need(p.returncode == 0, "quadratic transfer failed")
    return dict(first=first, second=second, gaps=gaps)


class Transfer:
    """Each worker reads two prescribed rows. Only the merge needs all of them."""
    def __init__(self, path, *, audit=False, runtime=None):
        self.home = path.resolve()
        s = self.spec = get(self.home / "plan.json")
        self.key = stamp(s)
        self.rt = runtime or Runtime(Path(s["runtime"]), audit=audit)
        need(self.rt.key == s["engine"] and code() == s["driver"], "different build or driver")
        self.count, self.span, self.stride = s["count"], s["span"], s["stride"]
        self.side, self.design = s["side"], s["design"]
        self.size = self.span//self.stride
        if audit:
            verify(self.home, s["input"])

    def base(self, index):
        need(0 <= index <= self.count, "missing boundary")
        return indexed(self.home, "base", plan.ROW, index)

    def target(self, job):
        need(0 <= job < self.count, "invalid block number")
        return self.home / "parts" / str(job//512) / str(job)

    def parameters(self, job):
        return dict(job=job, key=self.key, endpoints=[plan.digest(self.base(k)).hex()
                                                      for k in (job, job+1)])

    def read(self, job):
        folder = self.target(job)
        need((folder / "result.json").is_file(), "missing transfer " + str(job))
        r = get(folder / "result.json")
        need(r["source"] == self.parameters(job), "different inputs")
        b = (folder / "maps").read_bytes()
        need(len(b) == self.size*MAP and hashlib.sha256(b).hexdigest() == r["hash"],
             "invalid transfer")
        return b, r

    def job(self, job):
        folder = self.target(job)
        if folder.is_dir():
            return self.read(job)[1]["cost"]
        args = self.parameters(job)
        folder.parent.mkdir(exist_ok=True, parents=True)
        with tempfile.TemporaryDirectory(prefix="sjsu-response-") as tmp:
            work = Path(tmp)
            cost = maps(self.rt, work, plan.unpack(self.base(job)), plan.unpack(self.base(job+1)),
                        (job+1)*self.span, self.spec)
            b = (work / "maps").read_bytes()
        need(len(b) == self.size*MAP and args == self.parameters(job), "invalid job output")
        digest = hashlib.sha256(b).hexdigest()
        with tempfile.TemporaryDirectory(dir=folder.parent) as tmp:
            dst = Path(tmp) / "result"
            dst.mkdir()
            (dst / "maps").write_bytes(b)
            put(dst / "result.json", dict(source=args, hash=digest, cost=cost))
            publish(dst, folder)
        need(self.read(job)[0] == b, "conflicting transfer")
        return cost

    def groups(self, digest, *, last=False, costs=None):
        for i in range(self.count):
            b, r = self.read(i)
            digest.update(bytes.fromhex(r["hash"]))
            if costs is not None:
                for k in ("first", "second"):
                    costs[k] += r["cost"][k]["cpu"]
            if last:
                yield [affine.decode(b[-MAP:])]
            else:
                yield [affine.decode(b[k:k+MAP]) for k in range(0, len(b), MAP)]

    def merge(self, sample_every=1, initial=None):
        """Propose one initial chart and propagate it through all local responses."""
        verify(self.home, self.spec["input"])
        first = hashlib.sha256()
        if initial is None:
            start, used = affine.fit(self.groups(first), sample_every)
        else:
            need(initial.tick == self.base(0), "initial state or frame mismatch")
            start = affine.start(inputs.decode(initial.chart))
            used = 0
        current = start
        digest = hashlib.sha256()
        cost = {"first": 0., "second": 0.}
        peak = 0
        destination = self.home / "chart"
        with tempfile.TemporaryDirectory(dir=self.home) as tmp:
            out = Path(tmp) / "complete"
            out.mkdir()
            with (out / "pins.bin").open("xb") as data, (out / "pins.idx").open("xb") as index:
                def save(i, matrix):
                    nonlocal peak
                    z = affine.values(matrix)
                    peak = max(peak, inputs.magnitude(z))
                    cap = 3*2**96 if self.design == "broad" else 2**95
                    if self.design.endswith("staged"):
                        cap = 2**96
                    need(peak <= cap, f"chart too large at boundary {i}, norm {peak/2**96:.8g}")
                    pin = inputs.Pin(self.base(i), inputs.encode(z))
                    data.write(pin.data())
                    index.write(plan.digest(pin.data()))

                save(0, current)
                for k, group in enumerate(self.groups(digest, last=True, costs=cost)):
                    current = affine.step(group[0], current)
                    save(k+1, current)
            need(initial is not None or digest.digest() == first.digest(), "maps changed")
            verify(self.home, self.spec["input"])
            files = {f: sha(out / f) for f in ("pins.bin", "pins.idx")}
            report = dict(key=self.key, count=self.count, samples=used, sample_every=sample_every,
                          fixed=initial.digest() if initial else None, response=digest.hexdigest(),
                          output=files, peak=peak, peak_norm=peak/2**96, cpu=cost)
            put(out / "fit.json", report)
            publish(out, destination)
        need(self.receipt(audit=True) == report, "different chart already exists")
        return report

    def receipt(self, *, audit=False):
        folder = self.home / "chart"
        r = get(folder / "fit.json")
        need(self.key == r["key"] and self.count == r["count"], "wrong chart")
        if audit:
            verify(folder, r["output"])
            need((folder / "pins.bin").stat().st_size == (self.count+1)*PIN, "wrong array size")
            need((folder / "pins.idx").stat().st_size == (self.count+1)*32, "wrong index size")
        return r

    def pin(self, i):
        b = indexed(self.home / "chart", "pins", PIN, i)
        need(b[:plan.ROW] == self.base(i), "different first-order data")
        return inputs.Pin(b[:plan.ROW], b[plan.ROW:])
