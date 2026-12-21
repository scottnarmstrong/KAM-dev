"""Exact endpoints of a quadratic path. Input values are proposals throughout."""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import plan
from engine import need

PAIRS = [(i, j) for i in range(12) for j in range(i, 12)]
ENTRIES = 12 * len(PAIRS)
CHART_BYTES = ENTRIES * 20


def encode(values):
    out = bytearray()
    for z in values:
        need(type(z) is int and -(1 << 119) <= z < 1 << 119, "invalid signed grid entry")
        v = z + (1 << 119)
        for _ in range(20):
            out.append((v & 63) + 33)
            v >>= 6
    return bytes(out)


def decode(b):
    need(len(b) % 20 == 0 and all(33 <= c <= 96 for c in b), "invalid chart bytes")
    return [sum((c-33) << (6*i) for i, c in enumerate(b[j:j+20])) - (1 << 119)
            for j in range(0, len(b), 20)]


def magnitude(values):
    need(len(values) == ENTRIES, "chart shape")
    return max(sum(abs(values[78*k+r])*(1+(i != j)) for r, (i, j) in enumerate(PAIRS))
               for k in range(12))


@dataclass(frozen=True)
class Pin:
    tick: bytes
    chart: bytes

    def __post_init__(self):
        need(len(self.tick) == plan.ROW and len(self.chart) == CHART_BYTES, "invalid endpoint")
        need(all(33 <= c <= 96 for c in self.chart), "invalid chart alphabet")

    @classmethod
    def read(cls, path):
        b = path.read_bytes()
        return cls(b[:plan.ROW], b[plan.ROW:])

    def data(self):
        return self.tick + self.chart

    def digest(self):
        return hashlib.sha256(self.data()).hexdigest()

    def frame(self):
        return plan.unpack(self.tick)


def base(side):
    sys.path.insert(0, str(HERE.parent / "bench"))
    import blocks
    need(side in ("F", "B"), "direction")
    return plan.unpack(blocks.table(1000, side)[:plan.ROW])


def scale(x):
    return [*x[:12], *(15*y//16 for y in x[12:])]


def example(side):
    """Fixed dyadic inputs. Replaying a fit never requires floating point."""
    tick = plan.pack(scale(base(side)))
    rows = (HERE / (side + ".txt")).read_text(encoding="ascii").splitlines()
    need(len(rows) == 12 and all(len(r.split()) == 78 for r in rows), "missing chart rows")
    return Pin(tick, encode(int(a) for r in rows for a in r.split()))
