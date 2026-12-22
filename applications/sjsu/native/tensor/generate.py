"""Render a finite proof, a join, or six physical conclusions at the actual duration."""
from __future__ import annotations

from dataclasses import dataclass
from runtime import need
import render

# Plan, theorem, numerator and exponent of the initial half-width, maximum ticks.
DESIGNS = {
    "10": ("(tight 10000000)", "ten", 1, 17, 40000000),
    "100": ("(tight 100000000)", "hundred", 1, 19, 400000000),
    "1000": ("(tight 1000000000)", "billion", 1, 21, 4000000000),
    "broad": ("wide", "widerLimits", 2, 22, 4000000000),
}
STAGED = {"10": ("Ten", 17), "100": ("Hundred", 19),
          "1000": ("Billion", 21), "10000": ("TenBillion", 24)}
for duration, (name, exponent) in STAGED.items():
    years = int(duration)*10**6
    # Keep compiled arithmetic in the existing tensor checker. The final theorem
    # unfolds Stages.limits to the same structure at the chosen duration.
    limits = "({ tight " + str(years) + " with frame := 3*2^96, bend := 2^96 } : Limits)"
    DESIGNS[duration+"staged"] = (limits, "staged"+name, 1, exponent, 4*years)
CONCLUSIONS = ["checked", "physical", "exactOrbit", "canonical", "joint", "separated"]


@dataclass(frozen=True)
class Span:
    design: str
    side: str
    start: int
    end: int

    def __post_init__(self):
        need(self.design in DESIGNS and self.side in ("F", "B", "both"), "unknown span")
        need(type(self.start) is int and type(self.end) is int and
             0 <= self.start < self.end <= DESIGNS[self.design][4], "invalid indices")
        need(self.side != "both" or self.start == 0, "missing the epoch")

    @property
    def tag(self):
        return f"SJSUNative.Q{self.design}{self.side}{self.start}To{self.end}"

    @property
    def rev(self):
        need(self.side != "both", "no single time direction")
        return str(self.side == "B").lower()

    @property
    def plan(self):
        return DESIGNS[self.design][0]

    @property
    def size(self):
        return self.end - self.start

    @property
    def claim(self):
        return f"{self.plan}.Segment {self.rev} {self.start} {self.end} start finish"


def union(a, b):
    need(a.design == b.design, "different designs")
    if a.side == b.side:
        need(a.side in ("F", "B") and a.end == b.start, "nonadjacent segments")
        return Span(a.design, a.side, a.start, b.end)
    need((a.side, b.side) == ("F", "B") and a.start == b.start == 0 and a.end == b.end,
         "need an epoch prefix of equal length in each direction")
    return Span(a.design, "both", 0, a.end)


def endpoints(x, y):
    return render.tick("first", x.frame()) + render.tick("last", y.frame()) + """@[expose] def start :=
  endpoint first (include_str "../left").toUTF8

@[expose] def finish :=
  endpoint last (include_str "../right").toUTF8

"""


def leaf(span, x, y):
    prefix = f"{span.plan}.check {span.rev} {span.start} {span.size} start finish"
    tag = span.tag
    code = render.HEADER + f"""public import SJSUFull.Tensor.Sound
public meta import SJSUFull.Tensor.Scan

/-! A checked piece of a quadratic path. The endpoint arrays are dyadic integers. -/

public section
namespace {tag}
open SJSUTaylor SJSUQuadratic.Tensor

"""
    code += endpoints(x, y)
    code += f"""private def x : String := include_str "../proposal.txt"
private def y : String := include_str "../extra"

"""
    check = f"{prefix}\n      x.toUTF8 y.toUTF8"
    if span.design.endswith("staged"):
        # With the staged record update, elaborating the full equality after native
        # evaluation can hit the default heartbeat limit on a 500-quarter piece.
        code += f"private def candidate : Bool :=\n  {check}\n\n"
        goal = " candidate"
    else:
        goal = "\n    " + check
    code += f"""private theorem passed :{goal} = true := by
  native_decide

theorem valid : {span.claim} :=
  Limits.sound passed

#print axioms valid

end {tag}
"""
    return code


def join(a, b, x, y):
    span = union(a, b)
    if span.side == "both":
        return root(a, b)
    return render.HEADER + f"""public import SJSUFull.Tensor.Path
import {a.tag}
import {b.tag}

/-! Compose at exactly the same state, frame and quadratic array. -/

public section
namespace {span.tag}
open SJSUTaylor SJSUQuadratic.Tensor

{endpoints(x, y)}theorem valid : {span.claim} :=
  Limits.Segment.append {a.tag}.valid {b.tag}.valid

#print axioms valid

end {span.tag}
"""


def root(a, b):
    span = union(a, b)
    need(span.side == "both", "a two-sided proof is required")
    rule, result, num, exp, _ = DESIGNS[span.design]
    n = span.end
    family = "Stages" if span.design.endswith("staged") else "Tensor"
    code = render.HEADER + f"""public import SJSUFull.{family}.Result
import Mathlib.Tactic.NormNum
import {a.tag}
import {b.tag}

/-! Both directions start at the epoch. The length counts quarter years. -/

public section
noncomputable section
namespace {span.tag}
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.Canonical
open SJSUQuadratic.Tensor

theorem checked : Both {rule} {n} :=
  ⟨_,_,_,_,{a.tag}.valid,{b.tag}.valid⟩

theorem physical : SJSUFeed.Region {n} ({num}/10^{exp}) :=
  SJSUQuadratic.Tensor.{result} checked (by decide) (by decide)

theorem exactOrbit :
    SJSUReplay.Method.Result (years {n}) (fromPhysical l ν c PlanarModel.center) :=
  physical.exactOrbit (by norm_num)

theorem canonical {{z : Canonical.Phase 2}}
    (hz : ‖z-fromPhysical l ν c PlanarModel.center‖ ≤ ({num}/10^{exp})/139) :
    SJSUReplay.Method.Result (years {n}) z :=
  physical.canonical hz

theorem joint :
    SJSULP.Joint (fromPhysical l ν c PlanarModel.center) (l*(-years {n})) (l*years {n}) :=
  physical.joint (by norm_num)

theorem separated {{z : Canonical.Phase 2}}
    (hx : ‖Canonical.input l μ ν z-PlanarModel.center‖ ≤ {num}/10^{exp}) :
    SJSULP.NoCrossing z (l*years {n}) :=
  physical.separated hx

"""
    code += "".join("#print axioms " + k + "\n" for k in CONCLUSIONS)
    return code + f"\nend {span.tag}\nend\n"
