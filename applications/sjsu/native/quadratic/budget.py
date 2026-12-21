#!/usr/bin/env python3
"""Explore the scalar inequalities in SJSUQuadratic.Long.Design, without trajectory data."""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import math

HORIZONS = (10, 100, 1000)
CASES = ("10", "100", "1000", "broad")


def settings(key):
    if key not in CASES:
        raise ValueError("use 10, 100, 1000 or broad")
    t = (1000 if key == "broad" else int(key))*10**6
    fixed = dict(years=t, state=Q(3, 10**42), first=Q(8, 10**22), join=Q(1, 10**11))
    if key == "broad":
        return dict(**fixed, frame=Q(6), peak=11*t, inverse=Q(111*t, 10), bend=Q(3),
                    second=Q(1, 10**9), start=Q(243, 10**14), cap=Q(365, 10**14),
                    radius=Q(2, 10**22))
    return dict(**fixed, frame=Q(5, 2), peak=999*t//100, inverse=Q(10*t), bend=Q(1, 2),
                second=Q(1, 10*t), start=Q(106, 10000*t), cap=Q(16, 1000*t),
                radius=Q(1, 1000*t*t))


def compute(*, years, **settings):
    if type(years) != int or years not in [n*10**6 for n in HORIZONS]:
        raise ValueError("unsupported duration")
    return window(steps=4*years, **settings)


def window(*, steps, state, first, join, frame, peak, inverse, bend, second, start, cap, radius):
    """Charge a whole number of 10,000-quarter blocks at one upper radius."""
    args = locals().copy()
    if any(type(x) not in (int, Q) or x < 0 for x in args.values()):
        raise ValueError("nonnegative exact rational inputs required")
    if type(steps) != int or steps <= 0 or steps % 10000:
        raise ValueError("require a positive whole number of blocks")
    if type(peak) != int or not 0 < start < cap:
        raise ValueError("require integer peak and 0 < start < cap")
    b, c, h, r = Q(frame), Q(inverse), Q(bend), Q(cap)
    slope = 4*b/3 + Q(first)/30
    curve = 4*h/3 + (second + slope**2)/30
    size = slope*r + curve*r*r
    terms = dict(state=state, first=first*r, second=second*r*r,
                 mixed=2*slope*curve*r**3, fourth=curve**2*r**4, cubic=2*size**3)
    residual = sum(terms.values())
    rate = 2*c*h*r
    enter = c*(radius + Q(1, 2**160) + bend*start**2)
    inverse_error = Q(1, 2**12) + Q(18*peak, 2**60)
    cost = {k: steps*c*4*v/15 for k, v in terms.items()}
    cost["rounding"] = steps*c*(Q(2, 2**160) + Q(24, 2**96)*r)
    cost["chart joins"] = steps*c*join*r*r
    cost["block boundaries"] = (steps//10000)*c*(Q(1, 2**130) + Q(12, 2**62)*r)
    room = (r - start)*(1 - rate)
    tests = dict(inverse=inverse_error < 1 and peak <= (1-inverse_error)*c,
                 vertex=b*r+h*r*r <= Q(1, 10**7), position=size+residual/30 <= Q(1, 100),
                 contraction=rate < 1, entry=enter <= start, growth=sum(cost.values()) <= room)
    return dict(tests=tests, rate=rate, entry=enter/start, cost=cost, room=room,
                used=sum(cost.values())/room if room > 0 else None)


def scaling(*, frame, inverse, bend, target):
    """Scale the linear map by a scalar and the quadratic map by its square."""
    if any(type(x) not in (int, Q) or x <= 0 for x in (frame, inverse, bend)):
        raise ValueError("positive measured norms required")
    if min(target[k] for k in ("inverse", "frame", "bend")) <= 0:
        raise ValueError("positive target bounds required")
    lower = Q(inverse)/target["inverse"]
    upper = target["frame"]/Q(frame)
    upper_sq = target["bend"]/Q(bend)
    return lower, upper, upper_sq, lower <= upper and lower**2 <= upper_sq


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=CASES, default="1000", help="millions of years or broad")
    parser.add_argument("--peak", type=int, help="cap on the proposed inverse")
    for field in ("frame", "inverse", "bend", "state", "first", "second", "join",
                  "start", "cap", "radius"):
        parser.add_argument("--"+field, type=Q, help="exact rational override")
    parser.add_argument("--measured", type=Q, nargs=3, metavar=("B", "C", "H"),
                        help="also test rescaling a proposed frame and chart, C is absolute")
    args = vars(parser.parse_args())
    key = args.pop("case")
    measured = args.pop("measured")
    changes = {k: v for k, v in args.items() if v is not None}
    p = settings(key) | changes
    try:
        r = compute(**p)
        if measured:
            lo, hi, sq, possible = scaling(frame=measured[0], inverse=measured[1],
                                            bend=measured[2], target=p)
    except ValueError as exc:
        parser.error(str(exc))
    print("Scalar illustration with overrides" if changes else "Scalar test for Lean case "+key)
    print(f"{p['years']:,} years each way, physical radius {float(p['radius']):.6g}")
    print("Passed all scalar inequalities" if all(r["tests"].values()) else
          "Failed " + ", ".join(k for k, v in r["tests"].items() if not v))
    print(f"Contraction {float(r['rate']):.6g}, entry fraction {float(r['entry']):.8g}")
    if r["used"] is not None:
        print(f"Growth fraction rounded up to 1e-9: {math.ceil(10**9*r['used'])/1e9:.9f}")
        for k, x in r["cost"].items():
            print(f"  {k:>16}  {float(x/r['room']):.6%}")
    if measured:
        print("Ideal rescaling possible" if possible else "No common ideal rescaling")
        print(f"Require {lo} <= scale <= {hi} and scale^2 <= {sq}")
        print("Rounding, joins, inverse residuals and new polynomial defects still need checking.")
    print("No trajectory data were checked. The numerical premises remain open.")


if __name__ == "__main__":
    main()
