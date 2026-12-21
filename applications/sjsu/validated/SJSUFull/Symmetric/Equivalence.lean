/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Symmetric.Matrix
import Mathlib.Tactic.Ring

/-!
For any jet and endpoints, the reorganized interval test agrees with
the given one. In particular a failed original test cannot become a pass.
-/

public section
namespace SJSUReplay.Symmetric

variable (q : Tests)

/-- Check each upper entry separately, using the original formulas. -/
@[expose] def entries (d : Pair) (r : Edge) (star : Bool) : Bool :=
  let s := square d
  let w := encode q.width r.w
  rad q s w r star &&
    all2 fun i => all2 fun k =>
      decide (k < i) || SJSUColumns.boundedCoefficients (r.j i k) 46 99 &&
      q.matrixTest (s*encode q.width (r.j i k)*q.jacobianScale - w*factor d i k)

theorem edge_eq (d : Pair) (r : Edge) (b : Bool) : edge q d r b = entries q d r b := by
  have hf : factor d 0 1 = -3*(d 0*d 1) := by
    change -3*d 0*d 1 = _
    ring
  have hg (i : Axis) : factor d i i = square d-3*(d i*d i) := by
    rw [factor,ite_eq_left_iff.mpr (by simp)]
    ring
  simp only [edge,entries,all2,hf,hg,square,
    show decide ((0 : Axis) < 0) = false from rfl,
    show decide ((1 : Axis) < 0) = false from rfl,
    show decide ((0 : Axis) < 1) = true from rfl,
    show decide ((1 : Axis) < 1) = false from rfl,
    Bool.false_or,Bool.true_or,Bool.true_and,Bool.and_assoc]


@[expose] def original (d : Jet) (u v : Vertex) :=
  let x := coded q.width d.x
  let solar := all3 (fun i => entries q (x.get i) (d.sun i) true)
  let pairs := all3 fun i => all3 fun k => decide (k ≤ i) ||
    entries q (offset x.get i k) (d.pair i k) false
  Ten.meet d u v && (solar && pairs) && state q d x.get && rows q.frameTest d

theorem interval_eq : interval q = original q := by
  funext d u v
  simp only [interval,original,meet_eq,edges,edge_eq,transport_eq]

theorem ten_eq : interval ten = Ten.interval := by
  rw [interval_eq]
  delta ten tenSquare tenRadial tenMatrix
  delta tenState tenFrame
  simp only [narrow_eq (by decide : 111 ≤ 160),narrow_eq (by decide : 111 ≤ 237),
    narrow_eq (by decide : 143 ≤ 238),narrow_eq (by decide : 111 ≤ 158),
    narrow_eq (by decide : 63 ≤ 94)]
  unfold original state
  rw [second_eq]
  rfl

theorem long_eq : interval long = Giga.interval := by
  rw [interval_eq]
  delta long longSquare longRadial longMatrix
  delta longState longFrame
  simp only [narrow_eq (by decide : 111 ≤ 160),narrow_eq (by decide : 111 ≤ 237),
    narrow_eq (by decide : 143 ≤ 238),narrow_eq (by decide : 111 ≤ 158),
    narrow_eq (by decide : 63 ≤ 94)]
  unfold original state
  rw [second_eq]
  rfl

theorem tenGyr_eq : interval tenGyr = TenGyr.interval := by
  rw [interval_eq]
  delta tenGyr tenGyrSquare tenGyrRadial tenGyrMatrix
  delta tenGyrState tenGyrFrame
  simp only [narrow_eq (by decide : 111 ≤ 160),narrow_eq (by decide : 111 ≤ 237),
    narrow_eq (by decide : 143 ≤ 238),narrow_eq (by decide : 111 ≤ 158),
    narrow_eq (by decide : 63 ≤ 94)]
  unfold original state
  rw [second_eq]
  rfl

end SJSUReplay.Symmetric

namespace SJSUFeed.Symmetric

theorem ten_eq : ten = SJSUFeed.ten := by
  rw [ten,SJSUReplay.Symmetric.ten_eq]
  rfl

theorem long_eq (p : SJSUReplay.Giga.Plan) : long p = SJSUFeed.long p := by
  rw [long,SJSUReplay.Symmetric.long_eq]
  rfl

theorem tenGyr_eq : tenGyr = SJSUFeed.tenGyr := by
  rw [tenGyr,SJSUReplay.Symmetric.tenGyr_eq]
  rfl

end SJSUFeed.Symmetric
