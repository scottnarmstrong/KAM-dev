/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Double
import Mathlib.Tactic.NormNum

/-!
A finite system of rational inequalities for one whole subinterval.
The time derivative of the second variation is derived from its
position polynomial. The velocity is never an independent input.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite
open SJSUAnalysis SJSURational SJSURational.Planar SJSUAnalysis.PlanarModel

abbrev Table := ChartEntry (Orbit 2)

@[expose] def curve (z : Table) (t : ℝ) :=
  lift fun i j ↦ arc (z i j) t

@[expose] def accel (z : Table) (t : ℝ) (w : Phase) :=
  collect (fun i j ↦ read (speed (speed (z i j))) t) w w

@[expose] def polynomial (b : Local 2) (z : Table) : PolynomialData :=
  ⟨stepPath b.q b.y,curve z,accel z⟩

structure Segment (b : Local 2) (z : Table) (g : ChartEntry Terms) : Prop where
  prior : basic b
  columns : ∀ i j, ColumnTest b (z i j) (g i j) i j

theorem curve_deriv (z : Table) (t : ℝ) (w : Phase) :
    HasDerivAt (fun s ↦ curve z s w w) ((curve z t w w).2,accel z t w) t := by
  let d := fun i j ↦ ((arc (z i j) t).2,read (speed (speed (z i j))) t)
  have he : collect d w w = ((curve z t w w).2,accel z t w) := by
    apply Prod.ext
    · simp only [curve,lift_apply,collect_snd,collect_fst,d]
    exact collect_snd _ _ _
  rw [← he]
  simp only [curve,lift_apply]
  have row (i : Index) : HasDerivAt (fun s ↦ combine (fun j ↦ arc (z i j) s) w)
      (combine (d i) w) t :=
    HasDerivAt.fun_sum fun j _ ↦ (arc_deriv (z i j) t).const_smul (pick w j)
  unfold collect
  exact HasDerivAt.fun_sum fun i _ ↦ (row i).const_smul (pick w i)

theorem Segment.sound {b : Local 2} {z : Table} {g : ChartEntry Terms}
    (h : Segment b z g) :
    (polynomial b z).Test (l^2) c (2/10^32) (2/10^16) (1/10^6) := by
  refine ⟨(PathCheck.sound h.prior close).residuals admissible gravitation (by decide),
    fun t _ w ↦ (curve_deriv z t w).hasDerivWithinAt,?_⟩
  intro t ht w
  change ‖tangent (l^2) c (read b.q t) (curve z t w w).1 +
    curvature (l^2) c (read b.q t) (combine (fun i ↦ arc (b.y i) t) w).1
      (combine (fun i ↦ arc (b.y i) t) w).1 - accel z t w‖ ≤ _
  rw [curve,lift_apply,collect_fst,combine_fst,collect_linear,collect_bilinear,accel,
    collect_add,collect_sub]
  apply (collect_le (r := 6/10^9) _ w).trans
  · exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  exact fun i j ↦ (h.columns i j).sound h.prior ht

end SJSUQuadratic.Finite
end
