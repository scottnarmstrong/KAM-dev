/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Components
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Given four checked Hessian entries per edge, reduce the full mixed
equation to one polynomial inequality for each pair of frame columns.
All errors below are in physical units before summing the columns.
-/

public section
noncomputable section
namespace SJSUQuadratic.Tensor
open SJSUAnalysis SJSUAnalysis.Edge

private theorem close_row {a b c d e f u v w z : ℝ}
    (ha : |a-d| ≤ 1/10^18) (hb : |b-e| ≤ 1/10^18) (hc : |c-f| ≤ 1/10^18)
    (hu : |u| ≤ 22) (hv : |v| ≤ 22) (hw : |w| ≤ 22) (hz : |z| ≤ 22) :
    |row a b c u v w z-row d e f u v w z| ≤ 2/10^15 := by
  have item {p q r : ℝ} (hp : |p| ≤ 1/10^18) (hq : |q| ≤ 22) (hr : |r| ≤ 22) :
      |p*q*r| ≤ 1/10^18*22*22 := by
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul hp hq (abs_nonneg _) (by norm_num)) hr
      (abs_nonneg _) (by norm_num)
  rw [show row a b c u v w z-row d e f u v w z =
    (a-d)*u*w+(b-e)*u*z+((b-e)*v*w+(c-f)*v*z) by unfold row; ring]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add (item ha hu hw) (item hb hu hz)))
    ((abs_add_le _ _).trans (add_le_add (item hb hv hw) (item hc hv hz)))).trans ?_)
  norm_num

theorem close_four {κ L t : ℝ} {a : ℝ → Vec 2} {b : EdgeData 2} {h : Four}
    (edge : EdgeTest κ strictTolerance L a b) (hk : κ ∈ Set.Icc (39:ℝ) 40) (hl : 5 ≤ L)
    (ht : t ∈ window) (ok : ComponentTest (a t) (b.radial.W t) h)
    {u v : Vec 2} (hu : ‖u‖ ≤ 22) (hv : ‖v‖ ≤ 22) :
    ‖Gravity.pair κ (a t) u v - applyFour h u v‖ ≤ 2/10^15 := by
  rw [← exact_apply]
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro i
  have h₀ := component_error edge hk hl ht ok
  have hh (z : Vec 2) (hz : ‖z‖ ≤ 22) (j : Axis) : |z j| ≤ 22 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm z j).trans hz
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact close_row (h₀ 0 i) (by split <;> apply h₀) (h₀ 1 i)
    (hh u hu 0) (hh u hu 1) (hh v hv 0) (hh v hv 1)

structure Matrices where
  sun : Fin 3 → Four
  pair : Fin 3 → Fin 3 → Four

@[expose] def approximate (h : Matrices) (m : Fin 3 → ℝ) (u v : Plane) :=
  assemble m (fun i ↦ applyFour (h.sun i) (u i) (v i))
    (fun i j ↦ applyFour (h.pair i j) (u i-u j) (v i-v j))

structure Verified (h : Matrices) (p : EdgeFamily 2) (j : PathData 2) (t : ℝ) : Prop where
  star : ∀ i, ComponentTest (nominal j t i) ((p.star i).radial.W t) (h.sun i)
  pair : ∀ i k, i ≠ k →
    ComponentTest (relative j i k t) ((p.pair i k).radial.W t) (h.pair i k)

variable {κ t : ℝ} {c m : Fin 3 → ℝ} {p : EdgeFamily 2} {j : PathData 2}
variable {u v z a : Plane} {h : Matrices}
variable (ht : t ∈ window) (e : EdgeTests κ strictTolerance p j)
variable (hm : MassTest κ c m strictTolerance) (g : Verified h p j t)
include ht e hm g

theorem curvature_error (hu : ‖u‖ ≤ 11) (hv : ‖v‖ ≤ 11) :
    ‖curvature κ c (nominal j t) u v - approximate h m u v‖ ≤ 3/10^15 := by
  have hd := e.distance strictAdmissible ht
  have small {w : Plane} (hw : ‖w‖ ≤ 11) (i : Fin 3) : ‖w i‖ ≤ 22 :=
    ((norm_le_pi_norm _ _).trans hw).trans (by norm_num)
  have both {w : Plane} (hw : ‖w‖ ≤ 11) (i k : Fin 3) : ‖w i-w k‖ ≤ 22 :=
    (pair_norm _ i k).trans (by linarith only [hw])
  rw [curvature_apply,hessianTerm,approximate]
  refine (assemblyError (a := 240/2^4*22*22) (b := 240/2^4*22*22)
    (e := 2/10^15) (r := 2/10^15) hm.close hm.approx ?_ ?_ ?_ ?_).trans ?_
  · intro i
    exact mixed_le ⟨(by norm_num : (0:ℝ) ≤ 39).trans hm.gm.1,hm.gm.2⟩ (by norm_num)
      ((by norm_num : (2:ℝ) ≤ 22/5+7/4*(1/100)).trans (hd.solarBound i))
      (small hu i) (small hv i)
  · intro i k ne
    exact mixed_le ⟨(by norm_num : (0:ℝ) ≤ 39).trans hm.gm.1,hm.gm.2⟩ (by norm_num)
      ((by norm_num : (2:ℝ) ≤ 11/5+7/4*(2/100)).trans (hd.pairBound ne))
      (both hu i k) (both hv i k)
  · intro i
    exact close_four (e.solar i) hm.gm (by norm_num) ht (g.star i) (small hu i) (small hv i)
  · intro i k ne
    exact close_four (e.pair i k ne) hm.gm le_rfl ht (g.pair i k ne)
      (both hu i k) (both hv i k)
  · norm_num [strictTolerance]

theorem column_error (hu : ‖u‖ ≤ 11) (hv : ‖v‖ ≤ 11) (hz : ‖z‖ ≤ 22)
    (ok : ‖approximateTangent p m t z + approximate h m u v - a‖ ≤ 1/(3*10^12)) :
    ‖tangent κ c (nominal j t) z + curvature κ c (nominal j t) u v - a‖ ≤ 1/(2*10^12) := by
  have hu' := curvature_error ht e hm g hu hv
  have hv' := e.variation strictAdmissible hm (by decide) ht z
  have hm' : ‖tangent κ c (nominal j t) z - approximateTangent p m t z‖ ≤ 1/10^18 := by
    rw [tangent_apply]
    apply hv'.trans
    apply (mul_le_mul_of_nonneg_left hz _).trans
    · norm_num [strictTolerance,Tolerances.variation,Tolerances.radial,Radial.estimate]
    · norm_num [strictTolerance,Tolerances.variation,Tolerances.radial,Radial.estimate]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (approximateTangent p m t z + approximate h m u v) _).trans ?_
  rw [add_sub_add_comm]
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add hm' hu')) ok).trans (by norm_num)

end SJSUQuadratic.Tensor
end
