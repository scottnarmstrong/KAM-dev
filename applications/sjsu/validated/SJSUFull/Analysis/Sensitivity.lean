/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.ContinuousBands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Sensitivity of the scalar products at a vertex. Nominal positions and
velocities are the full-precision values on the stored grid.
-/
public section
noncomputable section
namespace SJSUAnalysis.Orbital
open Set Edge
variable {d : ℕ} {q v x y : Vec d}

/-- Two pairs of positions and velocities, given a common sup norm tolerance. -/
structure Nearby (q v x y : Vec d) : Prop where
  dimension : d ≤ 3
  radius : len q ∈ Icc (4:ℝ) 33
  speed : len v ≤ 7
  distance : ‖x-q‖ ≤ 1/10^12
  change : ‖y-v‖ ≤ 1/10^12

theorem abs_product {a b c d X Y U V : ℝ} (ha : |a| ≤ X) (hd : |d| ≤ Y)
    (hu : |a-c| ≤ U) (hv : |b-d| ≤ V) : |a*b-c*d| ≤ X*V+U*Y := by
  rw [show a*b-c*d = a*(b-d) + (a-c)*d by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha hv (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hu hd (abs_nonneg _) ((abs_nonneg _).trans hu))

namespace Nearby
variable (h : Nearby q v x y)
include h

theorem position : len (x-q) ≤ 2/10^12 :=
  (len_le_norm h.dimension _).trans (by linarith only [h.distance])

theorem velocity : len (y-v) ≤ 2/10^12 :=
  (len_le_norm h.dimension _).trans (by linarith only [h.change])

theorem radius' : len x ∈ Icc (3:ℝ) 34 := by
  constructor
  · linarith only [h.radius.1,(len_lower_rev x q).trans h.position]
  · linarith only [h.radius.2,(len_lower x q).trans h.position]

theorem speed' : len y ≤ 8 :=
  by linarith only [h.speed,(len_lower y v).trans h.velocity]

theorem squaredPosition : |sqLen x - sqLen q| ≤ 134/10^12 := by
  rw [← len_sq,← len_sq,sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg (len_nonneg _) (len_nonneg _))]
  exact le_trans (mul_le_mul (add_le_add h.radius'.2 h.radius.2)
    ((len_distance x q).trans h.position) (abs_nonneg _) (by norm_num)) (by norm_num)

theorem squaredSpeed : |sqLen y - sqLen v| ≤ 30/10^12 := by
  rw [← len_sq,← len_sq,sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg (len_nonneg _) (len_nonneg _))]
  exact le_trans (mul_le_mul (add_le_add h.speed' h.speed)
    ((len_distance y v).trans h.velocity) (abs_nonneg _) (by norm_num)) (by norm_num)

theorem inner : |dot x y - dot q v| ≤ 82/10^12 := by
  rw [show dot x y - dot q v = dot (x-q) y + dot q (y-v) by
    rw [dot_sub,dot_sub_right]; ring]
  apply (abs_add_le _ _).trans
  apply le_trans (add_le_add (dot_bound _ _) (dot_bound _ _))
  exact le_trans (add_le_add (mul_le_mul h.position h.speed' (len_nonneg _) (by norm_num))
    (mul_le_mul h.radius.2 h.velocity (len_nonneg _) (by norm_num))) (by norm_num)

theorem momentum : |angularSq x y - angularSq q v| ≤ 1/10^7 := by
  have hx : |sqLen x| ≤ 34^2 := by
    rw [abs_of_nonneg (sq_nonneg' _),← len_sq]
    exact pow_le_pow_left₀ (len_nonneg _) h.radius'.2 2
  have hv : |sqLen v| ≤ 7^2 := by
    rw [abs_of_nonneg (sq_nonneg' _),← len_sq]
    exact pow_le_pow_left₀ (len_nonneg _) h.speed 2
  have hi := (dot_bound x y).trans (mul_le_mul h.radius'.2 h.speed' (len_nonneg _) (by norm_num))
  have hj := (dot_bound q v).trans (mul_le_mul h.radius.2 h.speed (len_nonneg _) (by norm_num))
  unfold angularSq
  rw [sub_sub_sub_comm,sq (dot x y),sq (dot q v)]
  apply (abs_sub _ _).trans
  exact le_trans (add_le_add (abs_product hx hv h.squaredPosition h.squaredSpeed)
    (abs_product hi hj h.inner h.inner)) (by norm_num)

theorem momentumMax : |angularSq x y| ≤ 74000 := by
  rw [angularSq, abs_of_nonneg (sub_nonneg.mpr (cauchy _ _))]
  apply (sub_le_self _ (sq_nonneg _)).trans
  rw [← len_sq,← len_sq]
  exact le_trans (mul_le_mul (pow_le_pow_left₀ (len_nonneg _) h.radius'.2 2)
    (pow_le_pow_left₀ (len_nonneg _) h.speed' 2) (sq_nonneg _) (sq_nonneg _)) (by norm_num)

end Nearby
end SJSUAnalysis.Orbital
end
