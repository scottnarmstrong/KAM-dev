/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.LongQuadratic.Evidence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Four entries determine half the Hessian of a single planar gravitational
interaction. Store the coefficients with the first two indices equal.
The residual tests use only products and sums of the supplied polynomials.
-/

public section
noncomputable section
namespace SJSUQuadratic.Tensor
open SJSUAnalysis SJSUAnalysis.Edge SJSUAnalysis.Radial

abbrev Axis := Fin 2
abbrev Four := Axis → Axis → ℝ

@[expose] def numerator (x : Vec 2) (i j : Axis) :=
  (15*(x i)^2 - (if i = j then 9 else 3)*sqLen x)*x j

@[expose] def exactFour (κ : ℝ) (x : Vec 2) : Four :=
  fun i j ↦ κ/len x^7/2 * numerator x i j

@[expose] def row (a b c u v w z : ℝ) := a*(u*w)+b*(u*z+v*w)+c*(v*z)
@[expose] def applyFour (h : Four) (u v : Vec 2) : Vec 2 :=
  fun i ↦ row (h 0 i) (if i = 0 then h 0 1 else h 1 0) (h 1 i)
    (u 0) (u 1) (v 0) (v 1)

theorem exact_apply (κ : ℝ) (x u v : Vec 2) :
    applyFour (exactFour κ x) u v = Gravity.pair κ x u v := by
  ext i
  fin_cases i <;>
    norm_num [applyFour,row,exactFour,numerator,Gravity.pair,dot,Fin.sum_univ_two] <;> ring

theorem clear (κ : ℝ) {x : Vec 2} (hx : 4 ≤ sqLen x) (i j : Axis) :
    2*sqLen x^2 * exactFour κ x i j = weight κ (sqLen x) * numerator x i j := by
  change _ = κ/len x^3 * numerator x i j
  have hp : 0 < len x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (sqrtTwo hx)
  rw [exactFour,← len_sq x]
  field_simp

theorem numeral_bound {x : Vec 2} (hx : ‖x‖ ≤ 40) (i j : Axis) :
    |numerator x i j| ≤ 3000000 := by
  have he (k : Axis) : |x k| ≤ 40 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x k).trans hx
  have hs : sqLen x ≤ 3200 := by
    have hh := (sq_le_norm x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (Nat.cast_nonneg _))
    norm_num at hh
    exact hh
  have hc : |(if i = j then 9 else (3:ℝ))| ≤ 9 := by split <;> norm_num
  have hi := pow_le_pow_left₀ (abs_nonneg _) (he i) 2
  rw [numerator,abs_mul]
  refine (mul_le_mul (abs_sub _ _) (he j) (abs_nonneg _) (by positivity)).trans ?_
  rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (sq_nonneg' x)]
  have aux := mul_le_mul hc hs (sq_nonneg' x) (by norm_num)
  rw [sq_abs] at hi
  norm_num
  linarith only [aux,hi]

@[expose] def ComponentTest (x : Vec 2) (w : ℝ) (h : Four) :=
  ∀ i j, |2*sqLen x^2 * h i j - w*numerator x i j| ≤ 1/10^18

theorem component_error {κ L t : ℝ} {a : ℝ → Vec 2} {b : EdgeData 2} {h : Four}
    (edge : EdgeTest κ strictTolerance L a b) (hk : κ ∈ Set.Icc (39:ℝ) 40) (hl : 5 ≤ L)
    (ht : t ∈ window) (ok : ComponentTest (a t) (b.radial.W t) h) (i j : Axis) :
    |exactFour κ (a t) i j - h i j| ≤ 1/10^18 := by
  have hx : 4 ≤ sqLen (a t) := by
    linarith only [edge.radial.lower ht,hl,strictAdmissible.square]
  have hw : |weight κ (sqLen (a t)) - b.radial.W t| ≤ 1/10^40 := by
    rw [abs_sub_comm]
    exact (edge.radial.error hk hl strictAdmissible.square ht).trans
      (by norm_num [strictTolerance,estimate])
  have hz := numeral_bound (edge.radial.upper strictAdmissible.square ht) i j
  have hr := mul_le_mul hw hz (abs_nonneg _) (by norm_num)
  rw [← abs_mul,sub_mul] at hr
  have hu := ok i j
  rw [abs_sub_comm] at hu
  have d := (abs_sub_le _ _ _).trans (add_le_add hr hu)
  rw [← clear κ hx i j,← mul_sub,abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2*sqLen (a t)^2)] at d
  have he : 32 ≤ 2*sqLen (a t)^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num) hx 2]
  linarith only [(mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans d]

end SJSUQuadratic.Tensor
end
