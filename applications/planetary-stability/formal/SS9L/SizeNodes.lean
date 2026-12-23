/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.SizeDrift
public import SS9L.SizeRead
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Rational energy records at the vertices

A proposed reciprocal distance and two rational inequalities compare
the stored center with the recorded interval. The error for the exact
solution includes both the comparison radius and the reporting grid.
-/
@[expose] public section
noncomputable section
namespace SS9.ExtendedAxis
open Edge Bands Coeff

def sumSq (p : Point 3) (f : Fin 2) (i : Fin 9) : ℚ := ∑ j : Fin 3, (p (f,i,j))^2

def parameter (i : Fin 9) : ℚ := solarMass * (1 + planetRatios i)

def energy (p : Point 3) (i : Fin 9) (b : ℚ) : ℚ := 2*b - sumSq p 1 i / parameter i

structure Entry (p : Point 3) (i : Fin 9) (b : ℚ) : Prop where
  velocity : ∀ j, |p (1,i,j)| ≤ 2
  positive : 0 < b
  range : b ≤ 4
  reciprocal : |sumSq p 0 i * b^2 - 1| ≤ 1/10^14
  band : 980 ≤ energy p i b * (SS9L.AxisRead.reference i.val:ℚ) ∧
    energy p i b * (SS9L.AxisRead.reference i.val:ℚ) ≤ 1020

theorem read_zero (p : Point 3) (i : Fin 9) :
    (sumSq p 0 i:ℝ) = sqLen ((readPoint p).1 i) := by
  simp only [sumSq,sqLen,readPoint,Rat.cast_sum,Rat.cast_pow]

theorem read_one (p : Point 3) (i : Fin 9) :
    (sumSq p 1 i:ℝ) = sqLen ((readPoint p).2 i) := by
  simp only [sumSq,sqLen,readPoint,Rat.cast_sum,Rat.cast_pow]

theorem mu_conversion (i : Fin 9) : mu i = 32^2 * (parameter i:ℝ) := by
  have E : (planetRatios i:ℝ) = Data.masses i := congrFun ratios_eq i
  rw [mu,muSun,parameter,Rat.cast_mul,Rat.cast_add,Rat.cast_one,solar_eq,E,mul_assoc]

theorem parameter_pos (i : Fin 9) : 1/27 ≤ (parameter i:ℝ) := by
  have e := (mu_bounds i).1
  rw [mu_conversion] at e
  linarith only [e]

theorem speed_conversion (x : State 3) (i : Fin 9) :
    sqLen ((scale (1/32) x).2 i) / (parameter i:ℝ) = sqLen (x.2 i) / mu i := by
  have h : sqLen ((scale (1/32) x).2 i) = (1/32)^2 * sqLen (x.2 i) := by
    simp only [scale,Pi.smul_apply,smul_eq_mul,sqLen,mul_pow,Finset.mul_sum]
  rw [h,mu_conversion]
  ring

theorem close_squares {a b : Vec 3} (v : ∀ j, |a j| ≤ 52) (near : ‖a-b‖ < 5/10^18) :
    |sqLen a - sqLen b| ≤ 1/10^14 := by
  have c (j : Fin 3) : |a j^2 - b j^2| ≤ 105*(5/10^18) := by
    have H := (norm_le_pi_norm (a-b) j).trans_lt near
    rw [Real.norm_eq_abs,Pi.sub_apply] at H
    obtain ⟨l,u⟩ := abs_le.mp (v j)
    obtain ⟨l',u'⟩ := abs_lt.mp H
    have r : |a j + b j| ≤ 105 := abs_le.mpr
      ⟨by linarith only [l,u'],by linarith only [u,l']⟩
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul r H.le (abs_nonneg _) (by norm_num)
  rw [sqLen,sqLen,← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ (fun j _ ↦ c j)).trans (by norm_num [nsmul_eq_mul]))

variable {x : State 3} {p : Point 3} {i : Fin 9} {b : ℚ}

theorem reciprocal {l r : ℝ} (pos : 27/100 ≤ l) (h : 0 < r)
    (e : |l^2*r^2-1| ≤ 1/10^12) : |2/l - 2*r| ≤ 1/10^11 := by
  have lp : 0 < l := by linarith only [pos]
  have ad : 1 ≤ l*r + 1 := le_add_of_nonneg_left (by positivity)
  have f : |l*r-1| ≤ 1/10^12 := by
    have H := mul_le_mul_of_nonneg_left ad (abs_nonneg (l*r-1))
    rw [mul_one,← abs_of_pos (by positivity : 0 < l*r+1),← abs_mul,
      show (l*r-1)*(l*r+1) = l^2*r^2-1 by ring] at H
    exact H.trans e
  have F : |(2/l - 2*r)*l| ≤ 2*(1/10^12) := by
    rw [show (2/l - 2*r)*l = -2*(l*r-1) by field_simp; ring,abs_mul,abs_neg,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left f (by norm_num)
  rw [abs_mul,abs_of_pos lp] at F
  linarith only [F,mul_le_mul_of_nonneg_left pos (abs_nonneg (2/l-2*r))]

namespace Entry
variable (c : Entry p i b) (safe : InBands x.1)
    (near : ‖scale (1/32) x - readPoint p‖ < 5/10^18)
include c near

theorem speed_error :
    |sqLen (x.2 i) / mu i - (sumSq p 1 i:ℝ)/(parameter i:ℝ)| ≤ 1/10^11 := by
  have H := (norm_le_pi_norm _ i).trans_lt ((snd_le _).trans_lt near)
  change ‖(scale (1/32) x).2 i - (readPoint p).2 i‖ < _ at H
  rw [norm_sub_rev] at H
  have v (j : Fin 3) : |(readPoint p).2 i j| ≤ 52 := by
    have E : |(readPoint p).2 i j| ≤ 2 := by
      simpa [readPoint] using (Rat.cast_le (K := ℝ)).mpr (c.velocity j)
    exact E.trans (by norm_num)
  have e := close_squares v H
  have pos : 0 < (parameter i:ℝ) := by linarith only [parameter_pos i]
  rw [← speed_conversion,read_one,← sub_div,abs_div,abs_of_pos pos,div_le_iff₀ pos,abs_sub_comm]
  linarith only [e,parameter_pos i]

include safe

theorem length_error : |2/len (x.1 i) - 2*(b:ℝ)| ≤ 1/10^11 := by
  have H := (norm_le_pi_norm _ i).trans_lt ((fst_le _).trans_lt near)
  change ‖x.1 i - (readPoint p).1 i‖ < _ at H
  obtain ⟨l,u⟩ := (SS9L.bounds safe).1 i
  have p' := Rat.cast_pos (K := ℝ) |>.mpr c.positive
  have b' : (b:ℝ) ≤ 4 := by simpa using (Rat.cast_le (K := ℝ)).mpr c.range
  have e := close_squares (fun j ↦ (coord_length (x.1 i) j).trans
    (by linarith only [u])) H
  have s : |sqLen ((readPoint p).1 i)*(b:ℝ)^2-1| ≤ 1/10^14 := by
    rw [← read_zero]
    simpa using (Rat.cast_le (K := ℝ)).mpr c.reciprocal
  have f := mul_le_mul e (pow_le_pow_left₀ p'.le b' 2) (sq_nonneg _) (by norm_num)
  rw [← abs_of_nonneg (sq_nonneg (b:ℝ)),← abs_mul,sub_mul] at f
  apply SS9.ExtendedAxis.reciprocal (by linarith only [l]) p'
  rw [len_sq]
  exact ((abs_sub_le _ _ _).trans (add_le_add f s)).trans (by norm_num)

theorem true_energy : |alpha i x - (energy p i b:ℝ)| ≤ 1/10^10 := by
  rw [alpha,energy,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,sub_sub_sub_comm]
  exact ((abs_sub _ _).trans (add_le_add (length_error c safe near)
    (speed_error c near))).trans (by norm_num)

end Entry
end SS9.ExtendedAxis
end
end
