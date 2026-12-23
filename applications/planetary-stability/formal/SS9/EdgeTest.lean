/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Weight
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The force tests for a single relative position, expressed in rational arithmetic. -/
@[expose] public section
noncomputable section
namespace SS9.Coeff
open SS9.Edge Polynomial Set

def lower (h : ℚ) (p : Poly) : ℚ := p.eval 0 - size h (p-C (p.eval 0))

theorem lower_le (p : Poly) {t : ℝ} {h : ℚ} (ht : t ∈ Icc 0 (h:ℝ)) :
    (lower h p:ℝ) ≤ value t p := by
  have H := (abs_le.mp (size_bound (p-C (p.eval 0)) ht)).1
  rw [show value t (p-C (p.eval 0)) = value t p - (p.eval 0:ℚ) by
    rw [value,map_sub,aeval_C]; rfl] at H
  rw [lower,Rat.cast_sub]
  linarith only [H]

structure Tidal where
  W : Poly
  J : Fin 3 → Fin 3 → Poly

def num (x : Line 3) (i j : Fin 3) : Poly :=
  (if i = j then square x else 0) - 3*x i*x j

theorem num_value (x : Line 3) (i j : Fin 3) (t : ℝ) :
    value t (num x i j) = numerator (atLine x t) i j := by
  unfold num numerator
  have H := value_square (t := t) x
  split <;> simp only [atLine, value, map_sub, map_mul, map_ofNat, map_zero] at *
  rw [H]

/-- All arithmetic in these hypotheses uses coefficients in ℚ. -/
structure EdgeTest (x : Line 3) (a : Tidal) (h m L e δ : ℚ) : Prop where
  distance : L ≤ lower h (square x)
  weight : 0 ≤ lower h a.W
  radial : size h ((square x)^3 * a.W^2 - C (m^2)) ≤ e*m*lower h (square x)
  tidal : ∀ i j, size h (square x * a.J i j - num x i j * a.W) ≤
    (δ-40*e)*lower h (square x)

def direct (a : Tidal) (x : Line 3) : Line 3 := fun i ↦ a.W*x i

def action (a : Tidal) (u : Line 3) : Line 3 := fun i ↦ ∑ j, a.J i j*u j

variable {x : Line 3} {a : Tidal} {h m L e δ : ℚ} {t : ℝ}
namespace EdgeTest
variable (c : EdgeTest x a h m L e δ) (ht : t ∈ Icc 0 (h:ℝ))
include c ht

theorem separation : (L:ℝ) ≤ sqLen (atLine x t) := by
  rw [← value_square]
  exact ((Rat.cast_le (K := ℝ)).mpr c.distance).trans (lower_le _ ht)

variable (hL : 1/100 ≤ L)
include hL

theorem length : 1/10 ≤ len (atLine x t) := by
  apply le_of_sq_le_sq _ (len_nonneg _)
  rw [len_sq]
  have h : (1:ℝ)/100 ≤ L := by simpa using (Rat.cast_le (K := ℝ)).mpr hL
  exact (le_trans (by norm_num) h).trans (c.separation ht)

variable (hm : 0 < m) (he : 0 ≤ e)
include hm he

theorem weight_bound :
    |(m:ℝ)/len (atLine x t)^3-value t a.W| * len (atLine x t) ≤ (e:ℝ) := by
  have p := c.length ht hL
  have m' : 0 < (m:ℝ) := by exact_mod_cast hm
  have e' : 0 ≤ (e:ℝ) := by exact_mod_cast he
  apply weight_error (by linarith only [p]) m'
  · exact (show 0 ≤ (lower h a.W:ℝ) by exact_mod_cast c.weight).trans (lower_le _ ht)
  · have a₀ := (size_bound _ ht).trans ((Rat.cast_le (K := ℝ)).mpr c.radial)
    have D := lower_le (square x) ht
    rw [value_square, ← len_sq] at D
    refine le_trans (b := ((e:ℝ)*m)*(lower h (square x):ℝ)) ?_
      (mul_le_mul_of_nonneg_left D (by positivity))
    rw [len_sq, ← value_square]
    simpa only [value,map_sub,map_mul,map_pow,aeval_C,Rat.cast_pow,Rat.cast_mul,
      show (algebraMap ℚ ℝ m) = (m:ℝ) from rfl] using a₀

theorem force :
    ‖gravity m (atLine x t) - atLine (direct a x) t‖ ≤ (e:ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by exact_mod_cast he : 0 ≤ (e:ℝ))).mpr
  intro i
  have s := (mul_le_mul_of_nonneg_left (coord_length (atLine x t) i)
    (abs_nonneg ((m:ℝ)/len (atLine x t)^3 - value t a.W))).trans (c.weight_bound ht hL hm he)
  rw [← abs_mul, sub_mul] at s
  rw [Real.norm_eq_abs]
  exact (show |(m:ℝ)/len (atLine x t)^3 * atLine x t i - value t (a.W*x i)| ≤ (e:ℝ) by
    simpa only [value,map_mul, atLine] using s)

theorem entry (hj : 40*e ≤ δ) (i j : Fin 3) :
    |(m:ℝ)/len (atLine x t)^5 * numerator (atLine x t) i j - value t (a.J i j)| ≤ (δ:ℝ) := by
  apply tidal_error (c.length ht hL) (numerator_bound _ _ _) (c.weight_bound ht hL hm he)
  have a₀ := (size_bound _ ht).trans ((Rat.cast_le (K := ℝ)).mpr (c.tidal i j))
  have D := lower_le (square x) ht
  rw [value_square, ← len_sq] at D
  have pos : 0 ≤ (δ:ℝ)-40*e := sub_nonneg.mpr (by exact_mod_cast hj)
  refine le_trans (b := ((δ:ℝ)-40*e)*(lower h (square x):ℝ)) ?_
    (mul_le_mul_of_nonneg_left D pos)
  rw [len_sq, ← value_square, ← num_value]
  simpa only [value,map_sub,map_mul,Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat] using a₀

theorem jacobian (hj : 40*e ≤ δ) (u : Line 3) :
    ‖jac m (atLine x t) (atLine u t) - atLine (action a u) t‖ ≤ 3*(δ:ℝ)*‖atLine u t‖ := by
  have pos : 0 ≤ δ := (by positivity : 0 ≤ 40*e).trans hj
  have H := tidal_operator (show 0 ≤ (δ:ℝ) by exact_mod_cast pos) (c.entry ht hL hm he hj)
    (v := atLine u t)
  have eq : atLine (action a u) t = fun i ↦ ∑ j, value t (a.J i j) * atLine u t j := by
    funext i
    simp only [atLine, action, value, map_sum, map_mul]
  rw [eq]
  exact H

end EdgeTest
end SS9.Coeff
end
end
