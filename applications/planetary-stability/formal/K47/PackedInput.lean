/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47.PackedRead
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Input polynomials, derivatives and endpoint values
-/

@[expose] public section
noncomputable section
namespace K47.Packed
open Polynomial Coeff

/-- Scale the independent variable by the step length h. -/
def poly (h : ℚ) (d : ℕ) : List ℤ → Poly
  | [] => 0
  | z :: l => C ((z:ℚ)/d) + C h⁻¹ * (poly h d l * X)

variable {h : ℚ} {b d j : ℕ}

theorem init (h : ℚ) (d : ℕ) (l : List ℤ) :
    (poly h d l).eval 0 = (head l:ℚ)/d := by
  cases l <;> simp [head,poly]

theorem finish (hh : 0 < h) (d : ℕ) (l : List ℤ) :
    (poly h d l).eval h = (total l:ℚ)/d := by
  induction l with
  | nil => simp [total,poly]
  | cons z l ih =>
    rw [poly,eval_add,eval_C,eval_mul,eval_C,eval_mul,eval_X,ih,total,Int.cast_add,add_div]
    rw [mul_comm _ h,← mul_assoc h⁻¹, inv_mul_cancel₀ hh.ne',one_mul]

theorem weights_poly (h : ℚ) (d j : ℕ) (l : List ℤ) (k : ℕ) :
    poly h d (weights j k l) =
      C (j:ℚ) * (C (k:ℚ) * poly h d l + derivative (poly h d l)*X) := by
  induction l generalizing k with
  | nil => simp [weights,poly]
  | cons z l ih =>
    simp only [weights,poly,ih,derivative_C,derivative_mul,derivative_X,
      Int.cast_mul,Int.cast_natCast,Nat.cast_succ,map_add,map_one]
    rw [show (z:ℚ)*k*j/d = (z:ℚ)/d*k*j by ring,map_mul,map_mul]
    ring

theorem derivative_poly (e : h⁻¹ = (j:ℚ)) (d : ℕ) (l : List ℤ) :
    derivative (poly h d l) = poly h d (deriv j l) := by
  cases l with
  | nil => simp [deriv,poly]
  | cons z l =>
    simp only [deriv,weights_poly,poly,derivative_add,derivative_C,derivative_mul,
      derivative_X,Nat.cast_one,map_one,e]
    ring

theorem prep (b : ℕ) (hh : 0 < h) (hd : 0 < d) (l : List ℤ) :
    Rep b h d (.prep b l) (poly h d l) := by
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  induction l with
  | nil =>
    refine ⟨hd,by simp [poly,Word.prep],?_⟩
    exact fun i ↦ ⟨0,by simp [poly],Nat.zero_le _,fun _ ↦ rfl⟩
  | cons z l ih =>
    refine ⟨hd,?_,?_⟩
    · simp only [poly,eval_add,eval_C,eval_mul,eval_X,Word.prep,Int.cast_add,Int.cast_mul,
        Int.cast_ofNat,Int.cast_natCast]
      rw [add_mul,div_mul_cancel₀ _ hd',← ih.eval]
      congr 1
      calc
        _ = h⁻¹*h*((poly h d l).eval (2*b*h)*d*(2*b)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hh.ne',one_mul]
    rintro (_|i)
    · refine ⟨z,?_,le_max_left _ _,by simp [Word.prep]⟩
      simp only [poly,coeff_add,coeff_C_zero,coeff_C_mul,coeff_mul_X_zero,mul_zero,
        add_zero,pow_zero,mul_one,div_mul_cancel₀ _ hd']
    obtain ⟨u,hu,le,zero⟩ := ih.digit i
    refine ⟨u,?_,le.trans (le_max_right _ _),fun l ↦ zero (Nat.le_of_succ_le_succ l)⟩
    rw [poly,coeff_add,coeff_C_of_ne_zero (Nat.succ_ne_zero i),zero_add,coeff_C_mul,
      coeff_mul_X,pow_succ,← hu]
    calc
      _ = h⁻¹*h*((poly h d l).coeff i*h^i*d) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hh.ne',one_mul]

theorem speed_prep (b : ℕ) (hh : 0 < h) (hd : 0 < d) (e : h⁻¹ = (j:ℚ)) (l : List ℤ) :
    Rep b h d (.prep b (deriv j l)) (derivative (poly h d l)) := by
  rw [derivative_poly e]
  exact prep b hh hd _

theorem accel_prep (b : ℕ) (hh : 0 < h) (hd : 0 < d) (e : h⁻¹ = (j:ℚ)) (l : List ℤ) :
    Rep b h d (.prep b (deriv j (deriv j l))) (derivative (derivative (poly h d l))) := by
  rw [derivative_poly e,derivative_poly e]
  exact prep b hh hd _

end K47.Packed
end
end
