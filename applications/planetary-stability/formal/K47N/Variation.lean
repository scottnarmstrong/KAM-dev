/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47.PackedInput
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# An exact coefficient bound from the derivative of the radial residual

All polynomials here have independent variable t/h and integer
coefficients viewed as rationals. The norm is the sum of absolute
coefficients. The derivative controls all but the constant term.
-/
@[expose] public section
noncomputable section
namespace K47N.Variation
open Polynomial K47.Packed K47.Coeff

private theorem range (p : Poly) {n : ℕ} (h : p.natDegree < n) :
    size 1 p = ∑ i ∈ Finset.range n, |p.coeff i| := by
  have sub : p.support ⊆ Finset.range n :=
    fun _ hi ↦ Finset.mem_range.mpr
      (lt_of_le_of_lt (le_natDegree_of_ne_zero (mem_support_iff.mp hi)) h)
  simpa only [one_pow,mul_one] using size_range (h := 1) sub

theorem nonnegative (p : Poly) : 0 ≤ size 1 p := by
  unfold size
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

theorem add (p q : Poly) : size 1 (p+q) ≤ size 1 p + size 1 q := by
  let n := (p+q).natDegree + p.natDegree + q.natDegree + 1
  rw [range (p+q) (show (p+q).natDegree < n by unfold n;omega),
    range p (show p.natDegree < n by unfold n;omega),
    range q (show q.natDegree < n by unfold n;omega),← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by rw [coeff_add];exact abs_add_le ..

theorem sum {α : Type} (s : Finset α) (f : α → Poly) :
    size 1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, size 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [size]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (add _ _).trans (add_le_add le_rfl ih)

theorem constant (z : ℚ) (p : Poly) : size 1 (C z * p) = |z| * size 1 p := by
  let n := (C z*p).natDegree + p.natDegree + 1
  rw [range _ (show (C z*p).natDegree < n by unfold n;omega),
    range p (show p.natDegree < n by unfold n;omega),Finset.mul_sum]
  simp only [coeff_C_mul,abs_mul]

theorem shift (p : Poly) : size 1 (X*p) = size 1 p := by
  let n := (X*p).natDegree + p.natDegree + 1
  rw [range _ (show (X*p).natDegree < n+1 by unfold n;omega),
    range p (show p.natDegree < n by unfold n;omega),Finset.sum_range_succ']
  simp [coeff_X_mul]

theorem shifted (p : Poly) (k : ℕ) : size 1 (X^k*p) = size 1 p := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_assoc,shift,ih]

theorem mult (p q : Poly) : size 1 (p*q) ≤ size 1 p * size 1 q := by
  calc
    _ = size 1 (∑ i ∈ p.support, (C (p.coeff i) * X^i)*q) := by
      rw [← Finset.sum_mul,← as_sum_support_C_mul_X_pow]
    _ ≤ _ := (sum _ _).trans (le_of_eq (by
      simp only [mul_assoc,constant,shifted]
      unfold size
      simp only [one_pow,mul_one,Finset.sum_mul]))

theorem by_derivative (p : Poly) :
    size 1 p ≤ |p.eval 0| + size 1 (derivative p) := by
  let n := p.natDegree + (derivative p).natDegree + 1
  rw [range p (show p.natDegree < n+1 by unfold n;omega),
    range _ (show (derivative p).natDegree < n by unfold n;omega),
    Finset.sum_range_succ',coeff_zero_eq_eval_zero,add_comm]
  apply add_le_add le_rfl
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [coeff_derivative,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (i:ℚ)+1)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by simp)

def residual (s w : Poly) (c a : ℚ) := C c * (s^3*w^2) - C a

def slope (s w : Poly) := C 3*(derivative s*w) + C 2*(s*derivative w)

theorem identity (s w : Poly) (c a : ℚ) :
    derivative (residual s w c a) = C c * ((s*s*w)*slope s w) := by
  simp only [residual,slope,map_sub,derivative_C,sub_zero,
    derivative_mul,derivative_pow]
  norm_num only [Nat.cast_ofNat,Nat.reduceSub]
  ring

theorem bound (s w : Poly) (c a : ℚ) :
    size 1 (residual s w c a) ≤ |c * (s.eval 0^3 * w.eval 0^2) - a| +
      size 1 s ^ 2 * size 1 w * size 1 (slope s w) * |c| := by
  apply (by_derivative _).trans
  rw [identity,constant]
  have atZero : (residual s w c a).eval 0 = c * (s.eval 0^3 * w.eval 0^2) - a := by
    simp [residual]
  rw [atZero,mul_comm |c|,pow_two (size 1 s)]
  apply add_le_add le_rfl
  refine mul_le_mul_of_nonneg_right ((mult _ _).trans ?_) (abs_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (nonnegative _)
  exact (mult _ _).trans (mul_le_mul_of_nonneg_right (mult _ _) (nonnegative _))

end K47N.Variation
end
end
