/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalPoly
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Substitute t/2 into a polynomial supplied in the short time variable.
The weighted size uses powers of 1/8 before substitution and 1/4 afterwards.
-/

public section
noncomputable section
namespace SJSUScaled
open Polynomial SJSURational

@[expose] def halve : Poly →ₐ[ℚ] Poly := aeval (C (1/2:ℚ)*X)

theorem halve_eq (p : Poly) : halve p = p.comp (C (1/2:ℚ)*X) := by
  rw [halve,aeval_def]
  rfl

theorem halve_C (c : ℚ) : halve (C c) = C c := by rw [halve_eq,C_comp]

theorem halve_eval (p : Poly) (r : ℚ) : (halve p).eval r = p.eval (r/2) := by
  rw [halve_eq,eval_comp,eval_mul,eval_C,eval_X]
  congr 1
  ring

theorem halve_d (p : Poly) : derivative (halve p) = C (1/2:ℚ)*halve (derivative p) := by
  simp only [halve_eq,derivative_comp,derivative_mul,derivative_C,derivative_X,zero_mul,
    zero_add,mul_one]

theorem halve_dd (p : Poly) :
    derivative (derivative (halve p)) = C (1/4:ℚ)*halve (derivative (derivative p)) := by
  rw [halve_d,derivative_C_mul,halve_d,← mul_assoc,← map_mul]
  norm_num

@[expose] def eighth (p : Poly) : ℚ := ∑ k ∈ p.support, |p.coeff k| * (1/8:ℚ)^k

theorem halve_size (p : Poly) : size (halve p) = eighth p := by
  have hs : (halve p).support = p.support := by
    ext k
    rw [mem_support_iff,mem_support_iff,halve_eq,comp_C_mul_X_coeff]
    simp
  rw [size,eighth,hs]
  apply Finset.sum_congr rfl
  intro k _
  rw [halve_eq,comp_C_mul_X_coeff,abs_mul,abs_pow,mul_assoc,← mul_pow]
  norm_num

theorem weight (c : ℚ) (hc : 0 < c) (p : Poly) : size (C c * halve p) = c*eighth p := by
  have hs : (C c * halve p).support = (halve p).support := by
    ext k
    rw [mem_support_iff,mem_support_iff,coeff_C_mul]
    simp [hc.ne']
  rw [← halve_size]
  unfold size
  rw [hs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [coeff_C_mul,abs_mul,abs_of_pos hc,mul_assoc]

end SJSUScaled
end
