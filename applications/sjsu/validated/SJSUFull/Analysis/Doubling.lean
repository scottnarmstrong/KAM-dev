/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Trig
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Propagation of the rounding and truncation errors through 160 doublings. -/
public section
noncomputable section
namespace SJSUAnalysis.Trig
open Real

theorem chain {a b c u v : ℝ} (h : |a-b| ≤ u) (k : |b-c| ≤ v) :
    |a-c| ≤ u+v := (abs_sub_le a b c).trans (add_le_add h k)

theorem product {x y a b r : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hu : |x-a| ≤ r) (hv : |y-b| ≤ r) (hr : r ≤ 1/4) :
    |x*y-a*b| ≤ 9/4*r := by
  have hb : |b| ≤ 5/4 := by
    have := abs_sub_le b y 0
    rw [sub_zero,sub_zero,abs_sub_comm b y] at this
    linarith
  rw [show x*y-a*b = x*(y-b)+(x-a)*b by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have nn := (abs_nonneg _).trans hu
  linarith [mul_le_mul hx hv (abs_nonneg _) zero_le_one,
    mul_le_mul hu hb (abs_nonneg _) nn]

theorem double {z : Pair} {x r : ℝ} (h : Close z x r)
    (hr : r ≤ 1/4) (hu : 2*unit ≤ r) :
    Close (next z) (2*x) (5*r) := by
  have hs := abs_sin_le_one x
  have hc := abs_cos_le_one x
  constructor
  · have hp := product hs hc h.1 h.2 hr
    rw [sin_two_mul, mul_assoc]
    apply (chain (b := 2*value z.s*value z.c) (u := 9/2*r) _ (next_s z)).trans (by linarith)
    rw [mul_assoc, ← mul_sub, abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  · have h₁ := product hc hc h.2 h.2 hr
    have h₂ := product hs hs h.1 h.1 hr
    apply (chain (b := (value z.c)^2-(value z.s)^2) (u := 9/2*r) _ (next_c z)).trans (by linarith)
    rw [cos_two_mul',show cos x ^ 2 - sin x ^ 2 - (value z.c ^ 2 - value z.s ^ 2) =
      (cos x*cos x-value z.c*value z.c)-(sin x*sin x-value z.s*value z.s) by ring]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

@[expose] def err (n : ℕ) : ℝ := 5^n/10^188

theorem start_close {m : ℤ} (hm : |angle m| ≤ 8) :
    Close (start m) (value (small m)) (err 0) := by
  have hh : |value (small m)| ≤ (8:ℝ)/2^160 := by
    rw [small_eq,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2^160)]
    exact div_le_div_of_nonneg_right hm (by norm_num)
  have he := hh.trans (by norm_num : (8:ℝ)/2^160 ≤ 1)
  constructor
  · apply (chain (sin_bound he) (start_s m)).trans
    have h := pow_le_pow_left₀ (abs_nonneg _) hh 5
    apply (add_le_add_left (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 100)) _).trans
    norm_num [unit,scale,err]
  · apply (chain (cos_bound he) (start_c m)).trans
    have h := pow_le_pow_left₀ (abs_nonneg _) hh 4
    exact (add_le_add (mul_le_mul_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 5/96))
      (le_refl unit)).trans (by norm_num [unit,scale,err])

theorem approx {m : ℤ} (hm : |angle m| ≤ 8) (n : ℕ) (hn : n ≤ 160) :
    Close (run m n) (2^n*value (small m)) (err n) := by
  induction n with
  | zero => simpa [run] using start_close hm
  | succ n ih =>
    have hu : 2*unit ≤ err n := by
      have hh := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5) (n := n)
      exact le_trans (by norm_num [unit,scale] : 2*unit ≤ (1:ℝ)/10^188)
        (div_le_div_of_nonneg_right hh (by norm_num))
    have hr : err n ≤ 1/4 := by
      have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) (Nat.le_of_succ_le hn)
      exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 10^188)).trans (by norm_num)
    rw [run,pow_succ',mul_assoc,show err (n+1) = 5*err n by rw [err,err,pow_succ',mul_div_assoc]]
    exact double (ih (Nat.le_of_succ_le hn)) hr hu

theorem accurate {m : ℤ} (hm : |angle m| ≤ 8) :
    Close (run m 160) (angle m) (1/10^76) := by
  have h := approx hm 160 le_rfl
  rw [small_eq,mul_div_cancel₀ _ (by norm_num : (2:ℝ)^160 ≠ 0)] at h
  have h' : err 160 ≤ 1/10^76 := by norm_num [err]
  exact ⟨h.1.trans h',h.2.trans h'⟩

end SJSUAnalysis.Trig
end
