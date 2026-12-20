/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.Evaluation
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A packed integer represents a rescaled polynomial with a known length
and a bound on the sum of absolute values of its integer coefficients. -/
public section
noncomputable section
namespace SJSUPacked

@[expose] def actual (xs : List Int) (e : Nat) (t : ℝ) : ℝ := ev xs t / 2^e

@[expose] def Code (f : ℝ → ℝ) (p : ℤ) (n e h : ℕ) : Prop :=
  ∃ xs : List Int, pack xs = p ∧ xs.length = n+1 ∧ size xs ≤ h ∧ f = actual xs e

theorem actual_diff (xs : List Int) (e : Nat) (t : ℝ) :
    HasDerivAt (actual xs e) (actual (derivative xs) e t) t :=
  (derivative_ev xs t).div_const _

theorem actual_zero (xs : List Int) (e : Nat) :
    actual xs e 0 = ((xs[0]?.getD 0 : Int):ℝ)/2^e := by rw [actual,ev_zero]

theorem actual_next (xs : List Int) (e : Nat) :
    |actual xs e (1/4) - (next xs:ℝ)/2^e| ≤ 2/2^e := by
  rw [actual,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^e)]
  exact div_le_div_of_nonneg_right (endpoint xs) (by positivity)

namespace Code
variable {f g : ℝ → ℝ} {a b : ℤ} {n m e r h k : ℕ} {xs : List Int}

theorem checked_num (e : ℕ) (u : checked xs n h = true) :
    Code (actual xs e) (pack xs) n e ((n+1)*2^h) :=
  ⟨xs,rfl,(all_size xs u).1,(all_size xs u).2,rfl⟩

theorem checked_d (e : ℕ) (u : checked xs (n+1) h = true) :
    Code (actual (derivative xs) e) (pack (derivative xs)) n e ((n+2)*((n+2)*2^h)) := by
  have hh := all_size xs u
  have hd := derivative_size hh.1
  exact ⟨_,rfl,hd.1,hd.2.trans (Nat.mul_le_mul_left _ hh.2),rfl⟩

theorem checked_dd (e : ℕ) (u : checked xs (n+2) h = true) :
    Code (actual (derivative (derivative xs)) e) (pack (derivative (derivative xs))) n e
      ((n+2)*((n+3)*((n+3)*2^h))) := by
  have hh := all_size xs u
  have hd := derivative_size hh.1
  have hdd := derivative_size hd.1
  exact ⟨_,rfl,hdd.1,hdd.2.trans (Nat.mul_le_mul_left _
    (hd.2.trans (Nat.mul_le_mul_left _ hh.2))),rfl⟩

theorem literal (a : ℤ) (e : ℕ) :
    Code (fun _ ↦ (a:ℝ)/2^e) a 0 e a.natAbs := by
  refine ⟨[a],?_,rfl,?_,?_⟩
  · simp [pack]
  · simp [size]
  funext t
  simp [actual,ev]

theorem cap (u : Code f a n e h) (hh : h ≤ k) : Code f a n e k := by
  obtain ⟨xs,hp,hn,hs,hf⟩ := u
  exact ⟨xs,hp,hn,hs.trans hh,hf⟩

theorem add (u : Code f a n e h) (v : Code g b m e k) :
    Code (fun t ↦ f t + g t) (a+b) (max n m) e (h+k) := by
  obtain ⟨xs,rfl,hn,hs,rfl⟩ := u
  obtain ⟨ys,rfl,hm,ht,rfl⟩ := v
  refine ⟨plus xs ys,pack_plus _ _,?_,(plus_size _ _).trans (Nat.add_le_add hs ht),?_⟩
  · rw [plus_length,hn,hm]; omega
  funext t
  simp only [actual,plus_ev,add_div]

theorem mul (u : Code f a n e h) (v : Code g b m r k) :
    Code (fun t ↦ f t * g t) (a*b) (n+m) (e+r) (h*k) := by
  obtain ⟨xs,rfl,hn,hs,rfl⟩ := u
  obtain ⟨ys,rfl,hm,ht,rfl⟩ := v
  refine ⟨conv xs ys,pack_conv _ _,conv_length _ _ hn hm,
    (conv_size _ _).trans (Nat.mul_le_mul hs ht),?_⟩
  funext t
  simp only [actual,conv_ev,pow_add,div_mul_div_comm]

theorem times (u : Code f a n e h) (b : ℤ) :
    Code (fun t ↦ (b:ℝ)*f t) (b*a) n e (b.natAbs*h) := by
  obtain ⟨xs,rfl,hn,hs,rfl⟩ := u
  refine ⟨scale b xs,pack_scale _ _,?_,?_,?_⟩
  · rw [scale_length,hn]
  · rw [scale_size]; exact Nat.mul_le_mul_left _ hs
  funext t
  rw [actual,actual,scale_ev,mul_div_assoc]

theorem neg (u : Code f a n e h) : Code (fun t ↦ -f t) (-a) n e h := by
  simpa using u.times (-1)

theorem sub (u : Code f a n e h) (v : Code g b m e k) :
    Code (fun t ↦ f t - g t) (a-b) (max n m) e (h+k) := by
  simpa only [sub_eq_add_neg] using u.add v.neg

theorem promote (u : Code f a n e h) (r : ℕ) :
    Code f (a*2^r) n (e+r) (h*2^r) := by
  obtain ⟨xs,rfl,hn,hs,rfl⟩ := u
  refine ⟨scale (2^r) xs,?_,?_,?_,?_⟩
  · rw [pack_scale,mul_comm]
  · rw [scale_length,hn]
  · rw [scale_size,Int.natAbs_pow,show (2:ℤ).natAbs = 2 from rfl,mul_comm]
    exact Nat.mul_le_mul_right _ hs
  funext t
  rw [actual,actual,scale_ev,Int.cast_pow,Int.cast_ofNat,pow_add]
  field_simp

theorem small (u : Code f a n e h) (hh : h ≤ threshold)
    {bits : ℕ} (htop : 2^bits*4^n < threshold)
    (test : bound a n bits = true) {t : ℝ} (ht : |t| ≤ 1/4) :
    |f t| ≤ (n+1 : ℝ)*2^bits/2^e := by
  obtain ⟨xs,rfl,hn,hs,rfl⟩ := u
  have hx := fits_of_size xs hn (hs.trans hh) (by decide : 0 < 4) htop
  have hg := uniform (lanesSound hn (by decide) hx test) ht
  rw [hn] at hg
  push_cast at hg
  rw [actual,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^e)]
  exact div_le_div_of_nonneg_right hg (by positivity)

theorem error (u : Code f a n e h) (hh : h ≤ threshold)
    (bits : ℕ) (he : bits ≤ e) (htop : 2^(e-bits)*4^n < threshold)
    (test : bound a n (e-bits) = true) {t : ℝ} (ht : |t| ≤ 1/4) :
    |f t| ≤ (n+1 : ℝ)/2^bits := by
  apply (u.small hh htop test ht).trans_eq
  have ee : (2:ℝ)^e = 2^(e-bits)*2^bits := by rw [← pow_add,Nat.sub_add_cancel he]
  rw [ee]
  field_simp

end Code
end SJSUPacked
end
