/-
Copyright (c) 2026. All rights reserved.
-/
module
public import K47N.Layout
import Mathlib.Tactic.Ring

/-!
# Multiplication of each packed digit by its index
-/

@[expose] public section
namespace K47N.Spread
open K47.Packed

def shift (f : ℕ → ℕ) (i : ℕ) := f (i+1)

theorem place_next (n q : ℕ) (f : ℕ → ℕ) :
    place (n+1) q f = f 0 + 2^q*place n q (shift f) := by
  unfold place layout
  rw [series_succ]
  simp only [shift,mul_zero,pow_zero,mul_one,Nat.mul_succ,pow_add]
  rw [mul_comm (2^q),series_mul]
  simp only [mul_assoc]

theorem place_zero (q : ℕ) (f : ℕ → ℕ) : place 0 q f = 0 := rfl

theorem place_div {n q : ℕ} {f : ℕ → ℕ} (h : f 0 < 2^q) :
    place (n+1) q f >>> q = place n q (shift f) := by
  rw [Nat.shiftRight_eq_div_pow,place_next,Nat.add_mul_div_left _ _ (Nat.two_pow_pos q),
    Nat.div_eq_of_lt h,zero_add]

theorem place_and {n q : ℕ} {f : ℕ → ℕ} (h : f 0 < 2^q) :
    place (n+1) q f &&& (2^q-1) = f 0 := by
  rw [Nat.and_two_pow_sub_one_eq_mod,place_next,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem baseline_eq {q : ℕ} (p : 0 < q) (n b : ℕ) :
    baseline n q b = place n q (fun _ ↦ b) := by
  have large := Nat.one_lt_two_pow p.ne'
  unfold baseline
  induction n with
  | zero => simp [Digits.ones,place_zero]
  | succ n ih =>
    rw [Digits.ones_next large,place_next]
    change b * (1+2^q*Digits.ones (2^q) n) = b + 2^q*place n q (fun _ ↦ b)
    rw [← ih]
    ring

theorem sum_mod {q n : ℕ} (hq : 1 < 2^q) (f : ℕ → ℕ) :
    place n q f % (2^q-1) = series f n % (2^q-1) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have e (x : ℕ) : f 0 + 2^q*x = f 0 + x + (2^q-1)*x := by
      conv_lhs =>
        arg 2
        lhs
        rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2^q)]
      ring
    rw [place_next,e,Nat.add_mul_mod_self_left,series_succ f,
      ← Nat.add_mod_mod,ih,Nat.add_mod_mod]
    rfl

def digits (b : ℕ) (x : ℤ) : ℕ → ℕ
  | 0 => Digits.byte b x
  | i+1 => digits b (high b x) i

theorem bounded {q b : ℕ} (width : 2*b = 2^q) (x : ℤ) (i : ℕ) : digits b x i < 2^q := by
  have pb : 0 < b := by have := Nat.two_pow_pos q; omega
  induction i generalizing x with
  | zero => rw [digits,← width]; exact (Digits.byte_bounds pb x).1
  | succ i ih => exact ih _

theorem digits_zero {b : ℕ} (p : 0 < b) (x : ℤ) :
    (digits b x 0:ℤ) - b = low b x := (Digits.byte_bounds p x).2

theorem input_eq {p : ℕ} (hp : 0 < p) (n : ℕ) (x : ℤ) :
    input n p x = place n p (digits (2^(p-1)) x) := by
  let b := 2^(p-1)
  have pb : 0 < b := Nat.two_pow_pos _
  have width : 2*b = 2^p := by unfold b;rw [← pow_succ',Nat.sub_add_cancel hp]
  have first : input n p x = Digits.biased b n x := by
    simp only [input,Digits.biased,width,Nat.cast_mul,b]
  rw [first]
  change Digits.biased b n x = place n p (digits b x)
  clear first
  induction n generalizing x with
  | zero => simp [Digits.biased,place_zero]
  | succ n ih =>
    rw [Digits.biased_next pb,place_next,ih,width]
    rfl

theorem weight_eq {n q : ℕ} (d : ℕ) {f : ℕ → ℕ} (h : ∀ i < n, f i < 2^q) :
    weight n q d (place n q f) = place n q (fun i ↦ i/d%2*d*f i) := by
  have g : ∀ i : ℕ, q + q*i ≤ q*(i+1) := by intro i;rw [Nat.mul_succ,Nat.add_comm]
  unfold weight stripe place
  rw [pick d g h,layout_mul]
  apply layout_congr
  intro i _
  unfold select
  by_cases e : i/d%2 = 1
  · simp [e,mul_comm]
  · simp [show i/d%2 = 0 by omega]

def weighted (f : ℕ → ℕ) (i : ℕ) := i * f i

theorem moment_eq {n q : ℕ} {f : ℕ → ℕ} (len : n ≤ 64) (lt : ∀ i < n, f i < 2^q) :
    moment n q (place n q f) = place n q (weighted f) := by
  simp only [moment,weight_eq _ lt]
  unfold place
  simp only [layout_add]
  apply layout_congr
  intro i hi
  simp only [weighted,← add_mul]
  congr 1
  omega

def second (f : ℕ → ℕ) (i : ℕ) := i*(i-1)*f i

theorem second_eq (n q : ℕ) (f : ℕ → ℕ) :
    place n q (weighted (weighted f)) - place n q (weighted f) = place n q (second f) := by
  suffices place n q (weighted (weighted f)) = place n q (second f) + place n q (weighted f) by
    rw [this,Nat.add_sub_cancel]
  unfold place
  rw [layout_add]
  apply layout_congr
  intro i _
  simp only [second,weighted,← mul_assoc,← add_mul]
  cases i with
  | zero => rfl
  | succ i => rw [Nat.succ_sub_one,Nat.mul_succ]

theorem second_down (n q : ℕ) (f : ℕ → ℕ) :
    place (n+2) q (second f) >>> (q+q) = place n q (shift (shift (second f))) := by
  have a : second f 0 < 2^q := by simp [second]
  have b : shift (second f) 0 < 2^q := by simp [shift,second]
  rw [Nat.shiftRight_add,place_div a,place_div b]

theorem adjust_eq (n q b : ℕ) :
    adjust n q b = place n q (second (fun _ ↦ b)) := by
  simp only [adjust,place,layout,second,Nat.shiftLeft_eq,mul_assoc]

end K47N.Spread
end
