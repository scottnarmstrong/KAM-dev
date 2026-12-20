/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.Arrays
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Derivatives, magnitudes on the interval and a rounded Horner evaluation. -/
public section
noncomputable section
namespace SJSUPacked
variable {xs : List Int} {t : ℝ} {a : Int} {cap : Nat}

theorem int_bound (h : a.natAbs ≤ cap) : |(a:ℝ)| ≤ cap := by
  have hh : (a.natAbs : ℝ) ≤ cap := by exact_mod_cast h
  simpa using hh

theorem uniform (h : within cap 4 xs) (ht : |t| ≤ 1/4) :
    |ev xs t| ≤ (xs.length : ℝ)*cap := by
  induction xs generalizing cap with
  | nil => simp [ev]
  | cons a xs ih =>
    rw [within] at h
    rw [ev,List.length_cons,Nat.cast_add,Nat.cast_one]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hx := ih h.2
    have hh := mul_le_mul hx ht (abs_nonneg _) ((abs_nonneg _).trans hx)
    push_cast at hh
    linarith only [int_bound h.1,hh]

theorem geometric (h : within cap 1 xs) (ht : |t| ≤ 1/4) :
    |ev xs t| ≤ 4/3*cap := by
  induction xs with
  | nil => simp [ev]
  | cons a xs ih =>
    rw [within,Nat.mul_one] at h
    rw [ev]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have hx := ih h.2
    linarith only [int_bound h.1,mul_le_mul hx ht (abs_nonneg _) ((abs_nonneg _).trans hx)]

theorem ev_zero (xs : List Int) : ev xs 0 = ((xs[0]?.getD 0 : Int):ℝ) := by
  cases xs <;> simp [ev]

theorem zero_geometric (h : within cap 1 xs) (h0 : ev xs 0 = 0)
    (ht : |t| ≤ 1/4) : |ev xs t| ≤ (cap:ℝ)/3 := by
  cases xs with
  | nil => simp [ev]; positivity
  | cons a xs =>
    rw [within,Nat.mul_one] at h
    simp only [ev,mul_zero,add_zero] at h0
    rw [ev,h0,zero_add,abs_mul]
    have hx := geometric h.2 ht
    linarith only [mul_le_mul hx ht (abs_nonneg _) ((abs_nonneg _).trans hx)]

theorem diff_size (xs : List Int) (n : ℕ) :
    size (diffAux n xs) ≤ (n + xs.length)*size xs := by
  induction xs generalizing n with
  | nil => simp [size,diffAux]
  | cons a xs ih =>
    rw [diffAux,size,size,List.length_cons,Nat.mul_add,Int.natAbs_mul,Int.natAbs_natCast]
    apply Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    rw [← Nat.cast_one (R := Int),← Nat.cast_add,show n + (xs.length+1) = n+1+xs.length by omega]
    exact ih _

theorem diff_len (xs : List Int) (a : Int) : (diffAux a xs).length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons b xs ih => rw [diffAux,List.length_cons,List.length_cons,ih]

theorem derivative_size {n : ℕ} (h : xs.length = n+1) :
    (derivative xs).length = n ∧ size (derivative xs) ≤ (n+1)*size xs := by
  match xs with
  | [] => simp at h
  | a::xs =>
    have hx : xs.length = n := by simpa using h
    change (diffAux 1 xs).length = n ∧ size (diffAux 1 xs) ≤ _
    rw [diff_len,hx]
    have hh := diff_size xs 1
    rw [Nat.cast_one,hx,add_comm 1] at hh
    exact ⟨rfl,hh.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))⟩

theorem diff_formula (xs : List Int) (a : Int) (t : ℝ) :
    ev (diffAux a xs) t = (a:ℝ)*ev xs t + ev (derivative xs) t*t := by
  induction xs generalizing a with
  | nil => simp [ev,diffAux,derivative]
  | cons b xs ih =>
    rw [diffAux,ev,ev,ih]
    change ((a*b:ℤ):ℝ) + _ = _ + ev (diffAux 1 xs) t*t
    rw [ih,Int.cast_add,Int.cast_one,Int.cast_mul]
    ring

theorem derivative_ev (xs : List Int) (t : ℝ) :
    HasDerivAt (ev xs) (ev (derivative xs) t) t := by
  induction xs with
  | nil => simpa [ev,derivative,diffAux] using hasDerivAt_const t (0:ℝ)
  | cons a xs ih =>
    change HasDerivAt (fun s : ℝ ↦ (a:ℝ) + ev xs s*s) (ev (diffAux 1 xs) t) t
    rw [diff_formula,Int.cast_one,one_mul,add_comm]
    simpa using ((ih.mul (hasDerivAt_id' t)).const_add (a:ℝ))

theorem quarter (a : ℤ) : |(a:ℝ)/4 - ((a/4:ℤ):ℝ)| ≤ 1 := by
  have h₁ : ((a/4:ℤ):ℝ)*4 ≤ a := by exact_mod_cast Int.ediv_mul_le a (by decide : (4:ℤ) ≠ 0)
  have h₂ : (a:ℝ) < (((a/4:ℤ):ℝ)+1)*4 := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self a (by decide : (0:ℤ) < 4)
  rw [abs_le]
  constructor <;> linarith

theorem endpoint (xs : List Int) : |ev xs (1/4) - (next xs:ℝ)| ≤ 2 := by
  induction xs with
  | nil => norm_num [ev,next]
  | cons a xs ih =>
    change |(a:ℝ) + ev xs (1/4)*(1/4) - ((a+next xs/4:ℤ):ℝ)| ≤ 2
    rw [Int.cast_add,add_sub_add_left_eq_sub]
    have hh := quarter (next xs)
    rw [abs_le] at ih hh ⊢
    constructor <;> linarith

end SJSUPacked
end
