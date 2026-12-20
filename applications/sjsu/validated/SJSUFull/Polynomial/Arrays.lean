/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.Predicates
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interpretation of the signed coefficient arrays. The sum of
coefficient magnitudes is a convenient upper bound before applying
the packed residual test. Zero terminal coefficients are allowed. -/
public section
noncomputable section
namespace SJSUPacked

@[expose] def ev : List Int → ℝ → ℝ
  | [], _ => 0
  | a::xs, t => a + ev xs t * t

variable (xs ys : List Int) (a : Int) (t : ℝ)

theorem plus_length : (plus xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [plus]
  | cons a xs ih =>
    cases ys with
    | nil => simp [plus]
    | cons b ys => simp only [plus,List.length_cons,ih]; omega

theorem plus_size : size (plus xs ys) ≤ size xs + size ys := by
  induction xs generalizing ys with
  | nil => simp [plus,size]
  | cons a xs ih =>
    cases ys with
    | nil => simp [plus,size]
    | cons b ys =>
      simp only [plus,size]
      have := Int.natAbs_add_le a b
      have := ih ys
      omega

theorem plus_ev : ev (plus xs ys) t = ev xs t + ev ys t := by
  induction xs generalizing ys with
  | nil => simp [plus,ev]
  | cons a xs ih =>
    cases ys with
    | nil => simp [plus,ev]
    | cons b ys => rw [plus,ev,ev,ev,ih,Int.cast_add]; ring

theorem scale_length : (scale a xs).length = xs.length := List.length_map _

theorem scale_size : size (scale a xs) = a.natAbs * size xs := by
  induction xs with
  | nil => simp [scale,size]
  | cons b xs ih =>
    change (a*b).natAbs + size (scale a xs) = a.natAbs * (b.natAbs + size xs)
    rw [Int.natAbs_mul,ih,Nat.mul_add]

theorem scale_ev : ev (scale a xs) t = (a:ℝ) * ev xs t := by
  induction xs with
  | nil => simp [scale,ev]
  | cons b xs ih =>
    change ((a*b:ℤ):ℝ) + ev (scale a xs) t*t = a*((b:ℝ) + ev xs t*t)
    rw [Int.cast_mul,ih]
    ring

theorem conv_length {n m : ℕ} (h : xs.length = n+1) (k : ys.length = m+1) :
    (conv xs ys).length = (n+m)+1 := by
  induction n generalizing xs with
  | zero =>
    match xs with
    | [] => simp at h
    | a::xs =>
      have he : xs = [] := by simpa using h
      rw [he,conv,plus_length,scale_length,conv,k]
      simp
  | succ n ih =>
    match xs with
    | [] => simp at h
    | a::xs =>
      have he : xs.length = n+1 := by simpa using h
      rw [conv,plus_length,scale_length,List.length_cons,ih _ he,k]
      omega

theorem conv_size : size (conv xs ys) ≤ size xs * size ys := by
  induction xs with
  | nil => simp [conv,size]
  | cons x xs ih =>
    rw [conv,size,Nat.add_mul]
    apply (plus_size _ _).trans
    rw [scale_size,size,Int.natAbs_zero,zero_add]
    exact Nat.add_le_add_left ih _

theorem conv_ev : ev (conv xs ys) t = ev xs t * ev ys t := by
  induction xs with
  | nil => simp [conv,ev]
  | cons a xs ih =>
    rw [conv,plus_ev,scale_ev,ev,ev,ih,Int.cast_zero]
    ring

theorem all_size {n bits : ℕ} (h : checked xs n bits = true) :
    xs.length = n+1 ∧ size xs ≤ (n+1)*2^bits := by
  have hh : ∀ l : List Int, (l.all fun a ↦ decide (a.natAbs ≤ 2^bits)) = true →
      size l ≤ l.length*2^bits := by
    intro l
    induction l with
    | nil => simp [size]
    | cons x l ih =>
      rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq,List.length_cons,Nat.succ_mul,size]
      intro he
      have := ih he.2
      have := he.1
      omega
  rw [checked,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1,h.1 ▸ hh xs h.2⟩

end SJSUPacked
end
