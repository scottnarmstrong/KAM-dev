/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.Representation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Test the exact rational endpoint. Rounding the velocity rows need not
commute with time reversal. Either choice of directed rounding is allowed.
-/
public section
noncomputable section
namespace SJSUPacked

@[expose] def accumulate (p a : ℤ) := 4*p+a
@[expose] def atFourth (c : List ℤ) := 4*c.foldl accumulate 0

@[expose] def matchesEnd (c : List ℤ) (z : ℤ) :=
  decide (|(atFourth c - z*4^c.length : ℤ)| ≤ 2*4^c.length)

@[expose] def linked (c : List ℤ) (n bits : ℕ) (a b u v : ℤ) : Bool :=
  checked c n bits && (c[0]? == some a) && (c[1]? == some b) &&
    matchesEnd c u && matchesEnd (derivative c) v

theorem accumulated (p : ℤ) (c : List ℤ) :
    ((c.foldl accumulate p:ℤ):ℝ) = 4^c.length*((p:ℝ) + ev c (1/4)/4) := by
  induction c generalizing p with
  | nil => simp [ev]
  | cons a xs ih =>
    rw [List.foldl_cons,ih,List.length_cons,pow_succ,ev,accumulate,Int.cast_add,Int.cast_mul,
      Int.cast_ofNat]
    ring

theorem fourth (c : List ℤ) : (atFourth c:ℝ) = 4^c.length * ev c (1/4) := by
  rw [atFourth,Int.cast_mul,Int.cast_ofNat,accumulated,Int.cast_zero]
  ring

theorem end_error {c : List ℤ} {z : ℤ} (h : matchesEnd c z = true) :
    |ev c (1/4) - (z:ℝ)| ≤ 2 := by
  rw [matchesEnd,decide_eq_true_eq] at h
  have hh : |(atFourth c:ℝ) - z*4^c.length| ≤ 2*4^c.length := by exact_mod_cast h
  rw [fourth,mul_comm (z:ℝ),← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (4:ℝ)^c.length),
    mul_comm 2] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

theorem read_end {c : List ℤ} {z : ℤ} (h : matchesEnd c z = true) (e : ℕ) :
    |actual c e (1/4) - (z:ℝ)/2^e| ≤ 2/2^e := by
  rw [actual,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^e)]
  exact div_le_div_of_nonneg_right (end_error h) (by positivity)

end SJSUPacked
end
