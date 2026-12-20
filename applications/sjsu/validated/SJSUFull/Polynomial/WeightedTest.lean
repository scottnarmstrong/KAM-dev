/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.Representation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An alternative test compatible with the program's mixed precision.
Take the sum of magnitudes after weighting each degree by a quarter
to that power. Powers of four clear the denominator. -/
public section
noncomputable section
namespace SJSUPacked
open Set

@[expose] def upperDigits (a : ℤ) := (a+((base/2:ℕ):ℤ))/(base:ℤ)
@[expose] def total : ℕ → ℤ → ℕ
  | 0, _ => 0
  | n+1, p =>
    let q := upperDigits p
    (p-(base:ℤ)*q).natAbs * 4^(n+1) + total n q

@[expose] def weighted (a : ℤ) (n e num den : ℕ) : Bool :=
  decide (total (n+1) a * den ≤ 4^(n+1)*2^e*num)

theorem shift_pack {a : ℤ} {xs : List ℤ} (ha : a.natAbs ≤ threshold) :
    upperDigits (pack (a::xs)) = pack xs := by
  unfold upperDigits
  have eq : pack (a::xs) = a + pack xs * (base:ℤ) := rfl
  have pos : 0 < threshold := by decide +kernel
  have hb : base = 4*threshold := by decide +kernel
  have hh : base/2 = 2*threshold := by decide +kernel
  rw [eq,add_right_comm,Int.add_mul_ediv_right _ _ (by omega)]
  have he : (a+((base/2:ℕ):ℤ))/(base:ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [he,zero_add]

theorem total_step {a : ℤ} {xs : List ℤ} (ha : a.natAbs ≤ threshold) :
    total (xs.length+1) (pack (a::xs)) =
      a.natAbs * 4^(xs.length+1) + total xs.length (pack xs) := by
  rw [total]
  rw [shift_pack ha]
  have he : pack (a::xs) = a+pack xs*(base:ℤ) := rfl
  rw [he,mul_comm (base:ℤ),add_sub_cancel_right]

theorem total_bound {t : ℝ} (ht : |t| ≤ 1/4) {xs : List ℤ} (hh : size xs ≤ threshold) :
    |ev xs t| * 4^xs.length ≤ (total xs.length (pack xs):ℝ) := by
  induction xs with
  | nil => simp [total,ev]
  | cons a xs ih =>
    rw [size] at hh
    have ha := le_trans (Nat.le_add_right _ _) hh
    have hs := le_trans (Nat.le_add_left _ _) hh
    rw [List.length_cons,total_step ha,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat,ev]
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans
    rw [add_mul,abs_mul]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (int_bound (le_refl _)) (by positivity)
    apply le_trans _ (ih hs)
    rw [pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ |ev xs t| * 4^xs.length)]

theorem Code.total_error {f : ℝ → ℝ} {a : ℤ} {n e h num den : ℕ} (u : Code f a n e h)
    (hh : h ≤ threshold) (hd : 0 < den) (test : weighted a n e num den = true)
    {t : ℝ} (ht : |t| ≤ 1/4) :
    |f t| ≤ (num:ℝ)/den := by
  obtain ⟨xs,rfl,hn,hs,rfl⟩ := u
  rw [weighted,decide_eq_true_eq,← hn] at test
  have h₀ : (total xs.length (pack xs):ℝ)*den ≤ 4^xs.length*2^e*num := by exact_mod_cast test
  have hx := (mul_le_mul_of_nonneg_right (total_bound ht (hs.trans hh))
    (Nat.cast_nonneg den)).trans h₀
  rw [actual,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^e)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 4^xs.length)
  convert hx using 1 <;> ring

end SJSUPacked
end
