/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Dyadic angle reduction with integer rounding on a decimal grid.
Every approximation is used with a proved absolute error. -/
public section
noncomputable section
namespace SJSUAnalysis.Trig
open Real

@[expose] def scale : ℤ := 10^250
@[expose] def den : ℤ := 10^80
@[expose] def unit : ℝ := 1/(scale:ℝ)
@[expose] def value (x : ℤ) := (x : ℝ)/scale
@[expose] def angle (m : ℤ) := (m : ℝ)/den
@[expose] def small (m : ℤ) : ℤ := m * 5^160 * 10^10
theorem scale_pos : 0 < scale := by decide +kernel
theorem cast_pos : 0 < (scale:ℝ) := by exact_mod_cast scale_pos
theorem unit_pos : 0 < unit := one_div_pos.mpr cast_pos

structure Pair where
  s : ℤ
  c : ℤ
deriving DecidableEq

@[expose] def start (m : ℤ) : Pair :=
  let v := small m
  ⟨v-v^3/(6*scale^2),scale-v^2/(2*scale)⟩

@[expose] def next (z : Pair) : Pair :=
  ⟨(2*z.s*z.c)/scale,(z.c*z.c-z.s*z.s)/scale⟩

@[expose] def run (m : ℤ) : ℕ → Pair
  | 0 => start m
  | n+1 => next (run m n)

@[expose] def Close (z : Pair) (x r : ℝ) : Prop :=
  |sin x-value z.s| ≤ r ∧ |cos x-value z.c| ≤ r

theorem small_eq (m : ℤ) : value (small m) = angle m / 2^160 := by
  norm_num [small,value,angle,scale,den]
  ring

theorem round (a b : ℤ) (hb : 0 < b) :
    |(a:ℝ)/(b:ℝ)/scale - value (a/b)| ≤ unit := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have h₁ : ((a/b:ℤ):ℝ) * b ≤ a := by exact_mod_cast Int.ediv_mul_le a hb.ne'
  have h₂ : (a:ℝ) < (((a/b:ℤ):ℝ) + 1) * b := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self a hb
  rw [value,← sub_div,abs_div,abs_of_pos cast_pos]
  exact div_le_div_of_nonneg_right (by
    rw [abs_le]
    constructor <;> linarith [(le_div_iff₀ hp).mpr h₁,(div_lt_iff₀ hp).mpr h₂]) cast_pos.le

theorem start_s (m : ℤ) :
    |value (small m) - value (small m)^3/6 - value (start m).s| ≤ unit := by
  have h := round (small m^3) (6*scale^2) (by have := scale_pos; positivity)
  simp only [start,value,Int.cast_sub] at *
  push_cast at h
  rw [abs_sub_comm] at h
  convert h using 2
  have hs := cast_pos
  field_simp
  ring

theorem start_c (m : ℤ) :
    |1 - value (small m)^2/2 - value (start m).c| ≤ unit := by
  have h := round (small m^2) (2*scale) (by have := scale_pos; positivity)
  simp only [start,value,Int.cast_sub] at *
  push_cast at h
  rw [abs_sub_comm] at h
  convert h using 2
  have hs := cast_pos
  field_simp
  ring

theorem next_s (z : Pair) : |2*value z.s*value z.c-value (next z).s| ≤ unit := by
  have h := round (2*z.s*z.c) scale scale_pos
  simp only [next,value] at *
  push_cast at h
  convert h using 2
  ring

theorem next_c (z : Pair) : |(value z.c)^2-(value z.s)^2-value (next z).c| ≤ unit := by
  have h := round (z.c*z.c-z.s*z.s) scale scale_pos
  simp only [next,value] at *
  push_cast at h
  convert h using 2
  ring

end SJSUAnalysis.Trig
end
