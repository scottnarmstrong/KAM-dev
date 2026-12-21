/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Basis.Charge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Only the positive quadratic term, the local displacement restriction and
the uniform matrix limits of the first variation argument are retained.
The factors b and c apply at the left and right ends, respectively.
-/

public section
noncomputable section
namespace SJSUBasis.Radius

structure Trial where
  g : ℝ
  b : ℕ → ℝ
  c : ℕ → ℝ
  r : ℕ → ℝ

namespace Trial

@[expose] def size (x : Trial) : ℝ := x.g / 10^15

@[expose] def level (x : Trial) (i : ℕ) : ℝ := x.r i / x.size

@[expose] def cost (x : Trial) (i : ℕ) : ℝ :=
  (64/135) * x.size * (x.b i)^2 * x.c i

@[expose] def weight (x : Trial) (i : ℕ) : ℝ := min (x.cost i) (1/125)

structure Admissible (x : Trial) : Prop where
  initial : x.size ≤ x.r 0
  bMin : ∀ i < 4000000, 1/12000000 ≤ x.b i
  bMax : ∀ i < 4000000, x.b i ≤ 6
  cPos : ∀ i < 4000000, 0 ≤ x.c i
  tube : ∀ i < 4000000, x.b i * x.r i ≤ 3/400
  advance : ∀ i < 4000000,
    x.r i + (64/135) * (x.b i)^2 * x.c i * (x.r i)^2 ≤ x.r (i+1)

variable {x : Trial} {i : ℕ}

theorem size_pos (h : 100000 ≤ x.g) : 0 < x.size := by
  unfold size
  linarith

theorem cost_nonneg (h : Admissible x) (hg : 100000 ≤ x.g) (hi : i < 4000000) :
    0 ≤ x.cost i := by
  have hc := h.cPos i hi
  have hs := size_pos hg
  unfold cost
  positivity

theorem level_cap (h : Admissible x) (hg : 100000 ≤ x.g) (hi : i < 4000000) :
    x.level i ≤ 9 * 10^14 := by
  apply (div_le_iff₀ (size_pos hg)).mpr
  have h1 : x.r i ≤ 90000 := by
    by_contra! h2
    have h3 := mul_le_mul_of_nonneg_right (h.bMin i hi) (show 0 ≤ x.r i by linarith)
    linarith [h.tube i hi]
  unfold size
  linarith

theorem moves (h : Admissible x) (hg : 100000 ≤ x.g) (hi : i < 4000000) :
    x.level i + x.weight i * x.level i ^ 2 ≤ x.level (i+1) := by
  have hp := size_pos hg
  calc
    _ ≤ x.level i + x.cost i * x.level i ^ 2 :=
      add_le_add_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) _
    _ = (x.r i + (64/135) * x.b i ^ 2 * x.c i * x.r i ^ 2) / x.size := by
      unfold level cost
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (h.advance i hi) hp.le

open Finset in
theorem upper (h : Admissible x) (hg : 100000 ≤ x.g) :
    ∑ i ∈ range 3999999, x.weight i ≤ 33/25 := by
  apply total x.level
  · exact (one_le_div (size_pos hg)).mpr h.initial
  · exact level_cap h hg (by decide)
  · intro j hj
    have hj' : j < 4000000 := by omega
    exact ⟨le_min (cost_nonneg h hg hj') (by norm_num), min_le_right _ _, moves h hg hj'⟩

end Trial
end SJSUBasis.Radius
end
