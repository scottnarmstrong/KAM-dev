/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shear.Accumulation
public import SJSUFull.Basis.Paired
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A necessary part of the linear argument, with any initial basis. The
positive quadratic term is retained even if the arithmetic is perfect.
-/

public section
noncomputable section
namespace SJSUShear
open SJSUBasis.Radius Finset

/-- At step i, b bounds the frame on the left and c the inverse on the right.
The initial inverse has bound g. The tolerated displacement here is relaxed. -/
structure Progress (x : Trial) (T : ℕ) (ρ : ℝ) : Prop where
  inverse : 1/6 ≤ x.g
  initial : ρ * x.g ≤ x.r 0
  bMin : ∀ i < 4*T, 1/(12*T:ℝ) ≤ x.b i
  cPos : ∀ i < 4*T, 0 ≤ x.c i
  tube : ∀ i < 4*T, x.b i * x.r i ≤ 1
  advance : ∀ i < 4*T,
    x.r i + (64/135) * (x.b i)^2 * x.c i * (x.r i)^2 ≤ x.r (i+1)

@[expose] def base (x : Trial) (T : ℕ) := 400/(T:ℝ)^3 * x.g
@[expose] def level (x : Trial) (T i : ℕ) := x.r i / base x T
@[expose] def term (x : Trial) (T i : ℕ) := (64/135) * base x T * x.b i ^ 2 * x.c i
@[expose] def weight (x : Trial) (T i : ℕ) := min (term x T i) (cut T)

variable {T i : ℕ} {x : Trial} {ρ : ℝ}

theorem years (ht : 2000 ≤ T) : (2000:ℝ) ≤ T := by exact_mod_cast ht

theorem base_pos (ht : 2000 ≤ T) (h : Progress x T ρ) : 0 < base x T := by
  have hp : (0:ℝ) < T := by linarith [years ht]
  have hg : 0 < x.g := by linarith [h.inverse]
  unfold base
  positivity

theorem cost_nonneg (ht : 2000 ≤ T) (h : Progress x T ρ) (hi : i < 4*T) :
    0 ≤ term x T i := by
  have hc := h.cPos i hi
  have hs := base_pos ht h
  unfold term
  positivity

theorem weight_nonneg (ht : 2000 ≤ T) (h : Progress x T ρ) (hi : i < 4*T) :
    0 ≤ weight x T i :=
  le_min (cost_nonneg ht h hi) (cut_pos (years ht)).le

theorem level_cap (ht : 2000 ≤ T) (h : Progress x T ρ) (hi : i < 4*T) :
    level x T i ≤ (T:ℝ)^4 := by
  have hp : (0:ℝ) < T := by linarith [years ht]
  have h1 : x.r i ≤ 12*(T:ℝ) := by
    by_contra! h2
    have h3 := mul_le_mul_of_nonneg_right (h.bMin i hi) (show 0 ≤ x.r i by linarith)
    rw [one_div,inv_mul_eq_div] at h3
    have h4 := (div_le_iff₀ (by positivity)).mp (h3.trans (h.tube i hi))
    linarith
  apply (div_le_iff₀ (base_pos ht h)).mpr
  apply h1.trans
  unfold base
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h.inverse hp.le]

theorem moves (ht : 2000 ≤ T) (h : Progress x T ρ) (hi : i < 4*T) :
    level x T i + weight x T i * level x T i ^ 2 ≤ level x T (i+1) := by
  have hp := base_pos ht h
  calc
    _ ≤ level x T i + term x T i * level x T i ^ 2 :=
      add_le_add_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) _
    _ = (x.r i + (64/135) * x.b i ^ 2 * x.c i * x.r i ^ 2) / base x T := by
      unfold level term
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (h.advance i hi) hp.le

theorem upper (ht : 2000 ≤ T) (h : Progress x T ρ) (hρ : 400/(T:ℝ)^3 ≤ ρ) :
    ∑ i ∈ range (4*T-1), weight x T i ≤ 21/20 := by
  apply total (years ht) (level x T)
  · apply (one_le_div (base_pos ht h)).mpr
    exact (mul_le_mul_of_nonneg_right hρ (by linarith [h.inverse])).trans h.initial
  · exact level_cap ht h (by omega)
  · intro j hj
    have hj' : j < 4*T := by omega
    exact ⟨weight_nonneg ht h hj',min_le_right _ _,moves ht h hj'⟩

end SJSUShear
end
