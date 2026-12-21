/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shear.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The four gains for a pair of times eliminate both of the unknown frame
norms and both of the unknown inverse norms from the lower estimate.
-/

public section
noncomputable section
namespace SJSUShear
open SJSUBasis.Radius

/-- Sufficient accuracy of the candidate basis as a bound for true transport. -/
structure Fits (f : ℕ → ℕ → ℝ) (x : Trial) (T : ℕ) : Prop where
  epoch : ∀ i < 4*T, f i 0 ≤ (101/100) * x.b i * x.g
  pair : ∀ i < 4*T, ∀ j < 4*T, f i (j+1) ≤ (101/100) * x.b i * x.c j

/-- Only use transfers over at least 280 years. Indices count quarter years. -/
@[expose] def Growth (f : ℕ → ℕ → ℝ) (T : ℕ) : Prop :=
  ∀ i ≤ 4*T, ∀ j ≤ 4*T, 1120 ≤ |(i:ℝ)-j| → |(i:ℝ)-j| / 32 ≤ f i j

private theorem product4 {a b p q e f g h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ae : a ≤ e) (bf : b ≤ f) (pg : p ≤ g) (qh : q ≤ h) :
    a*b*p*q ≤ e*f*g*h := by
  have ab := mul_le_mul ae bf hb (ha.trans ae)
  have st := mul_le_mul ab pg hp ((mul_nonneg ha hb).trans ab)
  exact mul_le_mul st qh hq ((mul_nonneg (mul_nonneg ha hb) hp).trans st)

variable {T i j : ℕ} {x : Trial} {ρ : ℝ} {f : ℕ → ℕ → ℝ}

theorem four (ht : 2000 ≤ T) (fits : Fits f x T) (grow : Growth f T)
    (hi : T ≤ i) (hj : j = i+2*T) (he : j < 4*T) :
    (T:ℝ)/32 * (3*T/32) * (T/16) * (T/20) ≤
    ((101/100) * x.b i * x.g) * ((101/100) * x.b j * x.g) *
    ((101/100) * x.b i * x.c j) * ((101/100) * x.b j * x.c i) := by
  have h1 : i < 4*T := by omega
  have ht' := years ht
  have hi' : (T:ℝ) ≤ i := by exact_mod_cast hi
  have hj' : (j:ℝ) = i+2*(T:ℝ) := by exact_mod_cast hj
  have step (a b : ℕ) (ha : a < 4*T) (hb : b ≤ 4*T) (y : ℝ) (hz : 1120 ≤ 32*y)
      (g : 32*y ≤ |(a:ℝ)-b|) : y ≤ f a b := by
    exact le_trans (by linarith : y ≤ |(a:ℝ)-b|/32) (grow a ha.le b hb (hz.trans g))
  apply product4 (by positivity) (by positivity) (by positivity) (by positivity)
  · apply le_trans _ (fits.epoch i h1)
    apply step _ _ h1 (by omega) _ (by linarith)
    rw [Nat.cast_zero,sub_zero,abs_of_nonneg (by positivity : 0 ≤ (i:ℝ))]
    linarith
  · apply le_trans _ (fits.epoch j he)
    apply step _ _ he (by omega) _ (by linarith)
    rw [Nat.cast_zero,sub_zero,abs_of_nonneg (by positivity : 0 ≤ (j:ℝ))]
    linarith
  · apply le_trans _ (fits.pair i h1 j he)
    apply step _ _ h1 (by omega) _ (by linarith)
    apply le_trans _ (neg_le_abs _)
    push_cast
    linarith
  · apply le_trans _ (fits.pair j he i h1)
    apply step _ _ he (by omega) _ (by linarith)
    apply le_trans _ (le_abs_self _)
    push_cast
    linarith

theorem pair_square (ht : 2000 ≤ T) (fits : Fits f x T) (grow : Growth f T)
    (hi : T ≤ i) (hj : j = i+2*T) (he : j < 4*T) :
    cut T ^ 2 ≤ 4 * term x T i * term x T j := by
  have hp : (0:ℝ) < T := by linarith [years ht]
  let w := 2 * (64/135) * (400/(T:ℝ)^3) / (101/100)^2
  have k := mul_le_mul_of_nonneg_left (four ht fits grow hi hj he) (sq_nonneg w)
  calc
    cut T ^ 2 ≤ w^2 * ((T:ℝ)/32 * (3*T/32) * (T/16) * (T/20)) := by
      unfold cut w
      field_simp
      norm_num
    _ ≤ _ := k
    _ = _ := by unfold term base w; ring

theorem pair (ht : 2000 ≤ T) (h : Progress x T ρ)
    (fits : Fits f x T) (grow : Growth f T)
    (hi : T ≤ i) (hj : j = i+2*T) (he : j < 4*T) :
    cut T ≤ weight x T i + weight x T j :=
  clip (cost_nonneg ht h (by omega)) (cost_nonneg ht h he) le_rfl (cut_pos (years ht)).le
    (pair_square ht fits grow hi hj he)

end SJSUShear
end
