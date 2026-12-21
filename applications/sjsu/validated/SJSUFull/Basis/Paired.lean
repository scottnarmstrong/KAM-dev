/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Basis.Observation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The four transfers control the product of two contributions to the
nonlinear error estimate. The arithmetic-geometric mean inequality
then gives a lower bound for their sum even after truncation.
-/

public section
noncomputable section
namespace SJSUBasis.Radius

private theorem product4 {a b p q e f g h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ae : a ≤ e) (bf : b ≤ f) (pg : p ≤ g) (qh : q ≤ h) :
    a*b*p*q ≤ e*f*g*h := by
  have ab := mul_le_mul ae bf hb (ha.trans ae)
  have st := mul_le_mul ab pg hp ((mul_nonneg ha hb).trans ab)
  exact mul_le_mul st qh hq ((mul_nonneg (mul_nonneg ha hb) hp).trans st)

variable {x : Trial} {r : Reading} {i j : ℕ}

theorem four (obs : Observed x r i j) :
    (r.a:ℝ)*r.b*r.p*r.q * scale j ^ 2 ≤
    ((101/100) * x.b (left i j) * x.g) * ((101/100) * x.b (right i j) * x.g) *
    ((101/100) * x.b (left i j) * x.c (right i j)) *
    ((101/100) * x.b (right i j) * x.c (left i j)) := by
  have u : 0 ≤ before j := by unfold before; positivity
  have v : 0 ≤ after j := by unfold after; positivity
  have t := product4 (by positivity) (by positivity) (by positivity) (by positivity)
    obs.first obs.second obs.cross obs.back
  apply le_trans _ t
  unfold scale
  exact le_of_eq (by ring)

theorem square_bound (obs : Observed x r i j) (hr : r.root^2 ≤ r.a*r.b*r.p*r.q) :
    (share r j)^2 ≤ 4 * x.cost (left i j) * x.cost (right i j) := by
  have h : (r.root:ℝ)^2 ≤ (r.a:ℝ)*r.b*r.p*r.q := by exact_mod_cast hr
  have hc := (mul_le_mul_of_nonneg_right h (sq_nonneg (scale j))).trans (four obs)
  have hsum := mul_le_mul_of_nonneg_left hc (sq_nonneg price)
  calc
    (share r j)^2 = price^2 * ((r.root:ℝ)^2 * scale j ^ 2) := by unfold share; ring
    _ ≤ _ := hsum
    _ = _ := by unfold Trial.cost Trial.size price; ring

theorem clip {a b s m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : s ≤ m)
    (hm : 0 ≤ m) (hsq : s^2 ≤ 4*a*b) : s ≤ min a m + min b m := by
  have h : s ≤ a+b := by
    by_contra! h
    nlinarith [sq_nonneg (a-b)]
  rcases le_total a m with h1|h1
  · rw [min_eq_left h1]
    rcases le_total b m with h2|h2
    · rwa [min_eq_left h2]
    rw [min_eq_right h2]
    linarith
  rw [min_eq_right h1]
  exact le_add_of_le_of_nonneg hs (le_min hb hm)

theorem paired (adm : x.Admissible) (hg : 100000 ≤ x.g) (hi : i < 199) (hj : j < 17)
    (obs : Observed x r i j) (hr : r.root^2 ≤ r.a*r.b*r.p*r.q)
    (hm : r.root ≤ 14000000000000) :
    share r j ≤ x.weight (left i j) + x.weight (right i j) := by
  obtain ⟨hl,hu⟩ := limits hi hj
  exact clip (Trial.cost_nonneg adm hg (by omega)) (Trial.cost_nonneg adm hg (by omega))
    (share_small hm j) (by norm_num) (square_bound obs hr)

end SJSUBasis.Radius
end
