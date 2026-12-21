/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Domains
public import SJSUFull.Quadratic.Rational
import Mathlib.Tactic.NormNum

/-!
Arbitrary rational rectangles and two useful specializations. A small
displacement in a canonical position coordinate is a position
displacement of the very same size. This distinction can improve the
bound after projection through an inverse frame.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite
open SJSUAnalysis SJSURational SJSURational.Planar SJSUAnalysis.PlanarModel
open SJSUAnalysis.PlanarBridge

@[expose] def Covers (d : Rectangle) :=
  ∃ a b P Q s t, d.Entry a P s ∧ d.reverse.Entry b Q t

theorem Covers.full {d : Rectangle} (h : Covers d) {z : Canonical.Phase 2}
    (hx : d.contains (Canonical.input l μ ν z)) : FullMillion z := by
  obtain ⟨a,b,P,Q,s,t,ha,hb⟩ := h
  exact SJSUQuadratic.Planar.projected ha.tests.sound hb.tests.sound
    (ha.start hx) (hb.start (Rectangle.flip hx))

theorem shifted {p : Point 2} {ρ : ℚ} (h : Covers (cube p ρ)) {z : Canonical.Phase 2}
    (hx : ‖Canonical.input l μ ν z-readPoint p‖ ≤ (ρ:ℝ)) : FullMillion z :=
  h.full fun _ ↦ (pick_bound _ _).trans hx

theorem picked {x y : Canonical.Phase 2} {δ : ℝ} (h : ‖x-y‖ ≤ δ) (i : Index) :
    |pick (Canonical.input l μ ν x - Canonical.input l μ ν y) i| ≤ (weight i:ℝ)*δ := by
  by_cases hq : i.1 = 0
  · have hh : ‖x.1-y.1‖ ≤ δ := by rw [Prod.norm_def] at h; exact (le_max_left _ _).trans h
    rw [weight,ite_eq_left hq,Rat.cast_one,one_mul,pick,ite_eq_left hq]
    change |(x.1-y.1) (finProdFinEquiv i.2)| ≤ δ
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans hh
  rw [weight,ite_eq_right hq,Rat.cast_ofNat]
  exact (pick_bound _ _).trans (lipschitz h)

theorem canonicalProjected {δ : ℚ} (h : Covers (expanded δ)) {z : Canonical.Phase 2}
    (hx : ‖z-anchor‖ ≤ (δ:ℝ)) : FullMillion z := by
  apply h.full
  intro i
  have hc := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add anchor_near accurate)
  let a := Canonical.input l μ ν anchor
  let x := Canonical.input l μ ν z
  change |pick (x-readPoint epoch) i| ≤ ((weight i*δ + (1/10^23 + 1/2^160) : ℚ):ℝ)
  rw [← sub_add_sub_cancel x a (readPoint epoch),pick_add]
  push_cast
  exact (abs_add_le _ _).trans
    (add_le_add (picked hx i) ((pick_bound _ _).trans hc))

end SJSUQuadratic.Finite
end
