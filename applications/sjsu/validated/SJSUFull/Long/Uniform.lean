/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Bridge.FullSJSU
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Generic two-sided version of the rational uniform tests. The two
orientations use the same physical time scale and the velocity at the
backward epoch is reversed before any local test.
-/

public section
noncomputable section
namespace SJSULong
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.Canonical SJSUAnalysis.PlanarModel
open SJSURational

@[expose] def Pair (n cap g f : ℕ) (a : Limits) (m : ℚ) (w : Ratios) (z : Point 2) : Prop :=
  ∃ τ τ' : Trace 2,
    UniformTests Long.windows n cap (1/2^g) (1/2^f) a m w z τ ∧
    UniformTests Long.windows n cap (1/2^g) (1/2^f) a m w (reversePoint z) τ'

@[expose] def Result (n : ℕ) (z : Phase 2) :=
  PlanarBridge.FourBody ν μ z (l*(-years n)) (l*years n) Long.bands PlanarBridge.longFloors

theorem stability {n cap g f : ℕ} {a : Limits} {m : ℚ} {w : Ratios} {z : Point 2}
    {M C ε D R ρ : ℝ} (h : Pair n cap g f a m w z)
    (hN : 0 < n) (ok : Basics a m (l^2))
    (h0 : ‖center-readPoint z‖ ≤ 1/2^g)
    (hm : MassTest (l^2) c (ratios w) (realLimits a))
    (small : a.mass ≤ 1/10^40)
    (ha : Admissible (realLimits a) ε D)
    (he : ε ≤ 1/1000)
    (hc : Parameters n M 6 C ε D 1 (2/2^g) (24/2^f) R ρ (1/2^g))
    (hv : InvertibleTest cap (1/2^12) (18/2^60) C)
    {x : State 2} (hx : ‖x-center‖ ≤ ρ) :
    Stable (l^2) c x (-(years n)) (years n) Long.bands := by
  obtain ⟨τ,τ',hp,hn⟩ := h
  have h1 : ‖flip center-readPoint (reversePoint z)‖ ≤ 1/2^g := by
    rw [reverse_read,flip_dist]
    exact h0
  have p := hp.evidence ok (x := center) (by simpa using h0) (by positivity) (by positivity)
  have q := hn.evidence ok (x := flip center) (by simpa using h1) (by positivity) (by positivity)
  rw [show (2:ℝ)/2^g = 2*(1/2^g) by rw [← mul_div_assoc, mul_one]] at hc
  have unit : frameUnit 2 (1/2^f) = 24/2^f := by
    norm_num [frameUnit,div_eq_mul_inv,← mul_assoc]
  rw [unit] at p q
  have p' : Pass (l^2) (ratios w) center n (seen τ) (paths τ) (realLimits a)
      cap (18/2^60) (24/2^f) (1/2^g) := by
    simpa using p
  have q' : Pass (l^2) (ratios w) (flip center) n (seen τ') (paths τ') (realLimits a)
      cap (18/2^60) (24/2^f) (1/2^g) := by
    simpa using q
  have both : Enclosed (l^2) c x (years n) n (seen τ) (seen τ') :=
    hc.passes hN hm ha (planarRegime hm.gravity hm.exact) hv he p' q' hx
  exact stable both hN solar.physical (solar.sufficient Long.adequate) Long.finalAllowed
    ((hp.readings ok hm small).nodes (by decide) solar.physical Long.bandsFit)
    ((hn.readings ok hm small).nodes (by decide) solar.physical Long.bandsFit)

theorem result {n : ℕ} {z : Phase 2} (hN : 0 < n)
    (h : Stable (l^2) c (input l μ ν z) (-(years n)) (years n) Long.bands) :
    Result n z := by
  have t : 0 < years n := by unfold years; positivity
  exact PlanarBridge.reconstruct scaling PlanarBridge.longClearances
    (PlanarBridge.transfer scaling (lt_trans (neg_neg_of_pos t) t)
      ⟨neg_nonpos.mpr t.le,t.le⟩ h)

end SJSULong
end
