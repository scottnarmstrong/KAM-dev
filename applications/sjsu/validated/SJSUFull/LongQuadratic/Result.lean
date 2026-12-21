/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.LongQuadratic.Cases
public import SJSUFull.LongQuadratic.Orbit
public import SJSUFull.Feed.Result
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Physical cubes about the prescribed epoch for the full planar model.
Each conclusion requires two first-order tests and second-order evidence
over the very same steps. The scalar inequalities are proved in Cases.
The numerical hypotheses still have to be established.
-/

public section
noncomputable section
namespace SJSUQuadratic.Long
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.PlanarBridge SJSUAnalysis.Orbital SJSUAnalysis.Canonical
open SJSUReplay Design

/-- One complete or partial calculation in each time direction. -/
@[expose] def Evidence (d : Design) (n : ℕ) : Prop :=
  ∃ (a b : Series) (u v : Extension), u.Checked a d false n ∧ v.Checked b d true n

theorem region {d : Design} {n : ℕ} (g : d.Fits) (h : Evidence d n)
    (hp : 0 < n) (hn : n ≤ d.plan.ticks) : SJSUFeed.Region n d.ρ := by
  obtain ⟨_,_,_,_,p,q⟩ := h
  intro z hx
  have ht : 0 < years n := by unfold years; positivity
  exact reconstruct scaling planarClearances (transfer scaling
    ((neg_lt_zero.mpr ht).trans ht) ⟨neg_nonpos.mpr ht.le,ht.le⟩
    (g.stability p q hp hn hx))

theorem tenMillionRegion (h : Evidence tenMillion 40000000) :
    SJSUFeed.Region 40000000 (1/10^17) := by
  have t := region tenMillion_fits h (by decide) (by decide)
  norm_num [Design.tenMillion,recipe] at t ⊢
  exact t

theorem hundredMillionRegion (h : Evidence hundredMillion 400000000) :
    SJSUFeed.Region 400000000 (1/10^19) := by
  have t := region hundredMillion_fits h (by decide) (by decide)
  norm_num [hundredMillion,recipe] at t ⊢
  exact t

theorem oneBillionRegion (h : Evidence oneBillion 4000000000) :
    SJSUFeed.Region 4000000000 (1/10^21) := by
  have t := region oneBillion_fits h (by decide) (by decide)
  norm_num [oneBillion,recipe] at t ⊢
  exact t

theorem broadRegion (h : Evidence broad 4000000000) :
    SJSUFeed.Region 4000000000 (2/10^22) := by
  have t := region broad_fits h (by decide) (by decide)
  norm_num [broad] at t ⊢
  exact t

end SJSUQuadratic.Long
end
