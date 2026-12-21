/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Feed.Witness
public import SJSUFull.Giga.Result
public import SJSUFull.Ten.Result
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Physical conclusions from two checked chains of quarter-year steps.
The input to each step is allowed to come from a different algorithm.
No external program or numerical value is an assumption of this argument.
-/

public section
noncomputable section
namespace SJSUFeed
open SJSUTaylor SJSUReplay
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords
open SJSUAnalysis.PlanarBridge SJSUAnalysis.Orbital SJSUAnalysis.Canonical

/-- Two paths of exactly the same length, starting at the prescribed epoch. -/
@[expose] def Both (r : Rules) (n : Nat) : Prop :=
  ∃ a b c d, r.Segment false 0 n a b ∧ r.Segment true 0 n c d

variable {n : Nat} {C R ρ : ℝ} {p : Giga.Plan} {r : Rules} {z : Canonical.Phase 2}

/-- A physical neighborhood, canonical neighborhood and separation all refer to
the same time span and the same stated center. -/
@[expose] def Region (n : Nat) (ρ : ℝ) : Prop :=
  ∀ z, ‖Canonical.input l μ ν z-PlanarModel.center‖ ≤ ρ → Method.Result (years n) z

theorem tenRegion (h : Both ten n) (hn : n ≤ 40000000) : Region n (1/10^25) := by
  obtain ⟨_,_,_,_,f,b⟩ := h
  obtain ⟨_,a⟩ := tenReady f
  obtain ⟨_,d⟩ := tenReady b
  intro z hx
  have ht : 0 < years n := by
    have := f.tests.positive
    unfold years
    positivity
  exact reconstruct scaling planarClearances (transfer scaling
    ((neg_lt_zero.mpr ht).trans ht) ⟨neg_nonpos.mpr ht.le,ht.le⟩
    (Ten.stability a d f.tests.positive hn hx))

theorem longRegion (g : Giga.Fits p C R ρ) (h : Both (long p) n) (hn : n ≤ p.ticks) :
    Region n ρ := by
  obtain ⟨_,_,_,_,f,b⟩ := h
  obtain ⟨_,a⟩ := longReady f
  obtain ⟨_,d⟩ := longReady b
  intro z hx
  have ht : 0 < years n := by
    have := f.tests.positive
    unfold years
    positivity
  exact reconstruct scaling planarClearances (transfer scaling
    ((neg_lt_zero.mpr ht).trans ht) ⟨neg_nonpos.mpr ht.le,ht.le⟩
    (g.stability a d f.tests.positive hn hx))

theorem hundredRegion (h : Both (long Giga.hundred) n) (hn : n ≤ 400000000) :
    Region n (1/10^28) :=
  longRegion Giga.fitsHundred h hn

theorem billionRegion (h : Both (long Giga.billion) n) (hn : n ≤ 4000000000) :
    Region n (1/10^31) :=
  longRegion Giga.fitsBillion h hn

namespace Region
variable (h : Region n ρ)
include h

theorem exactOrbit (hp : 0 ≤ ρ) :
    Method.Result (years n) (fromPhysical l ν c PlanarModel.center) := by
  apply h
  rw [physical_inverse scaling,sub_self,norm_zero]
  exact hp

theorem canonical (hz : ‖z-fromPhysical l ν c PlanarModel.center‖ ≤ ρ/139) :
    Method.Result (years n) z := by
  have h0 := lipschitz hz
  rw [physical_inverse scaling,mul_div_cancel₀ _ (by norm_num : (139:ℝ) ≠ 0)] at h0
  exact h z h0

theorem joint (hp : 0 ≤ ρ) :
    SJSULP.Joint (fromPhysical l ν c PlanarModel.center) (l*(-years n)) (l*years n) :=
  SJSULP.joint (h.exactOrbit hp)

theorem separated (hx : ‖Canonical.input l μ ν z-PlanarModel.center‖ ≤ ρ) :
    SJSULP.NoCrossing z (l*years n) :=
  SJSULP.noCrossing (h z hx) (by rw [mul_neg]) le_rfl

end Region
end SJSUFeed
end
