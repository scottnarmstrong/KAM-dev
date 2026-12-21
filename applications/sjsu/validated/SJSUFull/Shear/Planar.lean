/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shear.Transport
public import SJSUFull.Analysis.PlanarBands
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Derive the size assumptions from the osculating element bands. These
are the physical elements in AU and years, with the Sun allowed to move.
-/

public section
noncomputable section
namespace SJSUShear
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.Edge
open SJSUAnalysis.PlanarRecords PlanarSummary Set

private theorem sun_ne {v : Vec 2} (h : 0 < len v) : v ≠ 0 := by
  rintro rfl
  simp [len,sqLen] at h

theorem annuli : Annuli bands := by
  refine ⟨finalAllowed,?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | norm_num [separation,bands,three,asBand,targetJ,targetS,targetU,Band.peri,Band.apo,
        max_def]

theorem aphelion (i : Fin 3) : (bands i).apo ≤ 21 := by
  fin_cases i <;> norm_num [bands,three,asBand,targetJ,targetS,targetU,Band.apo]

theorem slow (i : Fin 3) : 40*(1+(bands i).emax)/(bands i).peri ≤ (42:ℝ)^2 := by
  fin_cases i <;> norm_num [bands,three,asBand,targetJ,targetS,targetU,Band.peri]

theorem jupiter {q v : Vec 2} {γ : ℝ} (hg : 39 ≤ γ) (hq : 0 < len q)
    (h : Guarded (bands 0) γ q v) : 9/5 ≤ ‖v‖ := by
  have hp : 0 < γ := by linarith
  have hr := (h.radii (finalAllowed 0) hp hq).2
  have hi := h.high
  unfold alpha at hi
  have hv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hq hr
  have hz : (2*(9/5)^2:ℝ)/39 < sqLen v/γ := by
    norm_num [bands,three,asBand,targetJ,Band.apo] at hi hv
    linarith
  have hs := (lt_div_iff₀ hp).mp hz
  have hu := sq_le_norm v
  norm_num at hu
  nlinarith [norm_nonneg v]

variable {κ a b : ℝ} {c : Fin 3 → ℝ} {x : ℝ → State 2}

@[expose] def InBands (κ : ℝ) (c : Fin 3 → ℝ) (x : ℝ → State 2) (a b : ℝ) :=
  ∀ t ∈ Icc a b, ∀ i, Within (bands i) (gm κ c i) ((x t).1 i) ((x t).2 i)

theorem physical (h : Motion κ c x a b) (hb : InBands κ c x a b) : Orbit κ c x a b := by
  refine ⟨h.follows,fun t ht i ↦ sun_ne (h.positive t ht i),?_⟩
  intro t ht i j hij
  have hr (k : Fin 3) := ((hb t ht k).guarded (finalAllowed k)).radii
    (finalAllowed k) (h.physics.pos k) (h.positive t ht k)
  exact sun_ne ((annuli.apart i j hij).trans_le (pair_distance hr i j))

theorem window (h : Motion κ c x a b) (hb : InBands κ c x a b)
    (t : ℝ) (ht : t ∈ Icc a b) : Window (x t) := by
  have hr (i : Fin 3) := (hb t ht i).guarded (finalAllowed i)
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 21)).mpr
    intro i
    have hu := (hr i).radii (finalAllowed i) (h.physics.pos i) (h.positive t ht i)
    exact (norm_le_len _).trans (hu.2.trans (aphelion i))
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 42)).mpr
    intro i
    exact (norm_le_len _).trans ((hr i).speed (finalAllowed i) (h.physics.planet i)
      (h.positive t ht i) (by norm_num) (slow i))
  · have hf := jupiter (h.physics.planet 0).1 (h.positive t ht 0) (hr 0)
    exact hf.trans (norm_le_pi_norm (x t).2 0)

end SJSUShear
end
