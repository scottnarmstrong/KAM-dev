/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalInputs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A rational alternative that does not require the log of block maxima.
Use this version when the uniform frame caps suffice. -/
public section
noncomputable section
namespace SJSURational
open SJSUAnalysis SJSUAnalysis.Orbital

variable {d N cap : ℕ} {a : Limits} {m u v : ℚ} {c : Ratios} {κ : ℝ} {μ : Fin 3 → ℝ}
variable {r : Fin 3 → Reading} {z : Point d} {x : State d} {τ : Trace d}

structure UniformTests (r : Fin 3 → Reading) (N cap : ℕ) (u v : ℚ)
    (a : Limits) (m : ℚ) (c : Ratios) (z : Point d) (τ : Trace d) : Prop where
  initial : (τ.vertex 0).z = z
  bMax : ∀ i, i ≤ N → (τ.vertex i).b ≤ 6*2^104
  pMax : ∀ i, i ≤ N → (τ.vertex i).p ≤ cap*2^32
  inverses : ∀ i, i ≤ N → FrameCheck (τ.vertex i)
  elements : ∀ i, i ≤ N → ∀ j, Observed (r j) (τ.vertex i).z j (nominal m c j) (τ.sample i j)
  intervals : ∀ i, i < N → PathCheck a m c (τ.step i)
  joins : ∀ i, i < N → JoinCheck (τ.step i) (τ.vertex i) (τ.vertex (i+1)) u v

namespace UniformTests
variable (h : UniformTests r N cap u v a m c z τ)
include h

theorem evidence (ok : Basics a m κ) (hx : ‖x - readPoint z‖ ≤ (u:ℝ))
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Pass κ (ratios c) x N (seen τ) (paths τ) (realLimits a)
      cap (18/2^60) (frameUnit d v) u := by
  constructor
  · intro i hi
    have H := (h.inverses i hi).rounded
    obtain ⟨P,G,hP,hE,hG⟩ := H.test
    refine ⟨?_,P,G,?_,hE,hG⟩
    · intro w
      apply (H.bound w).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast h.bMax i hi
    intro w
    apply (hP w).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg w)
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast h.pMax i hi
  · intro i hi
    exact ⟨_,(h.intervals i hi).sound ok⟩
  · exact fun i hi ↦ (h.joins i hi).sound hu hv κ (ratios c)
  change ‖x-readPoint (τ.vertex 0).z‖ ≤ _
  rw [h.initial]
  exact hx

theorem readings (ok : Basics a m κ) (hm : MassTest κ μ (ratios c) (realLimits a))
    (small : a.mass ≤ 1/10^40) :
    VertexReadings κ μ r N (seen τ) := by
  intro i hi j
  have hh := h.elements i hi j
  exact ⟨_,_,hh.real (closeGM ok hm small j),hh.inverseGrid.contains,hh.squareGrid.contains⟩
end UniformTests

end SJSURational
end
