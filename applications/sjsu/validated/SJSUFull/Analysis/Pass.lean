/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Tolerances
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Interface for numerical evidence. A pass records the local polynomial,
matrix and rounding conditions in one direction. For a backward pass the
positions are unchanged, velocities are negated, and time runs forward.
-/
public section
noncomputable section
namespace SJSUAnalysis
open Set

variable {d N : ℕ} {a : Tolerances} {κ M C ε D Q V R ρ u p f : ℝ} {c m : Fin 3 → ℝ}
variable {v v' : ℕ → Vertex (Configuration d)} {j j' : ℕ → PathData d}
variable {z x₀ : State d}

structure Pass (κ : ℝ) (m : Fin 3 → ℝ) (z : State d) (N : ℕ)
    (v : ℕ → Vertex (Configuration d)) (j : ℕ → PathData d)
    (a : Tolerances) (p f V u : ℝ) : Prop where
  vertices : ∀ i, i ≤ N → RoundedFrame (v i) 6 p (1/2^12) f
  steps : ∀ i, i < N → ∃ b, PathTests κ m a b (j i)
  joins : ∀ i, i < N → Joins ((j i).jet κ m) (v i) (v (i+1)) (2*u) V
  initial : ‖z - (v 0).center‖ ≤ u

theorem Pass.checked (h : Pass κ m z N v j a p f V u)
    (ha : Admissible a ε D) (hm : MassTest κ c m a) (dim : d ≤ 3) :
    Checked κ c z N v j 6 p (1/2^12) f ε D (2*u) V u := by
  refine ⟨h.vertices,?_,?_,h.initial⟩
  · intro i hi
    obtain ⟨_,hb⟩ := h.steps i hi
    exact hb.residuals ha hm dim
  · intro i hi
    have hh := h.joins i hi
    exact ⟨hh.start,hh.initial,hh.center,hh.frame,hh.V_nonneg⟩

theorem Parameters.forward (h : Parameters N M 6 C ε D Q (2*u) V R ρ u)
    (hN : 0 < N) (hm : MassTest κ c m a) (ha : Admissible a ε D)
    (reg : Regime d κ c Q) (test : InvertibleTest p (1/2^12) f C)
    (small : ε ≤ 1/1000) (hp : Pass κ m z N v j a p f V u)
    (hx : ‖x₀-z‖ ≤ ρ) :
    ∃ x, x 0 = x₀ ∧ Follows (newton κ c) x 0 (years N) ∧
      (∀ y, y 0 = x₀ → Follows (newton κ c) y 0 (years N) →
        EqOn x y (Icc 0 (years N))) ∧
      (∀ t ∈ Icc 0 (years N), Apart (x t).1 2 1) ∧
      ∀ i, i ≤ N → ‖x (years i) - (v i).center‖ ≤ 1/10^12 := by
  have hc := hp.checked ha hm reg.dim
  have hi := hc.inputs reg test h.toComparison small
  obtain ⟨x,ini,dx,hu,hv,_⟩ := (h.chain hi.vertices hi.jets hi.joins).confinement
    (h.inside hi hx)
  exact ⟨x,ini,dx,hu,h.apart hN hi hx (hc.separation reg.dim) ini dx,
    fun i k ↦ (hv i k).trans ((mul_le_mul_of_nonneg_left (h.cap k) h.B0).trans h.vertex)⟩

theorem Parameters.passes (h : Parameters N M 6 C ε D Q (2*u) V R ρ u)
    (hN : 0 < N) (hm : MassTest κ c m a) (ha : Admissible a ε D)
    (reg : Regime d κ c Q) (test : InvertibleTest p (1/2^12) f C)
    (small : ε ≤ 1/1000)
    (hp : Pass κ m z N v j a p f V u)
    (hn : Pass κ m (flip z) N v' j' a p f V u)
    (hx : ‖x₀-z‖ ≤ ρ) :
    ∃ x, x 0 = x₀ ∧ Follows (newton κ c) x (-(years N)) (years N) ∧
      (∀ y, y 0 = x₀ → Follows (newton κ c) y (-(years N)) (years N) →
        EqOn x y (Icc (-(years N)) (years N))) ∧
      (∀ t ∈ Icc (-(years N)) (years N), Apart (x t).1 2 1) ∧
      ∀ i, i ≤ N → ‖x (years i) - (v i).center‖ ≤ 1/10^12 ∧
        ‖x (-(years i)) - flip (v' i).center‖ ≤ 1/10^12 :=
  h.checked hN reg test small (hp.checked ha hm reg.dim) (hn.checked ha hm reg.dim) hx

end SJSUAnalysis
end
