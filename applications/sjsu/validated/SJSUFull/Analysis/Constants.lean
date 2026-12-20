/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Comparison
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Numerical constants for two million-year designs. The real inequalities
below have no numerical hypotheses. The ODE theorem still takes the
checked local data, including the Newtonian estimates, as inputs.
-/

public section
noncomputable section
namespace SJSUAnalysis

open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Initial and final rounding scales, derivative and domain constants,
and the scalar test are separate from the local data. -/
structure Parameters (N : ℕ) (M B C ε D Q U V R ρ u : ℝ) : Prop
    extends Comparison N M B C ε D Q U V R where
  start : C * (ρ+u) ≤ R
  vertex : B * (101*R) ≤ 1/10^12

theorem planarConstants :
    Parameters 4000000 4040000 6 12000000
      (2/10^32) (2/10^16) 1 (2/2^160) (24/2^96) (12001/10^19) (1/10^22) (1/2^160) := by
  constructor
  · constructor <;> norm_num [delta, forcing, ell]
  · norm_num
  · norm_num

theorem spatialConstants :
    Parameters 4000000 4040000 6 12000000
      (2/10^32) (4/10^16) 2 (2/2^160) (36/2^96) (6001/10^19) (5/10^23) (1/2^160) := by
  constructor
  · constructor <;> norm_num [delta, forcing, ell]
  · norm_num
  · norm_num

theorem tenMillionDesign :
    Parameters 40000000 40400000 6 120000000
      (2/10^36) (2/10^18) 1 (2/2^160) (24/2^96) (12001/10^21) (1/10^25) (1/2^160) := by
  constructor
  · constructor <;> norm_num [delta, forcing, ell]
  · norm_num
  · norm_num

theorem billionDesign :
    Parameters 4000000000 4040000000 6 12000000000
      (2/10^44) (2/10^22) 1 (2/2^224) (24/2^104) (12001/10^25) (1/10^31) (1/2^224) := by
  constructor
  · constructor <;> norm_num [delta, forcing, ell]
  · norm_num
  · norm_num

/-- External mathematical inputs in one time direction. The final field
checks the center of the initial set. No orbit of A occurs here. -/
structure Inputs (A : E → E) (x : E × E) (N : ℕ) (v : ℕ → Vertex E)
    (j : ℕ → Jet E) (B C ε D Q U V u : ℝ) : Prop where
  vertices : ∀ i, i ≤ N → Controlled (v i) B C
  jets : ∀ i, i < N → Valid (j i) A ε D Q B
  joins : ∀ i, i < N → Joins (j i) (v i) (v (i+1)) U V
  initial : ‖x - (v 0).center‖ ≤ u

variable {N : ℕ} {M B C ε D Q U V R ρ u : ℝ} {A : E → E}
variable {v v' : ℕ → Vertex E} {j j' : ℕ → Jet E} {x₀ z : E × E}

theorem Parameters.inside (h : Parameters N M B C ε D Q U V R ρ u)
    (hdata : Inputs A z N v j B C ε D Q U V u) (hx : ‖x₀-z‖ ≤ ρ) :
    Inside (v 0) x₀ (radius M R 0) := by
  rw [h.initial]
  apply (hdata.vertices 0 (Nat.zero_le _)).start
  have ha := (norm_sub_le_norm_sub_add_norm_sub x₀ z (v 0).center).trans
    (add_le_add hx hdata.initial)
  exact (mul_le_mul_of_nonneg_left ha h.C0).trans h.start

/-- Conditional finite-time bound in physical state variables.
Any two sets of local numerical data with the stated checks suffice. -/
theorem Parameters.enclosure [CompleteSpace E] (h : Parameters N M B C ε D Q U V R ρ u)
    (hp : Inputs A z N v j B C ε D Q U V u)
    (hm : Inputs A (flip z) N v' j' B C ε D Q U V u)
    (hx : ‖x₀-z‖ ≤ ρ) :
    ∃ x, x 0 = x₀ ∧ Follows A x (-(years N)) (years N) ∧
      (∀ y, y 0 = x₀ → Follows A y (-(years N)) (years N) →
        EqOn x y (Icc (-(years N)) (years N))) ∧
      ∀ i, i ≤ N → ‖x (years i) - (v i).center‖ ≤ 1/10^12 ∧
        ‖x (-(years i)) - flip (v' i).center‖ ≤ 1/10^12 := by
  have hs : ‖flip x₀ - flip z‖ ≤ ρ := by rw [flip_dist]; exact hx
  obtain ⟨x,hi,dh,hu,ht⟩ := twoSided
    (h.chain hp.vertices hp.jets hp.joins)
    (h.chain hm.vertices hm.jets hm.joins)
    (h.inside hp hx) (h.inside hm hs)
  refine ⟨x,hi,dh,hu,fun i hle ↦ ?_⟩
  have b := (mul_le_mul_of_nonneg_left (h.cap hle) h.B0).trans h.vertex
  exact ⟨(ht i hle).1.trans b,(ht i hle).2.trans b⟩

end SJSUAnalysis
end
