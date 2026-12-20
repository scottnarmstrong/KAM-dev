/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Records
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
A run is described by local data plus the requirement that the selected
matrix bounds are covered by the recorded per-block maxima. This is the
remaining numerical premise of the aggregate trajectory result.
-/
public section
noncomputable section
namespace SJSUAnalysis
open Set
variable {d N : ℕ} {a : Tolerances} {κ L ε D Q V ρ u : ℝ} {c m : Fin 3 → ℝ}
variable {v : ℕ → Vertex (Configuration d)} {j : ℕ → PathData d}
variable {z : State d} {B C : ℕ → ℝ} {S T : Type}
variable {fmt : RecordFormat S T} {rows : List T} {start : ℕ}

/-- The bound on a starting inverse and coverage of all subsequent ones,
together with the polynomials, prescribed endpoint errors and vertex tests. -/
structure RecordedPass (fmt : RecordFormat S T) (rows : List T) (start : ℕ)
    (κ : ℝ) (m : Fin 3 → ℝ) (z : State d) (N : ℕ)
    (v : ℕ → Vertex (Configuration d)) (j : ℕ → PathData d)
    (a : Tolerances) (B C : ℕ → ℝ) (L V u : ℝ) : Prop where
  B0 : ∀ i, 0 ≤ B i
  C0 : ∀ i, 0 ≤ C i
  Bmax : ∀ i, i ≤ N → B i ≤ 6
  Cmax : ∀ i, i ≤ N → C i ≤ L
  first : C 0 ≤ recordC start
  covered : fmt.Covers B C N 0 rows
  vertices : ∀ i, i ≤ N → ∃ p, 0 ≤ p ∧ p ≤ 11000000000 ∧ C i = 1001/1000*p ∧
    RoundedFrame (v i) (B i) p (1/2^12) (18/2^60)
  steps : ∀ i, i < N → ∃ b, PathTests κ m a b (j i)
  joins : ∀ i, i < N → Joins ((j i).jet κ m) (v i) (v (i+1)) (2*u) V
  initial : ‖z - (v 0).center‖ ≤ u

theorem RecordedPass.measured (h : RecordedPass fmt rows start κ m z N v j a B C L V u)
    {empty final : S} (init : fmt.weight empty = 0)
    (reduce : rows.foldl fmt.append empty = final)
    (costs : Costs N L ε D Q (2*u) V (recordC start * (ρ+u)) (recordZ (fmt.weight final)))
    (hp : 0 ≤ ρ) (hu : 0 ≤ u) :
    MeasuredPass κ m z N v j a B C L ε D Q V (recordC start * (ρ+u)) ρ u
      (recordZ (fmt.weight final)) :=
  ⟨⟨fun i _ ↦ h.B0 i, fun i _ ↦ h.C0 i, h.Bmax,h.Cmax,
    RecordFormat.sum h.B0 h.C0 h.covered init reduce⟩,
    costs, mul_le_mul_of_nonneg_right h.first (add_nonneg hp hu),
    h.vertices, h.steps, h.joins, h.initial⟩

end SJSUAnalysis
end
