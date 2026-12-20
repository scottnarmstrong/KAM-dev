/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Recorded
public import SJSUFull.Arithmetic.SpatialSummary
import Mathlib.Tactic.NormNum

/-!
Connect the literal spatial log reduction to the trajectory theorem.
The local hypotheses include coverage of the actual steps by the recorded
norm bounds. This module does not compute the underlying polynomial steps.
-/
public section
noncomputable section
namespace SJSUAnalysis.SpatialRecords
open SpatialSummary

@[expose] def fmt : RecordFormat Summary Row :=
  ⟨appendRow, Summary.weighted, Row.frame, Row.inverse, fun _ _ ↦ rfl⟩

@[expose] def start (s : Summary) :=
  recordC s.peakStart * ((5/10^22:ℝ) + 1/2^160)

@[expose] def fits (s : Summary) : Prop :=
  Costs 4000000 12000000 (2/10^32) (4/10^16) 2 (2*(1/2^160)) (36/2^96)
    (start s) (recordZ s.weighted)

theorem fitsForward : fits forwardSummary := by
  constructor <;> norm_num [start,forwardSummary,recordC,recordZ,summed,otherTerms]

theorem fitsBackward : fits backwardSummary := by
  constructor <;> norm_num [start,backwardSummary,recordC,recordZ,summed,otherTerms]

/-- The outstanding numerical hypotheses, parameterized by the supplied rows. -/
@[expose] def Evidence (rows : List Row) (s : Summary) (κ : ℝ) (m : Fin 3 → ℝ)
    (z : State 3) (v : ℕ → Vertex (Configuration 3)) : Prop :=
  ∃ (j : ℕ → PathData 3) (B C : ℕ → ℝ),
    RecordedPass fmt rows s.peakStart κ m z 4000000 v j spatialTolerance B C
      12000000 (36/2^96) (1/2^160)

theorem enclosure {κ : ℝ} {c m : Fin 3 → ℝ} {z x₀ : State 3}
    {v v' : ℕ → Vertex (Configuration 3)}
    (hm : MassTest κ c m spatialTolerance)
    (hp : Evidence forwardRows forwardSummary κ m z v)
    (hn : Evidence backwardRows backwardSummary κ m (flip z) v')
    (hx : ‖x₀-z‖ ≤ 5/10^22) :
    Enclosed κ c x₀ 1000000 4000000 v v' := by
  obtain ⟨_,_,_,hp⟩ := hp
  obtain ⟨_,_,_,hn⟩ := hn
  have pm := hp.measured (empty := empty) (final := forwardSummary) (ρ := 5/10^22) rfl
    forwardReduction fitsForward (by norm_num) (by norm_num)
  have nm := hn.measured (empty := empty) (final := backwardSummary) (ρ := 5/10^22) rfl
    backwardReduction fitsBackward (by norm_num) (by norm_num)
  rw [show (1000000:ℝ) = years 4000000 by norm_num [years]]
  exact pm.both nm (by decide) spatialAdmissible hm (spatialRegime hm.gravity hm.exact)
    (by norm_num) hx

end SJSUAnalysis.SpatialRecords
end
