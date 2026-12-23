/-
Copyright (c) 2026. All rights reserved.
-/
module
public import BookLengths
public import SS9.TenBody
/-!
# The motion described by consecutive checked books

The conclusion describes barycentric motion on a closed interval.
The next module derives it under the local arithmetic hypotheses.
-/

@[expose] public section
noncomputable section
namespace SS9.Log
open Coeff Edge Set Barycentric

/-- All dates are Julian years from the epoch. -/
def Ranges.Motion (d : Ranges) (x₀ : State 3) (T : ℝ) : Prop :=
  ∃ u : ℝ → Phase 9 3, u 0 = embed Data.masses x₀ ∧
    Follows (absolute (32^2*Data.kappa) Data.masses) u 0 T ∧
    (∀ v, v 0 = embed Data.masses x₀ →
      Follows (absolute (32^2*Data.kappa) Data.masses) v 0 T →
      EqOn u v (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, barycenter Data.masses (u t).1 = 0 ∧
      barycenter Data.masses (u t).2 = 0 ∧ Separated (relative (u t).1) ∧
      d.During (relative (u t).1)

end SS9.Log
end
end
