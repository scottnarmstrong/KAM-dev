/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Arc
public import Mathlib.Analysis.Real.Sqrt

/-!
# The spatial equations in heliocentric coordinates

The planet count is a parameter. The Sun contributes the
direct term, and its own acceleration gives the common indirect term.
-/
@[expose] public section
noncomputable section
namespace SS9
variable {n d : ℕ}

abbrev Positions (n d : ℕ) := Fin n → Fin d → ℝ
abbrev RelativeState (n d : ℕ) := Positions n d × Positions n d

/-- The ten-body specialization. -/
abbrev Configuration (d : ℕ) := Positions 9 d
abbrev State (d : ℕ) := RelativeState 9 d

/-- Gravitational factor times displacement. -/
def gravity (κ : ℝ) (q : Fin d → ℝ) : Fin d → ℝ :=
  (κ / Real.sqrt (∑ a, q a ^ 2) ^ 3) • q

/-- Newton's equations after subtracting the acceleration of the Sun.
Here κ is the solar gravitational parameter in scaled units, and c gives
the ratios of the planetary masses to the mass of the Sun. -/
def newton (κ : ℝ) (c : Fin n → ℝ) (q : Positions n d) : Positions n d :=
  fun i ↦ -gravity κ (q i) - (∑ j, c j • gravity κ (q j)) -
    ∑ j ∈ Finset.univ.erase i, c j • gravity κ (q i - q j)

end SS9
end
end
