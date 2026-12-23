/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Data
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Rounding at the epoch
-/

public section
noncomputable section
namespace SS9.Data

theorem rounding : ‖epoch - stored‖ ≤ stateUnit := by
  have pos := Budget.state_nonneg
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg pos).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg pos).mpr
    intro j
    change ‖positions i j - gridPositions i j‖ ≤ _
    rw [Real.norm_eq_abs]
    fin_cases i <;> fin_cases j <;> norm_num [positions, gridPositions, stateUnit]
  · apply (pi_norm_le_iff_of_nonneg pos).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg pos).mpr
    intro j
    change ‖velocities i j - gridVelocities i j‖ ≤ _
    rw [Real.norm_eq_abs]
    fin_cases i <;> fin_cases j <;> norm_num [velocities, gridVelocities, stateUnit]

end SS9.Data
end
end
