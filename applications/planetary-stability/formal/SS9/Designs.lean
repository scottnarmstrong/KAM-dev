/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.Comparison
import Mathlib.Tactic.NormNum

/-!
# Scalar feasibility tests

Each proposition is solely an inequality about explicit numbers. The local
hypotheses on the polynomials, frames and joins have to be checked separately.
-/
@[expose] public section
noncomputable section
namespace SS9

/-- A design allowing the step and tail thresholds of the original run. -/
def shortBudget : Budget := ⟨3, 80000000, 3 / 10^37, 5 / 10^16, 2 / 10^19⟩

theorem short_admissible : shortBudget.Admissible := by
  constructor <;> norm_num [shortBudget, stateUnit, Budget.reach]

theorem short_budget :
    shortBudget.C * (1 / 10^27 + stateUnit) +
    (32 * 125000) * shortBudget.rate ≤ shortBudget.R := by
  norm_num [shortBudget, Budget.rate, Budget.forcing, Budget.joinError, Budget.reach,
    stateUnit, matrixUnit]

/-- A more stringent design that requires tighter local residuals. -/
def millionBudget : Budget := ⟨4, 1000000000, 6 / 10^39, 8 / 10^18, 2 / 10^21⟩

theorem million_admissible : millionBudget.Admissible := by
  constructor <;> norm_num [millionBudget, stateUnit, Budget.reach]

theorem million_budget :
    millionBudget.C * (4 / 10^31 + stateUnit) +
    (32 * 1000000) * millionBudget.rate ≤ millionBudget.R := by
  norm_num [millionBudget, Budget.rate, Budget.forcing, Budget.joinError, Budget.reach,
    stateUnit, matrixUnit]

end SS9
end
end
