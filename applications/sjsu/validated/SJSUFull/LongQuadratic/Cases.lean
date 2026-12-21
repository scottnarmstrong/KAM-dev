/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.LongQuadratic.Charges
import Mathlib.Tactic.NormNum

/-!
The first three designs use a uniform inverse bound of ten times
the horizon in years. The proposed inverse matrix must pass the rounded
inverse test with the slightly smaller cap in the plan.
-/

public section
noncomputable section
namespace SJSUQuadratic.Long.Design
open SJSUReplay.Giga

@[expose] def recipe (T : ℕ) : Design :=
  ⟨⟨T/2500,(T/100)*999⟩,5/2,10*T,1/2,1/(10*T),1/10^11,
    106/(10000*T),16/(1000*T),1/(1000*(T:ℝ)^2)⟩

@[expose] def tenMillion : Design := recipe 10000000

theorem tenMillion_fits : tenMillion.Fits := by
  constructor
  · constructor <;> norm_num [recipe,tenMillion]
  all_goals norm_num [recipe,tenMillion,Plan.ticks,total,restart,ordinary,price,rate,
    Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

@[expose] def hundredMillion : Design := recipe 100000000

theorem hundredMillion_fits : hundredMillion.Fits := by
  constructor
  · constructor <;> norm_num [recipe,hundredMillion]
  all_goals norm_num [recipe,hundredMillion,Plan.ticks,total,restart,ordinary,price,rate,
    Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

@[expose] def oneBillion : Design := recipe 1000000000

theorem oneBillion_fits : oneBillion.Fits := by
  constructor
  · constructor <;> norm_num [recipe,oneBillion]
  all_goals norm_num [recipe,oneBillion,Plan.ticks,total,restart,ordinary,price,rate,
    Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

/-- Retain the original Giga plan. The larger frame and curvature limits
require a smaller starting cube. This test permits a tenfold larger
second-variation residual at a billion years. -/
@[expose] def broad : Design :=
  ⟨billion,6,11100000000,3,1/10^9,1/10^11,243/10^14,365/10^14,2/10^22⟩

theorem broad_fits : broad.Fits := by
  constructor
  · constructor <;> norm_num [broad,billion]
  all_goals norm_num [broad,billion,Plan.ticks,total,restart,ordinary,price,rate,
    Chart.factor,mismatch,Trial.cost,Trial.size,Trial.curve,Trial.slope,ε,D]

end SJSUQuadratic.Long.Design
end
