/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Giga.Charges
import Mathlib.Tactic.NormNum

/-!
Both horizons use identical integer residual tests. The shorter horizon
uses a smaller inverse cap and permits a larger physical starting box.
-/

public section
noncomputable section
namespace SJSUReplay.Giga
open SJSUAnalysis

theorem fitsHundred : Fits hundred 1110000000 (11101/10^23) (1/10^28) := by
  constructor
  · constructor <;> norm_num [hundred]
  all_goals norm_num [hundred,Plan.ticks,restart,ordinary,price,delta,forcing,ell]

theorem fitsBillion : Fits billion 11100000000 (11101/10^25) (1/10^31) := by
  constructor
  · constructor <;> norm_num [billion]
  all_goals norm_num [billion,Plan.ticks,restart,ordinary,price,delta,forcing,ell]

end SJSUReplay.Giga
end
