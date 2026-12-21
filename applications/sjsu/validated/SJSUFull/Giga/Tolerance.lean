/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import SJSUFull.Analysis.Tolerances
import Mathlib.Tactic.NormNum

/-!
A different billion-year comparison. A fixed grid with 160 state
and 96 frame fractional bits can suffice if the full residual tests
below succeed. This is a sufficient condition on the data.
-/

public section
noncomputable section
namespace SJSUAnalysis

@[expose] def strictTolerance : Tolerances :=
  ⟨1/2^160,1/2^137,4/10^44,3/10^46,6/10^24,1/10^45,4/10^22,132⟩

open Tolerances Radial
theorem strictAdmissible : Admissible strictTolerance (3/10^42) (8/10^22) := by
  constructor <;> norm_num [strictTolerance,stateError,frameError,radial,variation,estimate]

end SJSUAnalysis
end
