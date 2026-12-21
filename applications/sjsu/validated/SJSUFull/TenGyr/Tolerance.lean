/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Tolerances
import Mathlib.Tactic.NormNum

/-!
For the ten-billion-year calculation keep the original position, frame
and mass grids. Use 192 fractional bits for the inverse-cube factors.
The proposed squared distances are recomputed from all position coefficients.
-/

public section
noncomputable section
namespace SJSUAnalysis

@[expose] def tenGyrTolerance : Tolerances :=
  ⟨1/2^160,1/2^153,2/10^48,1/10^52,8/10^25,1/10^46,12/10^24,132⟩

open Tolerances Radial
theorem tenGyrAdmissible :
    Admissible tenGyrTolerance (24/10^47) (65/10^24) := by
  constructor <;> norm_num [tenGyrTolerance,stateError,frameError,radial,variation,estimate]

end SJSUAnalysis
end
