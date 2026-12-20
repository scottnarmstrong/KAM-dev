/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.PathTests
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Sufficient tolerances for four different choices of arithmetic. -/
public section
noncomputable section
namespace SJSUAnalysis

/-- Order of fields in the tolerances is mass, zero-degree square test,
differential residual, square error, directional Jacobian identity,
approximate state and frame residuals, and position frame norm. -/
@[expose] def planarTolerance : Tolerances :=
  ⟨1/2^160,1/2^125,2/10^34,15/10^38,4/10^19,5/10^34,11/10^17,132⟩

@[expose] def spatialTolerance : Tolerances :=
  ⟨1/2^160,1/2^125,2/10^34,15/10^38,4/10^19,5/10^34,23/10^17,198⟩

@[expose] def tenMillionTolerance : Tolerances :=
  ⟨1/2^160,1/2^127,9/10^39,6/10^42,14/10^22,4/10^42,6/10^19,132⟩

@[expose] def billionTolerance : Tolerances :=
  ⟨1/2^224,1/2^167,13/10^48,11/10^51,1/10^25,5/10^51,7/10^23,132⟩

open Tolerances Radial
theorem planarAdmissible : Admissible planarTolerance (2/10^32) (2/10^16) := by
  constructor <;> norm_num [planarTolerance,stateError,frameError,radial,variation,estimate]

theorem spatialAdmissible : Admissible spatialTolerance (2/10^32) (4/10^16) := by
  constructor <;> norm_num [spatialTolerance,stateError,frameError,radial,variation,estimate]

theorem tenMillionAdmissible : Admissible tenMillionTolerance (2/10^36) (2/10^18) := by
  constructor <;> norm_num [tenMillionTolerance,stateError,frameError,radial,variation,estimate]

theorem billionAdmissible : Admissible billionTolerance (2/10^44) (2/10^22) := by
  constructor <;> norm_num [billionTolerance,stateError,frameError,radial,variation,estimate]

/-- These additional numerical conditions are satisfied by the alternative
direct product test in the single-step example. The exact S has zero error. -/
theorem packedAdmissible :
    1/2^126+81/2^160 ≤ planarTolerance.initial ∧
    220/2^122 ≤ planarTolerance.differential ∧ 0 ≤ planarTolerance.square ∧
    2*(221/2^72) ≤ planarTolerance.jacobian ∧
    147/2^120 ≤ planarTolerance.center ∧
    12*87/2^64 ≤ planarTolerance.frame ∧ 12*11 ≤ planarTolerance.position := by
  norm_num [planarTolerance]

end SJSUAnalysis
end
