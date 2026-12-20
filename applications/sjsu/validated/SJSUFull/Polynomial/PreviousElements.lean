/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.PreviousMatrices
public import SJSUFull.Polynomial.PreviousStep
public import SJSUFull.Polynomial.ObservationProbe
public import SJSUFull.Analysis.PlanarBands
import Mathlib.Tactic.FinCases

/-! Physical elements at both ends of the backward step. -/
public section
noncomputable section
namespace SJSUPacked.Previous
open SJSUAnalysis SJSUAnalysis.PlanarModel SJSUAnalysis.PlanarRecords SJSUAnalysis.Orbital

@[expose] def vertices (i : ℕ) := readCorner (ends beginning terminal i)

theorem observations : VertexReadings (l^2) c readings 1 vertices := by
  apply Observed.readings (u := ends beginning terminal)
  intro j hj i
  have stepNumber : j = 0 ∨ j = 1 := by omega
  rcases stepNumber with rfl|rfl <;> fin_cases i
  · refine ⟨⟨14530222338573210820166450524,
      15227607507381164593539397825,184107764077765359847323269⟩,?_⟩
    constructor <;> (try unfold tinyI) <;> (try unfold OnGrid48) <;> decide +kernel
  · refine ⟨⟨8553362507878833782286180818,
      8323345034263901275702304339,230110673452102369217990383⟩,?_⟩
    constructor <;> (try unfold tinyI) <;> (try unfold OnGrid48) <;> decide +kernel
  · refine ⟨⟨4327380452034142189912720317,
      4109528985969884714518577871,208542599439643983359979847⟩,?_⟩
    constructor <;> (try unfold tinyI) <;> (try unfold OnGrid48) <;> decide +kernel
  · refine ⟨⟨14543393588042740833020609609,
      15227713036826877931052753849,184154395022348549033454306⟩,?_⟩
    constructor <;> (try unfold tinyI) <;> (try unfold OnGrid48) <;> decide +kernel
  · refine ⟨⟨8530513017321060153110975089,
      8322200490832188060158408175,231509282993642065175970887⟩,?_⟩
    constructor <;> (try unfold tinyI) <;> (try unfold OnGrid48) <;> decide +kernel
  · refine ⟨⟨4328227697502305367904986429,
      4109515594147090264499316526,208915575959821882074394723⟩,?_⟩
    constructor <;> (try unfold tinyI) <;> (try unfold OnGrid48) <;> decide +kernel

end SJSUPacked.Previous
end
