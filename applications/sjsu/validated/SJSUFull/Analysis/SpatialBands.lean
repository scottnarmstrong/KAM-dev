/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Solar
public import SJSUFull.Analysis.SpatialRecords
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
The spatial recorded observables and their outward-rounded limits.
Input observations are still needed at the vertices of each pass.
-/
public section
noncomputable section
namespace SJSUAnalysis.SpatialRecords
open SpatialSummary Orbital

@[expose] def asBand (e : Elements) : Band :=
  ⟨e.lo,e.hi,e.emin,e.emax⟩

@[expose] def nodeBands : Fin 3 → Band :=
  three (asBand nodeJ) (asBand nodeS) (asBand nodeU)

@[expose] def bands : Fin 3 → Band :=
  three (asBand targetJ) (asBand targetS) (asBand targetU)

@[expose] def asReading (a e : SpatialSummary.Range) : Reading :=
  ⟨⟨a.low,a.high⟩,⟨e.low,e.high⟩⟩

@[expose] def readings : Fin 3 → Reading :=
  three (asReading both.aj both.ej) (asReading both.asat both.esat) (asReading both.au both.eu)

theorem finalAllowed (i : Fin 3) : Allowed (bands i) := by
  fin_cases i <;> constructor <;> norm_num [bands,three,asBand,targetJ,targetS,targetU]

theorem bandsFit (i : Fin 3) : Fits (readings i) (nodeBands i) := by
  fin_cases i <;> constructor <;>
    norm_num [readings,three,asReading,both,merge,join,forwardSummary,backwardSummary,
      Grid.lower,Grid.upper,min_def,max_def,nodeBands,asBand,nodeJ,nodeS,nodeU]

theorem adequate (i : Fin 3) : Adequate (margins nodeBands bands i) := by
  fin_cases i <;> constructor
  all_goals try apply Allowed.mk
  all_goals norm_num [margins,shell,speedCap,forceCap,three,nodeBands,bands,
    asBand,targetJ,targetS,targetU,nodeJ,nodeS,nodeU,
    Margins.axisSlope,Margins.alphaSlope,Margins.eccSlope,Band.peri,Band.apo]

/-- The outstanding numerical premises are conditions on the input data,
the local polynomials, vertex measurements and coverage of the logged extrema. -/
theorem stability {κ : ℝ} {c m : Fin 3 → ℝ} {z x₀ : State 3}
    {v v' : ℕ → Vertex (Configuration 3)}
    (solar : SolarData κ c) (hm : MassTest κ c m spatialTolerance)
    (hp : Evidence forwardRows forwardSummary κ m z v)
    (hn : Evidence backwardRows backwardSummary κ m (flip z) v')
    (vp : VertexReadings κ c readings 4000000 v)
    (vn : VertexReadings κ c readings 4000000 v')
    (hx : ‖x₀-z‖ ≤ 5/10^22) :
    Stable κ c x₀ (-1000000) 1000000 bands := by
  have h := enclosure hm hp hn hx
  have eq : (1000000:ℝ) = years 4000000 := by norm_num [years]
  rw [eq] at h
  rw [eq]
  exact stable h (by decide) solar.physical (solar.sufficient adequate) finalAllowed
    (vp.nodes (by decide) solar.physical bandsFit)
    (vn.nodes (by decide) solar.physical bandsFit)

end SJSUAnalysis.SpatialRecords
end
