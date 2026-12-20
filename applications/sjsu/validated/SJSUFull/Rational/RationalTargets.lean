/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Rational.RationalUniform
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! A common choice of targets for testing longer runs. Numerical
observations still have to fall inside all six prescribed ranges. -/
public section
noncomputable section
namespace SJSURational.Long
open SJSUAnalysis SJSUAnalysis.Orbital

/-- Axis limits in thousandths, eccentricity ceiling in thousandths.
The integer division only appears in the proposed input condition. -/
@[expose] def grid (a b e : ℕ) : Reading :=
  ⟨⟨2^48*1000/b,2^48*1000/a⟩,⟨0,2^48*e^2/10^6⟩⟩

@[expose] def windows : Fin 3 → Reading :=
  three (grid 5181 5229 66) (grid 9451 9649 94) (grid 19001 19429 74)

@[expose] def vertices : Fin 3 → Band :=
  three ⟨518/100,523/100,0,67/1000⟩ ⟨945/100,965/100,0,95/1000⟩
    ⟨19,1943/100,0,75/1000⟩

@[expose] def bands : Fin 3 → Band :=
  three ⟨517/100,524/100,0,69/1000⟩ ⟨943/100,967/100,0,97/1000⟩
    ⟨1897/100,1945/100,0,76/1000⟩

theorem finalAllowed (i : Fin 3) : Allowed (bands i) := by
  fin_cases i <;> constructor <;> norm_num [bands,three]

theorem bandsFit (i : Fin 3) : Fits (windows i) (vertices i) := by
  fin_cases i <;> constructor <;>
    norm_num [windows,grid,three,vertices,Grid.lower,Grid.upper]

theorem adequate (i : Fin 3) : Adequate (margins vertices bands i) := by
  fin_cases i <;> constructor
  all_goals try apply Allowed.mk
  all_goals norm_num [margins,shell,speedCap,forceCap,three,vertices,bands,
    Margins.axisSlope,Margins.alphaSlope,Margins.eccSlope,Band.peri,Band.apo]

theorem stable {N : ℕ} {τ : Trace 2} {x₀ : State 2} {κ : ℝ} {μ : Fin 3 → ℝ}
    (h : ForwardEnclosed κ μ x₀ (years N) N (seen τ))
    (hN : 0 < N) (solar : SolarData κ μ) (hr : VertexReadings κ μ windows N (seen τ)) :
    Stable κ μ x₀ 0 (years N) bands :=
  positive_stable h hN solar.physical (solar.sufficient adequate) finalAllowed
    (hr.nodes (by decide) solar.physical bandsFit)

end SJSURational.Long
end
