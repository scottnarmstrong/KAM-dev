/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Kepler.NoCrossing
public import SJSUFull.Long.Design
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
Windows for a stronger observation test. The windows are chosen with
room for the reading error and for motion between adjacent vertices.
They recover the same outer bands as the shorter planar theorem.
-/

public section
noncomputable section
namespace SJSULong.Observed
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.Canonical SJSUAnalysis.PlanarModel
open SJSURational SJSUAnalysis.PlanarRecords

/-- Axis and eccentricity limits are supplied in units of one ten-thousandth. -/
@[expose] def window (a b e f : ℕ) : Reading :=
  ⟨⟨2^48*10000/b,2^48*10000/a⟩,⟨2^48*e^2/10^8,2^48*f^2/10^8⟩⟩

@[expose] def windows : Fin 3 → Reading :=
  three (window 51995 52065 256 624) (window 95060 95990 66 904)
    (window 190910 193390 21 679)

@[expose] def vertices : Fin 3 → Band :=
  three ⟨5199/1000,5207/1000,255/10000,625/10000⟩
    ⟨9505/1000,9600/1000,65/10000,905/10000⟩ ⟨1909/100,1934/100,2/1000,68/1000⟩

theorem fits (i : Fin 3) : Fits (windows i) (vertices i) := by
  fin_cases i <;> constructor <;>
    norm_num [windows,window,three,vertices,Grid.lower,Grid.upper]

theorem marginsFit (i : Fin 3) : Adequate (margins vertices bands i) := by
  fin_cases i <;> constructor
  all_goals try apply Allowed.mk
  all_goals norm_num [margins,shell,speedCap,forceCap,three,vertices,bands,asBand,
    PlanarSummary.targetJ,PlanarSummary.targetS,PlanarSummary.targetU,Margins.axisSlope,
    Margins.alphaSlope,Margins.eccSlope,Band.peri,Band.apo]

theorem passes {n : ℕ} (hN : 0 < n) {τ τ' : Trace 2} {x : State 2}
    (h : Enclosed (l^2) c x (years n) n (seen τ) (seen τ'))
    (hp : VertexReadings (l^2) c windows n (seen τ))
    (hn : VertexReadings (l^2) c windows n (seen τ')) :
    Stable (l^2) c x (-(years n)) (years n) bands := by
  exact stable h hN solar.physical (solar.sufficient marginsFit) finalAllowed
    (hp.nodes (by decide) solar.physical fits) (hn.nodes (by decide) solar.physical fits)

end SJSULong.Observed
end
