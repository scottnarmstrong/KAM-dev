/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.PlanarBands
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Enlarged vertex intervals. The outer bounds on the osculating
elements remain the ones of the original planar calculation.
-/

public section
noncomputable section
namespace SJSUQuadratic.Orbits
open SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarRecords PlanarSummary

@[expose] def enlarge (b : Band) : Band :=
  ⟨b.lo-1/10000,b.hi+1/10000,b.emin-2/100000,b.emax+2/100000⟩

@[expose] def enlarged (i : Fin 3) : Band := enlarge (nodeBands i)

theorem upper (i : Fin 3) : (nodeBands i).hi ≤ 20 := by
  fin_cases i <;> norm_num [three,nodeBands,asBand,nodeJ,nodeS,nodeU]

theorem sufficient (i : Fin 3) : Adequate (margins enlarged bands i) := by
  fin_cases i <;> constructor
  all_goals try apply Allowed.mk
  all_goals norm_num [margins,shell,speedCap,forceCap,three,enlarged,enlarge,nodeBands,bands,
    asBand,targetJ,targetS,targetU,nodeJ,nodeS,nodeU,
    Margins.axisSlope,Margins.alphaSlope,Margins.eccSlope,Band.peri,Band.apo]

end SJSUQuadratic.Orbits
end
