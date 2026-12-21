/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Kepler.Limits
public import SJSUFull.Analysis.Models
public import SJSUFull.Analysis.PlanarBands
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-! Concrete speed, semimajor axis and eccentricity limits for the planar model. -/

public section
noncomputable section
namespace SJSULP
open Set SJSUAnalysis SJSUAnalysis.Orbital SJSUAnalysis.PlanarModel
open SJSUAnalysis.PlanarRecords PlanarSummary

@[expose] def V : Fin 3 → ℝ := three (47/100) (36/100) (25/100)
@[expose] def H : ℝ := 565/10^6
@[expose] def B (i : Fin 3) := V i + H
@[expose] def D (i : Fin 3) := (∑ j, c j * B j) - c i * B i

@[expose] def target : Fin 3 → Band :=
  three ⟨518/100,523/100,23/1000,66/1000⟩
    ⟨945/100,966/100,1/1000,96/1000⟩ ⟨1896/100,1947/100,0,75/1000⟩

theorem Vpos (i : Fin 3) : 0 ≤ V i := by
  fin_cases i <;> norm_num [V,three]

theorem Hbound : ∑ i, c i * V i ≤ H := by
  norm_num [Fin.sum_univ_succ,c,V,three,H]

theorem Vbounds (i : Fin 3) :
    (1+c i)*(1+(bands i).emax) ≤ V i ^ 2 * (bands i).peri := by
  fin_cases i <;>
    norm_num [V,c,three,bands,asBand,targetJ,targetS,targetU,Band.peri]

theorem limits (i : Fin 3) :
    Limits (bands i) (target i) (error (c i) (B i) (D i) (V i)) := by
  fin_cases i <;> constructor
  all_goals try apply Allowed.mk
  all_goals norm_num [error,B,D,H,Fin.sum_univ_succ,V,c,three,bands,asBand,
    targetJ,targetS,targetU,target,Band.apo]

end SJSULP
