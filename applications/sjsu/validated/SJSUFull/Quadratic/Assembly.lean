/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Clearing
public import SJSUFull.Quadratic.Curvature
import Mathlib.Tactic.NormNum

/-!
Assembly of the rational edge contributions to the second variation.
The estimate includes the conversion from the rational to the exact
mass ratios. No pair check is needed on the diagonal.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite
open SJSUAnalysis SJSURational SJSURational.Planar SJSUAnalysis.PlanarModel
open Polynomial
variable {x u v : Orbit 2} {b : Auxiliaries 2} {t : ℝ}

structure Terms where
  solar : Orbit 2
  pair : Fin 3 → Fin 3 → Line 2

@[expose] def Terms.total (g : Terms) : Orbit 2 :=
  fun i r ↦ -g.solar i r -
    (∑ j, C (coeff j)*g.solar j r) -
    ∑ j ∈ Finset.univ.erase i, C (coeff j)*g.pair i j r

theorem Terms.eval (g : Terms) (t : ℝ) :
    read g.total t =
      assemble (ratios coeff) (read g.solar t) (fun i j ↦ atLine (g.pair i j) t) := by
  funext i r
  simp only [total,SJSURational.read,atLine,value,map_sub,map_neg,map_sum,map_mul,aeval_C,
    assemble,Pi.sub_apply,Pi.neg_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ratios]
  rfl

structure EdgeTerms (x u v : Orbit 2) (b : Auxiliaries 2) (g : Terms) : Prop where
  solar : ∀ i, PairTest (x i) (u i) (v i) (g.solar i) (b.sun i)
  pair : ∀ i j, i ≠ j →
    PairTest (x i-x j) (u i-u j) (v i-v j) (g.pair i j) (b.pair i j)

theorem EdgeTerms.sound {g : Terms} (h : EdgeTerms x u v b g)
    (e : EdgeChecks limits primary x b) (ht : t ∈ window) :
    ‖curvature (l^2) c (read x t) (read u t) (read v t) - read g.total t‖ ≤ 2/10^9 := by
  rw [curvature_apply,hessianTerm,Terms.eval]
  refine le_trans (assemblyError (a := 100001) (b := 100001) (e := 1/10^9)
    (r := 1/10^9) gravitation.close gravitation.approx ?_ ?_ ?_ ?_) ?_
  · exact fun i ↦ (h.solar i).bound (e.star i) (by norm_num) ht
  · intro i j ne
    simpa only [SJSURational.read,signed_line] using (h.pair i j ne).bound (e.pair i j ne) le_rfl ht
  · exact fun i ↦ (h.solar i).sound (e.star i) (by norm_num) ht
  · intro i j ne
    simpa only [SJSURational.read,signed_line] using (h.pair i j ne).sound (e.pair i j ne) le_rfl ht
  norm_num [realLimits,limits]

end SJSUQuadratic.Finite
end
