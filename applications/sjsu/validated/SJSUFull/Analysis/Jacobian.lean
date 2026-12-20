/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Force
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-! A continuous linear map for the Cartesian variation equation. -/
public section
noncomputable section
namespace SJSUAnalysis
open Edge
variable {d : ℕ}

theorem Edge.jac_add (κ : ℝ) (x u v : Vec d) :
    jac κ x (u+v) = jac κ x u + jac κ x v := by
  ext i
  simp only [jac,M,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,Finset.sum_add_distrib]
  ring

theorem Edge.jac_smul (κ : ℝ) (x u : Vec d) (r : ℝ) :
    jac κ x (r • u) = r • jac κ x u := by
  have he : dot x (r • u) = r * dot x u := by
    simp only [dot,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  ext i
  simp only [jac,M,he,Pi.smul_apply,smul_eq_mul]
  ring

theorem assemble_add (c : Fin 3 → ℝ) (f h : Configuration d) (g k : Mutual d) :
    assemble c (f+h) (g+k) = assemble c f g + assemble c h k := by
  ext i : 1
  simp only [assemble, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  abel

theorem assemble_smul (c : Fin 3 → ℝ) (f : Configuration d) (g : Mutual d) (r : ℝ) :
    assemble c (r • f) (r • g) = r • assemble c f g := by
  ext i : 1
  simp only [assemble, Pi.smul_apply, smul_sub, smul_neg, Finset.smul_sum]
  simp only [smul_comm r]

@[expose] def tangent (κ : ℝ) (c : Fin 3 → ℝ) (q : Configuration d) :
    Configuration d →L[ℝ] Configuration d :=
  LinearMap.toContinuousLinearMap {
    toFun := newtonJac κ c q
    map_add' := by
      intro u v
      rw [newtonJac,newtonJac,newtonJac,← assemble_add]
      congr 1
      · funext i
        simp only [Pi.add_apply, jac_add]
      · funext i k
        simp only [Pi.add_apply, add_sub_add_comm, jac_add]
    map_smul' := by
      intro r u
      rw [RingHom.id_apply,newtonJac,newtonJac,← assemble_smul]
      congr 1
      · funext i
        simp only [Pi.smul_apply, jac_smul]
      · funext i k
        simp only [Pi.smul_apply,← smul_sub,jac_smul] }

theorem tangent_apply (κ : ℝ) (c : Fin 3 → ℝ) (q u : Configuration d) :
    tangent κ c q u = newtonJac κ c q u := rfl

end SJSUAnalysis
end
