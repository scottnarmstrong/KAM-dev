/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Reflex
public import SJSUFull.Analysis.Extension
public import SJSUFull.Analysis.ContinuousBands
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Block Hamilton equations and the osculating elements after rescaling time. -/

public section
noncomputable section
namespace SJSUAnalysis.Canonical
open Set Edge Orbital
variable {d : ℕ} {l μ γ t : ℝ} {ν c : Fin 3 → ℝ} {x : ℝ → State d}

theorem momentum_deriv {v : ℝ → Configuration d} {a : Configuration d}
    (h : HasDerivAt v a t) (l : ℝ) (ν c : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun s ↦ momentum l ν c (v s) i) (momentum l ν c a i) t := by
  have hw : HasDerivAt (fun s ↦ weighted c (v s)) (weighted c a) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.mp h j).const_smul (c j)
  have hr := hw.const_smul (1/(1+∑ j, c j))
  exact ((hasDerivAt_pi.mp h i).sub hr).const_smul (ν i/l)

/-- Time in the transformed phase path is measured in canonical units. -/
@[expose] def convertPath (l : ℝ) (ν c : Fin 3 → ℝ) (x : ℝ → State d) (τ : ℝ) :=
  toCanonical l ν c (x (τ/l))

@[expose] def BlockEquation (μ : ℝ) (ν : Fin 3 → ℝ) (z : ℝ → State d) (s : ℝ) :=
  ∀ i, HasDerivAt (fun t ↦ (z t).1 i) (speed μ ν (z s).2 i) s ∧
    HasDerivAt (fun t ↦ (z t).2 i) (momentumRate μ ν (z s).1 i) s

theorem Scaling.convert_derivative (h : Scaling l μ ν c) {τ : ℝ}
    (dx : HasDerivAt x ((x (τ/l)).2, newton (l^2) c (x (τ/l)).1) (τ/l)) :
    BlockEquation μ ν (convertPath l ν c x) τ := by
  have dq :=
    (ContinuousLinearMap.fst ℝ (Configuration d) (Configuration d)).hasFDerivAt.comp_hasDerivAt
    (τ/l) dx
  have dv :=
    (ContinuousLinearMap.snd ℝ (Configuration d) (Configuration d)).hasFDerivAt.comp_hasDerivAt
    (τ/l) dx
  have dc := (hasDerivAt_id' τ).div_const l
  intro i
  constructor
  · change HasDerivAt (fun s ↦ (x (s/l)).1 i)
      (speed μ ν (momentum l ν c (x (τ/l)).2) i) τ
    rw [h.speed_eq]
    exact (hasDerivAt_pi.mp dq i).scomp τ dc
  · have pm := momentum_deriv dv l ν c i
    change HasDerivAt (fun s ↦ momentum l ν c (x (s/l)).2 i)
      (momentumRate μ ν (x (τ/l)).1 i) τ
    rw [← h.momentum_acceleration]
    exact pm.scomp τ dc

theorem scaled_square (r : ℝ) (v : Vec d) : sqLen (r • v) = r^2*sqLen v := by
  rw [← dot_self,dot_smul,dot_smul_right,dot_self,sq,mul_assoc]

theorem scaled_alpha (hl : 0 < l) (hg : 0 < γ) (q v : Vec d) :
    alpha γ q ((1/l) • v) = alpha (l^2*γ) q v := by
  rw [alpha,alpha,scaled_square]
  congr 1
  field_simp

theorem scaled_ecc (hl : 0 < l) (hg : 0 < γ) (q v : Vec d) :
    eccVec γ q ((1/l) • v) = eccVec (l^2*γ) q v := by
  rw [eccVec,eccVec,scaled_square,dot_smul_right,smul_smul]
  have e₁ : (1/l)^2*sqLen v/γ = sqLen v/(l^2*γ) := by field_simp
  have e₂ : (1/l*dot q v/γ)*(1/l) = dot q v/(l^2*γ) := by field_simp
  rw [e₁,e₂]

theorem scaling_within {q v : Vec d} {band : Band}
    (hl : 0 < l) (hg : 0 < γ) (hb : Within band (l^2*γ) q v) :
    Within band γ q ((1/l) • v) := by
  constructor
  · rw [scaled_alpha hl hg]; exact hb.pos
  · rw [axis,scaled_alpha hl hg]; exact hb.axis
  · rw [ecc,scaled_ecc hl hg]; exact hb.ecc

end SJSUAnalysis.Canonical
end
