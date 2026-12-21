/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shear.Slope
public import SJSUFull.Shear.Tangent
public import SJSUFull.Analysis.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
The derivative of the rescaling family solves the linearized equation
on the exact orbit.
-/

public section
noncomputable section
namespace SJSUShear
open Set Filter SJSUAnalysis
open scoped Topology

variable {d : ℕ} {a b s t κ : ℝ} {c : Fin 3 → ℝ} {x : ℝ → State d}
variable {q : Configuration d}

abbrev jac := @SJSUAnalysis.tangent d

theorem derivative (h : Regime d κ c 1) (hq : Distances q) :
    Expansion (newton κ c) q (jac κ c q) := by
  intro u hu
  rw [jac,tangent_apply]
  simpa only [one_mul] using h.expansion hq hu

theorem degree (h : Expansion (newton κ c) q (jac κ c q)) :
    jac κ c q ((2:ℝ) • q) = (-4:ℝ) • newton κ c q := by
  have hq : HasDerivAt (fun r : ℝ ↦ r^2 • q) ((2:ℝ) • q) 1 := by
    have hh := ((hasDerivAt_id' (1:ℝ)).pow 2).smul_const q
    norm_num at hh
    exact hh
  have hv : HasDerivAt (fun r : ℝ ↦ (r^4)⁻¹ • newton κ c q)
      ((-4:ℝ) • newton κ c q) 1 := by
    have hh := (((hasDerivAt_id' (1:ℝ)).pow 4).inv (by norm_num)).smul_const (newton κ c q)
    norm_num at hh
    rw [neg_smul]
    exact hh
  have dh := h.deriv.comp_hasDerivAt_of_eq 1 hq (by simp)
  have he : (newton κ c ∘ (fun r : ℝ ↦ r^2 • q)) =ᶠ[𝓝 1]
      fun r : ℝ ↦ (r^4)⁻¹ • newton κ c q := by
    filter_upwards [lt_mem_nhds (show (0:ℝ) < 1 by norm_num)] with r hr
    exact newton_scale hr q
  exact dh.unique (hv.congr_of_eventuallyEq he)

theorem variation (h : Follows (newton κ c) x a b)
    (ht : t ∈ Icc a b) (hd : Expansion (newton κ c) (x t).1 (jac κ c (x t).1))
    (s : ℝ) : HasDerivWithinAt (tangent κ c x s)
      ((tangent κ c x s t).2,jac κ c (x t).1 (tangent κ c x s t).1) (Icc a b) t := by
  have hq := (ContinuousLinearMap.fst ℝ (Configuration d)
    (Configuration d)).hasFDerivAt.comp_hasDerivWithinAt t (h t ht)
  have hv := (ContinuousLinearMap.snd ℝ (Configuration d)
    (Configuration d)).hasFDerivAt.comp_hasDerivWithinAt t (h t ht)
  change HasDerivWithinAt (fun u ↦ (x u).1) (x t).2 _ _ at hq
  change HasDerivWithinAt (fun u ↦ (x u).2) (newton κ c (x t).1) _ _ at hv
  have ha := hd.deriv.comp_hasDerivWithinAt t hq
  have hc : HasDerivWithinAt (fun u ↦ -3*(u-s)) (-3) (Icc a b) t := by
    simpa using (((hasDerivAt_id' t).sub_const s).const_mul (-3)).hasDerivWithinAt
      (s := Icc a b)
  have hp := ((hc.smul hv).add (hq.const_smul (2:ℝ))).prodMk ((hc.smul ha).sub hv)
  change HasDerivWithinAt (tangent κ c x s)
    ((-3*(t-s)) • newton κ c (x t).1 + (-3:ℝ) • (x t).2 + (2:ℝ) • (x t).2,
     (-3*(t-s)) • jac κ c (x t).1 (x t).2 + (-3:ℝ) • newton κ c (x t).1 -
       newton κ c (x t).1) _ _ at hp
  convert hp using 1
  simp only [tangent,response,map_add,degree hd,map_smul,Prod.mk.injEq]
  constructor <;> module

end SJSUShear
end
