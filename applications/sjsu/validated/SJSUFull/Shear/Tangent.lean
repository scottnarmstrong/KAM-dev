/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shear.Response
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.NormNum

/-!
The scale variation includes both position and velocity. It is the
one-sided derivative of a family of actual solutions on the same interval.
-/

public section
noncomputable section
namespace SJSUShear
open SJSUAnalysis Set

variable {d : ℕ} {a b s t κ : ℝ} {c : Fin 3 → ℝ} {x : ℝ → State d}

@[expose] def tangent (κ : ℝ) (c : Fin 3 → ℝ) (x : ℝ → State d) (s t : ℝ) :
    State d :=
  (response x s t,(-3*(t-s)) • newton κ c (x t).1 - (x t).2)

theorem tangent_at (κ : ℝ) (c : Fin 3 → ℝ) (x : ℝ → State d) (t : ℝ) :
    tangent κ c x t t = initial (x t) := by
  simp [tangent,response,initial]

theorem tangent_deriv (h : Orbit κ c x a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun r ↦ scaled s r x t) (tangent κ c x s t) (Ici 1) 1 := by
  have hv := (ContinuousLinearMap.snd ℝ (Configuration d)
    (Configuration d)).hasFDerivAt.comp_hasDerivWithinAt t (h.follows t ht)
  have he : t = oldTime s 1 t := by simp [oldTime]
  have maps : MapsTo (fun r ↦ oldTime s r t) (Ici 1) (Icc a b) :=
    fun _ hr ↦ oldTime_maps hs hr ht
  have hp := hv.scomp_of_eq 1 (time_deriv s t).hasDerivWithinAt maps he
  have h1 : HasDerivAt (fun r : ℝ ↦ r⁻¹) (-1) 1 := by
    have hr := (hasDerivAt_id' (1:ℝ)).inv one_ne_zero
    norm_num at hr
    exact hr
  have hh := h1.hasDerivWithinAt.smul hp
  change HasDerivWithinAt (fun r ↦ (scaled s r x t).2)
    ((1:ℝ)⁻¹ • ((-3*(t-s)) • newton κ c (x t).1) +
      (-1:ℝ) • (x (oldTime s 1 t)).2) _ _ at hh
  rw [inv_one,one_smul,← he,neg_one_smul,← sub_eq_add_neg] at hh
  exact (response_deriv h hs ht).prodMk hh

end SJSUShear
end
