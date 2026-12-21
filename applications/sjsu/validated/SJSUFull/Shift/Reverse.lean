/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Reverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Run a polynomial step from its final value with velocities negated.
The acceleration, variational and quadratic remainder tests are preserved.
The new initial bound comes from the far endpoint of the original step.
-/

public section
noncomputable section
namespace SJSUShift
open Set SJSUAnalysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] def backwards (t : ℝ) := 1/4 - t

theorem maps : MapsTo backwards window window := by
  intro t ht
  exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

theorem continuous_backwards : Continuous backwards :=
  continuous_const.sub continuous_id

@[expose] def reflect : (E × E) →L[ℝ] (E × E) :=
  (ContinuousLinearMap.fst ℝ E E).prod (-(ContinuousLinearMap.snd ℝ E E))

theorem reflect_apply (x : E × E) : reflect x = flip x := rfl

omit [NormedSpace ℝ E] in
theorem flip_norm (x : E × E) : ‖flip x‖ = ‖x‖ := by
  simp only [SJSUAnalysis.flip,Prod.norm_def,norm_neg]

@[expose] def mirror (v : Vertex E) : Vertex E :=
  ⟨flip v.center, reflect.comp v.frame⟩

@[expose] def last (j : Jet E) : Vertex E :=
  ⟨j.center (1/4),j.frame (1/4)⟩

@[expose] def reverse (j : Jet E) : Jet E where
  center t := flip (j.center (backwards t))
  accel t := j.accel (backwards t)
  linear t := j.linear (backwards t)
  frame t := reflect.comp (j.frame (backwards t))
  frameAccel t := j.frameAccel (backwards t)

theorem reverse_derivative {x : ℝ → E × E} {t : ℝ} {a : E}
    (hd : HasDerivWithinAt x ((x (backwards t)).2, a) window (backwards t)) :
    HasDerivWithinAt (fun s ↦ flip (x (backwards s)))
      ((flip (x (backwards t))).2, a) window t := by
  have du : HasDerivAt backwards (-1) t := (hasDerivAt_id' t).const_sub (1/4)
  have dy := hd.scomp t du.hasDerivWithinAt maps
  rw [neg_one_smul] at dy
  have dq := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t dy
  have dv := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t dy
  have result := dq.prodMk dv.neg
  change HasDerivWithinAt (fun s ↦ flip (x (backwards s)))
    (-(x (backwards t)).2, -(-a)) window t at result
  rw [neg_neg] at result
  exact result

variable {A : E → E} {ε D Q b b' c : ℝ} {j : Jet E}

theorem reverse_valid (h : Valid j A ε D Q b)
    (hc : Controlled (last j) b' c) : Valid (reverse j) A ε D Q b' := by
  refine ⟨h.ε_nonneg,h.ε_small,h.D_nonneg,h.Q_nonneg,hc.B_nonneg,
    fun t ht ↦ reverse_derivative (h.centerDeriv _ (maps ht)),
    h.accelCont.comp continuous_backwards.continuousOn maps,
    fun u hu ↦ (h.forceCont u hu).comp continuous_backwards.continuousOn maps,
    fun t ht ↦ h.forceLip _ (maps ht), fun t ht ↦ h.residual _ (maps ht),
    fun t ht ↦ h.operator _ (maps ht), fun t ht ↦ h.expansion _ (maps ht),
    fun t ht w ↦ reverse_derivative (x := fun s ↦ j.frame s w)
      (h.frameDeriv _ (maps ht) w), fun t ht ↦ h.variation _ (maps ht), ?_⟩
  intro w
  change ‖flip (j.frame (backwards 0) w)‖ ≤ _
  rw [flip_norm,backwards,sub_zero]
  exact hc.bound w

end SJSUShift
end
