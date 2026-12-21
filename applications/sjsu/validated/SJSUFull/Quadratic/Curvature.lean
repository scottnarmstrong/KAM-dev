/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.PairBounds
public import SJSUFull.Analysis.Jacobian
public import SJSUFull.Quadratic.Contract

/-! Half the Hessian of the full moving-Sun acceleration. -/

public section
noncomputable section
namespace SJSUQuadratic
open SJSUAnalysis Gravity
variable {d : ℕ}

@[expose] def hessianTerm (κ : ℝ) (c : Fin 3 → ℝ) (q u v : Configuration d) :=
  assemble c (fun i ↦ pair κ (q i) (u i) (v i))
    (fun i j ↦ pair κ (q i-q j) (u i-u j) (v i-v j))

@[expose] def derivativeTerm (κ : ℝ) (c : Fin 3 → ℝ) (q u : Configuration d) :
    Configuration d →L[ℝ] Configuration d :=
  LinearMap.toContinuousLinearMap {
    toFun := hessianTerm κ c q u
    map_add' := by
      intro v w
      rw [hessianTerm,hessianTerm,hessianTerm,← assemble_add]
      congr 1
      · funext i
        simp only [Pi.add_apply,right_add]
      · funext i k
        simp only [Pi.add_apply,add_sub_add_comm,right_add]
    map_smul' := by
      intro r v
      rw [RingHom.id_apply,hessianTerm,hessianTerm,← assemble_smul]
      congr 1
      · funext i
        simp only [Pi.smul_apply,right_scale]
      · funext i k
        simp only [Pi.smul_apply,← smul_sub,right_scale] }

@[expose] def curvature (κ : ℝ) (c : Fin 3 → ℝ) (q : Configuration d) :
    Quad (Configuration d) :=
  LinearMap.toContinuousLinearMap {
    toFun := derivativeTerm κ c q
    map_add' := by
      intro u v
      apply ContinuousLinearMap.ext
      intro w
      change hessianTerm κ c q (u+v) w = hessianTerm κ c q u w + hessianTerm κ c q v w
      rw [hessianTerm,hessianTerm,hessianTerm,← assemble_add]
      congr 1
      · funext i
        simp only [Pi.add_apply,left_add]
      · funext i k
        simp only [Pi.add_apply,add_sub_add_comm,left_add]
    map_smul' := by
      intro r u
      rw [RingHom.id_apply]
      apply ContinuousLinearMap.ext
      intro w
      change hessianTerm κ c q (r • u) w = r • hessianTerm κ c q u w
      rw [hessianTerm,hessianTerm,← assemble_smul]
      congr 1
      · funext i
        simp only [Pi.smul_apply,left_scale]
      · funext i k
        simp only [Pi.smul_apply,← smul_sub,left_scale] }

theorem curvature_apply (κ : ℝ) (c : Fin 3 → ℝ) (q u v : Configuration d) :
    curvature κ c q u v = hessianTerm κ c q u v := rfl

end SJSUQuadratic
end
