/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Force
public import SJSUFull.Quadratic.Chain
public import SJSUFull.Analysis.Checked
import Mathlib.Tactic.Abel

/-!
Numerical conditions on a position polynomial, its two variations and
the endpoint data for the planar Newtonian system. Only the nominal
functions appear in the residual estimates.
-/

public section
noncomputable section
namespace SJSUQuadratic
open SJSUAnalysis

abbrev Plane := Configuration 2
abbrev Phase := State 2

structure PolynomialData extends PathData 2 where
  bend : ℝ → Quad Phase
  curveAccel : ℝ → Phase → Plane

namespace PolynomialData
variable {κ ε D L B H : ℝ} {c : Fin 3 → ℝ} {p : PolynomialData}

@[expose] def trial (κ : ℝ) (c : Fin 3 → ℝ) (p : PolynomialData) : Trial Plane :=
  ⟨p.toPathData.jet κ c,p.bend,p.curveAccel,fun t ↦ curvature κ c (p.center t).1⟩

structure Test (p : PolynomialData) (κ : ℝ) (c : Fin 3 → ℝ) (ε D L : ℝ) : Prop where
  basic : Residuals κ c p.toPathData ε D
  derivative : ∀ t ∈ window, ∀ w,
    HasDerivWithinAt (fun s ↦ p.bend s w w)
      ((p.bend t w w).2,p.curveAccel t w) window t
  defect : ∀ t ∈ window, ∀ w,
    ‖tangent κ c (p.center t).1 (p.bend t w w).1 +
      curvature κ c (p.center t).1 (p.frame t w).1 (p.frame t w).1 -
        p.curveAccel t w‖ ≤ L*‖w‖^2

theorem Test.good (h : p.Test κ c ε D L) (reg : Regime 2 κ c 1)
    (he : 0 ≤ ε) (he' : ε ≤ 1/1000) (hd : 0 ≤ D) (hl : 0 ≤ L)
    {a b : Chart Plane} {C U V W : ℝ} (g : a.Good B C H)
    (meet : Meeting (p.trial κ c) a b U V W) :
    (p.trial κ c).Good (newton κ c) ε D L B H := by
  have hf (w : Phase) : ‖p.toPathData.frame 0 w‖ ≤ B*‖w‖ := by
    change ‖(p.trial κ c).toJet.frame 0 w‖ ≤ _
    rw [← meet.basic.initial]
    exact g.basis.bound _
  have hb : Bounded ((p.trial κ c).bend 0) H := by
    rw [← meet.initial]
    exact g.bound
  refine ⟨h.basic.valid reg he he' hd zero_le_one g.basis.B_nonneg hf,hl,hb,
    fun t ht ↦ curvature_le reg (h.basic.distance t ht),?_,h.derivative,h.defect⟩
  intro t ht u hu
  let q := (p.center t).1
  let A : Plane → Plane := newton κ c
  let M := tangent κ c q
  let Z := curvature κ c q
  have eq : A (q+u)-p.accel t-M u-Z u u =
      (A q-p.accel t)+(A (q+u)-A q-M u-Z u u) := by abel
  change ‖A (q+u)-p.accel t-M u-Z u u‖ ≤ _
  rw [eq]
  exact (norm_add_le _ _).trans
    (add_le_add (h.basic.state t ht) (remainder reg (h.basic.distance t ht) hu))

end PolynomialData
end SJSUQuadratic
end
