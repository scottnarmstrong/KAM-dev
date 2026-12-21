/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Assembly
public import SJSUFull.Quadratic.Planar
public import SJSUFull.Analysis.Tolerances
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
Each ordered pair of columns of the second variation requires one
rational check. The tolerance per pair accounts for all 144 terms.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite
open SJSUAnalysis SJSURational SJSURational.Planar SJSUAnalysis.PlanarModel
variable {b : Local 2} {t : ℝ} {z : Orbit 2} {g : Terms}

abbrev Index := Label 2
abbrev ChartEntry (E : Type) := Index → Index → E

@[expose] def basic (b : Local 2) := PathCheck limits primary coeff b

theorem admissible : Admissible (realLimits limits) (2/10^32) (2/10^16) := by
  rw [tolerance]
  exact planarAdmissible

theorem basic.linear (h : basic b) (hz : channel z 22) (ht : t ∈ window) :
    ‖tangent (l^2) c (read b.q t) (read z t) -
      read (build coeff b.edges z mulJ) t‖ ≤ 1/10^9 := by
  have he := (PathCheck.sound h close).edges
  rw [tangent_apply,build_tangent]
  have hw : ‖read z t‖ ≤ (22:ℝ) := by simpa using hz.read_bound (by norm_num) ht
  apply (he.variation admissible gravitation (by decide) ht (read z t)).trans
  apply (mul_le_mul_of_nonneg_left hw
    (add_nonneg (mul_nonneg (by norm_num) admissible.mass)
      (mul_nonneg (by norm_num) admissible.nonneg))).trans
  norm_num [realLimits,limits,Tolerances.variation,Tolerances.radial,Radial.estimate]

structure ColumnTest (b : Local 2) (z : Orbit 2) (g : Terms) (i j : Index) : Prop where
  position : channel z 22
  terms : EdgeTerms b.q (b.y i) (b.y j) b.edges g
  defect : channel (build coeff b.edges z mulJ + g.total - speed (speed z)) (3/10^9)

theorem read_add (u v : Orbit 2) (t : ℝ) :
    read (u+v) t = read u t + read v t := by
  funext i j
  simp only [SJSURational.read,atLine,value,Pi.add_apply,map_add]

theorem ColumnTest.sound {i j : Index} (h : ColumnTest b z g i j)
    (hp : basic b) (ht : t ∈ window) :
    ‖tangent (l^2) c (read b.q t) (read z t) +
      curvature (l^2) c (read b.q t) (read (b.y i) t) (read (b.y j) t) -
      read (speed (speed z)) t‖ ≤ 6/10^9 := by
  have ht₁ := hp.linear h.position ht
  have ht₂ := h.terms.sound (PathCheck.edges hp) ht
  have ht₃ := h.defect.residual (by norm_num) ht
  rw [read_add] at ht₃
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (read (build coeff b.edges z mulJ) t + read g.total t) _).trans
  rw [add_sub_add_comm]
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add ht₁ ht₂)) ht₃).trans (by norm_num)

end SJSUQuadratic.Finite
end
