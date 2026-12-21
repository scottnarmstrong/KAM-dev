/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Directions.Coordinates
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Comparison in physical position and velocity coordinates at fixed masses.
The inner parallelotope already has more than 10⁴⁷ times the volume of
the original cube. Its thin directions still require high precision.
-/

public section
noncomputable section
namespace SJSUDirections
open SJSUPacked SJSUAnalysis.PlanarModel MeasureTheory

theorem factor :
    |LinearMap.det scale| = (signedDet.natAbs:ℝ) * 10^252 / 2^1200 := by
  rw [scale_det,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (10^21 / 2^100:ℝ)^12),
    div_pow,← pow_mul,← pow_mul,div_mul_eq_mul_div,mul_comm,← Int.cast_abs,← Int.natCast_natAbs]
  rfl

theorem factor_bounds :
    111789 * 10^42 < |LinearMap.det scale| ∧ |LinearMap.det scale| < 111790 * 10^42 := by
  rw [factor,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  exact_mod_cast ratio

/-- Displacements before translation by the epoch state. -/
@[expose] def original : Set Phase := {x | ‖x‖ ≤ 1/10^21}

/-- The indicated determinant factor applies to a subset of the new region. -/
theorem subset : (fun x => center + x) '' (scale '' original) ⊆ {x | region x} := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have hn : ‖(10^21:ℝ) • x‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (show ‖x‖ ≤ 1/10^21 from hx) (by positivity)).trans
      (by norm_num)
  have he := parallelotope hn
  rw [map_smul] at he
  exact he

theorem volume_inside (m : Measure Phase) [m.IsAddHaarMeasure] :
    m ((fun x => center + x) '' (scale '' original)) =
    ENNReal.ofReal |LinearMap.det scale| * m {x | ‖x-center‖ ≤ 1/10^21} := by
  rw [Set.image_add_left,measure_preimage_add,m.addHaar_image_linearMap]
  have h : {x : Phase | ‖x-center‖ ≤ 1/10^21} = (fun x => -center + x) ⁻¹' original := by
    ext x
    simp only [Set.mem_ofPred,Set.mem_preimage,original,sub_eq_neg_add]
  rw [h,measure_preimage_add]

theorem volume_gain (m : Measure Phase) [m.IsAddHaarMeasure] :
    ENNReal.ofReal (111789 * 10^42) * m {x | ‖x-center‖ ≤ 1/10^21} ≤ m {x | region x} := by
  have hi := measure_mono (μ := m) subset
  rw [volume_inside] at hi
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal factor_bounds.1.le) _).trans hi

end SJSUDirections
end
