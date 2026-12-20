/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Models
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
The four planar elements per body are literal decimals. Kepler's equation
is solved over the reals before applying the canonical velocity convention.
-/
public section
noncomputable section
namespace SJSUAnalysis.PlanarModel
open Set Real Orbital Canonical

theorem kepler_distance {e M x y : ℝ} (he : e ∈ Icc (0:ℝ) (1/10)) (hy : y-e*sin y = M) :
    9 * |x-y| ≤ 10 * |x-e*sin x-M| := by
  have hh : |e * (sin x - sin y)| ≤ 1/10 * |x-y| := by
    rw [abs_mul,abs_of_nonneg he.1]
    exact mul_le_mul he.2 (abs_sin_sub_sin_le x y) (abs_nonneg _) (by norm_num)
  have h := abs_add_le (x-e*sin x-M) (e*(sin x-sin y))
  rw [show x-e*sin x-M + e*(sin x-sin y) = x-y by rw [← hy]; ring] at h
  linarith

theorem kepler_existsUnique {e : ℝ} (he : e ∈ Icc (0:ℝ) (1/10)) (M : ℝ) :
    ∃! E : ℝ, E-e*sin E = M := by
  have hc : Continuous (fun x : ℝ ↦ x-e*sin x) :=
    continuous_id.sub (continuous_const.mul continuous_sin)
  have hl : M - e - e*sin (M-e) ≤ M := by
    nlinarith [he.1,neg_one_le_sin (M-e)]
  have hu : M ≤ M + e - e*sin (M+e) := by
    nlinarith [he.1,sin_le_one (M+e)]
  obtain ⟨E,_,hE⟩ := intermediate_value_Icc (f := fun x ↦ x-e*sin x)
    (show M-e ≤ M+e by linarith [he.1]) hc.continuousOn ⟨hl,hu⟩
  refine ⟨E,hE,fun y hy ↦ sub_eq_zero.mp (abs_eq_zero.mp ?_)⟩
  have h := kepler_distance (x := y) he hE
  rw [hy,sub_self,abs_zero] at h
  linarith [abs_nonneg (y-E)]

@[expose] def axis : Fin 3 → ℝ :=
  three 5.20463727204700266 9.54108529142232165 19.2231635458410572
@[expose] def mean : Fin 3 → ℝ :=
  three 3.04525729444853654 5.32199311882584869 0.19431922829271914
@[expose] def ecc : Fin 3 → ℝ :=
  three 0.04785365972484999 0.05460848595674678 0.04858667407651962
@[expose] def peri : Fin 3 → ℝ :=
  three 0.24927354029554571 1.61225062288036902 2.99374344439246487

theorem ecc_mem (i : Fin 3) : ecc i ∈ Icc (0:ℝ) (1/10) := by
  fin_cases i <;> norm_num [ecc,three]

@[expose] def anomaly (i : Fin 3) :=
  (kepler_existsUnique (ecc_mem i) (mean i)).exists.choose

theorem kepler (i : Fin 3) : anomaly i-ecc i*sin (anomaly i) = mean i :=
  (kepler_existsUnique (ecc_mem i) (mean i)).exists.choose_spec

@[expose] def rotate (x y w : ℝ) (k : Fin 2) :=
  if k = 0 then x*cos w-y*sin w else x*sin w+y*cos w

@[expose] def yfactor (i : Fin 3) := sqrt (1-ecc i*ecc i)

@[expose] def rate (i : Fin 3) :=
  sqrt (l^2*(1+c i)/(axis i*axis i*axis i))/(1-ecc i*cos (anomaly i))

@[expose] def positions (i : Fin 3) :=
  rotate (axis i*(cos (anomaly i)-ecc i)) (axis i*yfactor i*sin (anomaly i)) (peri i)

/-- The Sun's contribution to the relative velocity is added separately. -/
@[expose] def barycentric (i : Fin 3) (k : Fin 2) :=
  rotate (-axis i*sin (anomaly i)*rate i) (axis i*yfactor i*cos (anomaly i)*rate i)
    (peri i) k / (1+c i)

@[expose] def center : State 2 :=
  (positions,fun i k ↦ barycentric i k + ∑ j, c j*barycentric j k)
end SJSUAnalysis.PlanarModel
end
