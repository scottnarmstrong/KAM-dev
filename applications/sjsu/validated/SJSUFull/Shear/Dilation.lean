/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Motion
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The Newtonian four-body equations are invariant under a simultaneous
change of length and time. Scaling about a time s keeps that time fixed.
-/

public section
noncomputable section
namespace SJSUShear
open SJSUAnalysis Set

variable {d : ℕ} {a b s t κ r : ℝ} {c : Fin 3 → ℝ} {x : ℝ → State d}

/-- Dilation of phase space. -/
@[expose] def dilate (r : ℝ) (z : State d) : State d :=
  (r^2 • z.1,r⁻¹ • z.2)

@[expose] def oldTime (s r t : ℝ) := s + (t-s)/r^3

@[expose] def scaled (s r : ℝ) (x : ℝ → State d) (t : ℝ) :=
  dilate r (x (oldTime s r t))

theorem gravity_scale (hr : 0 < r) (q : Fin d → ℝ) :
    gravity κ (r^2 • q) = (r^4)⁻¹ • gravity κ q := by
  have hh : ∑ i, (r^2 • q) i ^ 2 = (r^2)^2 * ∑ i, q i ^ 2 := by
    rw [Finset.mul_sum]
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow]
  unfold gravity
  rw [hh, Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg r),smul_smul,smul_smul]
  congr 1
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_pow,mul_inv]
  field_simp

theorem newton_scale (hr : 0 < r) (q : Configuration d) :
    newton κ c (r^2 • q) = (r^4)⁻¹ • newton κ c q := by
  funext i
  simp only [newton,Pi.smul_apply,← smul_sub,gravity_scale hr]
  simp only [smul_sub,smul_neg,Finset.smul_sum]
  simp only [smul_comm ((r^4)⁻¹) (c _)]

theorem oldTime_maps (hs : s ∈ Icc a b) (hr : 1 ≤ r) :
    MapsTo (oldTime s r) (Icc a b) (Icc a b) := by
  have h3 : 1 ≤ r^3 := one_le_pow₀ hr
  have hp : 0 < r^3 := by linarith
  intro u hu
  simp only [oldTime,mem_Icc]
  constructor
  · rw [← sub_le_iff_le_add',le_div_iff₀ hp]
    linarith [mul_nonneg (sub_nonneg.mpr hs.1) (sub_nonneg.mpr h3),hu.1,hs.1]
  · rw [← le_sub_iff_add_le',div_le_iff₀ hp]
    linarith [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr h3),hu.2,hs.2]

theorem scaled_follows (h : Follows (newton κ c) x a b) (hs : s ∈ Icc a b)
    (hr : 1 ≤ r) : Follows (newton κ c) (scaled s r x) a b := by
  have hp : 0 < r := by linarith
  have maps := oldTime_maps hs hr
  intro u hu
  have ht : HasDerivAt (oldTime s r) (1/r^3) u :=
    (((hasDerivAt_id' u).sub_const s).div_const (r^3)).const_add s
  have hd := (h _ (maps hu)).scomp u ht.hasDerivWithinAt maps
  have hq := (ContinuousLinearMap.fst ℝ (Configuration d)
    (Configuration d)).hasFDerivAt.comp_hasDerivWithinAt u hd
  have hv := (ContinuousLinearMap.snd ℝ (Configuration d)
    (Configuration d)).hasFDerivAt.comp_hasDerivWithinAt u hd
  have hh := (hq.const_smul (r^2)).prodMk (hv.const_smul r⁻¹)
  change HasDerivWithinAt (scaled s r x)
    (r^2 • ((1/r^3) • (x (oldTime s r u)).2),
      r⁻¹ • ((1/r^3) • newton κ c (x (oldTime s r u)).1)) _ _ at hh
  rw [smul_smul,smul_smul,show r^2*(1/r^3) = r⁻¹ by field_simp,
    show r⁻¹*(1/r^3) = (r^4)⁻¹ by field_simp,← newton_scale hp] at hh
  exact hh

end SJSUShear
end
