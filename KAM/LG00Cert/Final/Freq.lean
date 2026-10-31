/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Data.Cert
public import KAM.LG00Cert.Model

/-!
# LG00-CERT final: the reference frequency

* `lg00_freqEncloses`: `lg00OmegaStar` lies in the certificate's box (a bracket of `√5` to
  `10⁻¹⁵⁰`, then exact rational inequalities);
* `lg00_diophantine`: the Diophantine premise at the certificate's `γ` and `τ`, from
  `isDiophantine_smul_rP`;
* `lg00_window`: a frequency `s∞ ω*` within `D ≤ 2·10⁻⁸` of `s ω*` lies in LG00's segment `Γ′`
  (eq. (51)): `|1 + ω₂/0.000259234375151694060| ≤ 5·10⁻¹⁰` for `ω₂ = (s∞/s) ω₂,centre`.
-/

@[expose] public section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.Planetary.LG00

/-- A lower rational bracket of `√5` (`⌊√5 · 10¹⁵⁰⌋ / 10¹⁵⁰`). -/
def sqrt5Lo : ℚ :=
  ((2236067977499789696409173668731276235440618359611525724270897245410520925637 * 10 ^ 75 +
    804899414414408378782274969508176150773783504253267724447073863586360121533 : ℕ) : ℚ) /
    ((10 ^ 150 : ℕ) : ℚ)

/-- An upper rational bracket of `√5` (`sqrt5Lo + 10⁻¹⁵⁰`). -/
def sqrt5Hi : ℚ := sqrt5Lo + 1 / ((10 ^ 150 : ℕ) : ℚ)

theorem sqrt5Lo_le : (sqrt5Lo : ℝ) ≤ Real.sqrt 5 := by
  apply Real.le_sqrt_of_sq_le
  have h : sqrt5Lo ^ 2 ≤ 5 := by decide +kernel
  exact_mod_cast h

theorem sqrt5_le_hi : Real.sqrt 5 ≤ (sqrt5Hi : ℝ) := by
  have h0 : (0 : ℚ) ≤ sqrt5Hi := by decide +kernel
  have h : 5 ≤ sqrt5Hi ^ 2 := by decide +kernel
  rw [Real.sqrt_le_left (by exact_mod_cast h0)]
  exact_mod_cast h

/-- **The reference frequency is in the certificate's box.** -/
theorem lg00_freqEncloses : FreqEncloses 2 lg00Cert.freqBox lg00OmegaStar := by
  intro i
  fin_cases i
  · show |lg00OmegaStar 0 - ((lgD1 : ℚ) : ℝ)| ≤ ((lgD2 : ℚ) : ℝ)
    have e : lg00OmegaStar 0 =
        ((-12961718757584703 / 312500312500000 : ℚ) : ℝ) *
          ((40910990645045 + Real.sqrt 5) / 72803604474722) := by
      simp [lg00OmegaStar, rP]
    rw [e]
    have hlo := sqrt5Lo_le
    have hhi := sqrt5_le_hi
    -- the expression is decreasing in `√5`: its values at the two ends of the bracket
    have n₁ : -lgD2 ≤ (-12961718757584703 / 312500312500000 : ℚ) *
        ((40910990645045 + sqrt5Hi) / 72803604474722) - lgD1 := by decide +kernel
    have n₂ : (-12961718757584703 / 312500312500000 : ℚ) *
        ((40910990645045 + sqrt5Lo) / 72803604474722) - lgD1 ≤ lgD2 := by decide +kernel
    have n₁' : (-(lgD2 : ℝ)) ≤ ((-12961718757584703 / 312500312500000 : ℚ) : ℝ) *
        ((40910990645045 + (sqrt5Hi : ℝ)) / 72803604474722) - (lgD1 : ℝ) := by exact_mod_cast n₁
    have n₂' : ((-12961718757584703 / 312500312500000 : ℚ) : ℝ) *
        ((40910990645045 + (sqrt5Lo : ℝ)) / 72803604474722) - (lgD1 : ℝ) ≤ (lgD2 : ℝ) := by
      exact_mod_cast n₂
    push_cast at n₁' n₂' ⊢
    rw [abs_le]
    constructor <;> nlinarith
  · show |lg00OmegaStar 1 - (((-12961718757584703 / 312500312500000 : ℚ) : ℚ) : ℝ)| ≤ ((0 : ℚ) : ℝ)
    simp [lg00OmegaStar]

/-- **The Diophantine premise** at the certificate's parameters. -/
theorem lg00_diophantine :
    IsDiophantine (lg00Cert.params.γ : ℝ) (lg00Cert.params.tau : ℝ) lg00OmegaStar := by
  have h := isDiophantine_smul_rP ((-12961718757584703 / 312500312500000 : ℚ) : ℝ)
  have hγ : lg00Cert.params.γ = 116655468818262327 / 12500012500000000 := by decide +kernel
  have hτ : lg00Cert.params.tau = 1 := by decide +kernel
  rw [hγ, hτ]
  have e : ((116655468818262327 / 12500012500000000 : ℚ) : ℝ) =
      9 / 40 * |((-12961718757584703 / 312500312500000 : ℚ) : ℝ)| := by
    rw [abs_of_neg (by norm_num)]
    push_cast
    norm_num
  rw [e, Nat.cast_one]
  exact h

/-- **The `Γ′` window.** A frequency `s∞ ω*` within `D ≤ 2·10⁻⁸` of `s ω*` (`s = 1 + 10⁻⁶`, the
certificate's ray scalar) has `ω₂ = (s∞/s) ω₂,centre` inside LG00's segment `Γ′` (eq. (51)). -/
theorem lg00_window {sinf D : ℝ} (hD : D ≤ 1 / 50000000)
    (h : ‖sinf • lg00OmegaStar - ((1000001 / 1000000 : ℚ) : ℝ) • lg00OmegaStar‖ ≤ D) :
    |1 + (sinf / ((1000001 / 1000000 : ℚ) : ℝ)) * (-0.000259234375151694060 : ℝ) /
      0.000259234375151694060| ≤ 5e-10 := by
  have hc : (12961718757584703 / 312500312500000 : ℝ) ≤ ‖lg00OmegaStar‖ := by
    have h1 := norm_le_pi_norm lg00OmegaStar 1
    have e : lg00OmegaStar 1 = ((-12961718757584703 / 312500312500000 : ℚ) : ℝ) := by
      simp [lg00OmegaStar]
    rw [e, Real.norm_eq_abs, abs_of_neg (by norm_num)] at h1
    push_cast at h1
    linarith
  rw [← sub_smul, norm_smul, Real.norm_eq_abs] at h
  have h2 : |sinf - ((1000001 / 1000000 : ℚ) : ℝ)| * (12961718757584703 / 312500312500000) ≤
      1 / 50000000 :=
    ((mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans h).trans hD
  push_cast at h2 ⊢
  have e : 1 + sinf / (1000001 / 1000000) * (-0.000259234375151694060 : ℝ) /
      0.000259234375151694060 = (1000001 / 1000000 - sinf) / (1000001 / 1000000) := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000001 / 1000000), abs_sub_comm,
    div_le_iff₀ (by norm_num : (0 : ℝ) < 1000001 / 1000000)]
  have h3 :
      |sinf - 1000001 / 1000000| ≤ (1 / 50000000) / (12961718757584703 / 312500312500000) := by
    rw [le_div_iff₀ (by norm_num)]
    exact h2
  calc |sinf - 1000001 / 1000000| ≤ (1 / 50000000) / (12961718757584703 / 312500312500000) := h3
    _ ≤ 5e-10 * (1000001 / 1000000) := by norm_num

end KAM.LG00Cert
