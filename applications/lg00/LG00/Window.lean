/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# The frequency windows: shared lemmas

* `sqrt5Lo`, `sqrt5Hi`: a rational bracket of `√5` of width `10⁻¹⁵⁰` (`sqrt5Lo_le`,
  `sqrt5_le_hi`), for the enclosure of the reference frequencies `ω*`, `ω*″` in the certificates'
  boxes;
* `window_of`: the window `|1 + (s∞/s₀)(−w)/w| ≤ 5·10⁻¹⁰` of LG00 eq. (51) from the displacement
  clause `‖s∞ ω − s ω‖ ≤ d` of a certified torus, a lower bound `c ≤ ‖ω‖`, and `|s − s₀| ≤ δ` (the
  certificate's ray scalar `s = s₀ λ*` of a torus solved on the exact energy).
-/

@[expose] public section

namespace LG00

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

/-- **The eq. (51) window from the displacement clause.** If a certified torus has frequency
`s∞ ω` with `‖s∞ ω − s ω‖ ≤ d`, the scalar `s` is within `δ` of `s₀`, `c ≤ ‖ω‖` and
`d/c + δ ≤ 5·10⁻¹⁰ s₀`, then the physical `ω₂ = (s∞/s₀)(−w)` lies in the window
`|1 + ω₂/w| ≤ 5·10⁻¹⁰`. -/
theorem window_of {ω : Fin 2 → ℝ} {sinf s s₀ c d δ w : ℝ} (hw : w ≠ 0) (hs₀ : 0 < s₀) (hc : 0 < c)
    (hcω : c ≤ ‖ω‖) (h : ‖sinf • ω - s • ω‖ ≤ d) (hsd : |s - s₀| ≤ δ)
    (hfin : d / c + δ ≤ 5e-10 * s₀) :
    |1 + (sinf / s₀) * (-w) / w| ≤ 5e-10 := by
  rw [← sub_smul, norm_smul, Real.norm_eq_abs] at h
  have h1 : |sinf - s| * c ≤ d := (mul_le_mul_of_nonneg_left hcω (abs_nonneg _)).trans h
  have h2 : |sinf - s| ≤ d / c := by rw [le_div_iff₀ hc]; exact h1
  have e : 1 + sinf / s₀ * -w / w = (s₀ - sinf) / s₀ := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hs₀, div_le_iff₀ hs₀]
  calc |s₀ - sinf| = |(s₀ - s) + (s - sinf)| := by ring_nf
    _ ≤ |s₀ - s| + |s - sinf| := abs_add_le _ _
    _ ≤ δ + d / c := by
      rw [abs_sub_comm s₀ s, abs_sub_comm s sinf]
      exact add_le_add hsd h2
    _ ≤ 5e-10 * s₀ := by linarith

end LG00
