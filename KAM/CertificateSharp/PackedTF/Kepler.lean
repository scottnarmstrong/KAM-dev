/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.Mono
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The Kepler witness, function level (`HD11964-PILOT.md` §6.3, new layer item 3)

The chart solves Kepler's equation `F - v₀ sin F + v₁ cos F = λ`: with `F = λ + φ`, the eccentric
correction `φ` is a fixed point of `T(ψ) = v₀ sin(λ + ψ) - v₁ cos(λ + ψ)`. A Taylor × Fourier
candidate `φ̃` (an exact polynomial) is validated by its residual:

* `fixed_point_ball`: if `‖T φ̃ - φ̃‖ ≤ ρ`, `T` is `κ`-Lipschitz (`κ < 1`) on the closed ball of
  radius `δ` about `φ̃`, and `ρ ≤ (1 - κ) δ`, then `T` has exactly one fixed point in that ball, within
  `ρ / (1 - κ)` of `φ̃` (Banach, `ContractingWith`);
* `TFRep.fixedPoint`: the same at every point of `T_ρ × D(1)`: the fixed-point function is enclosed by
  the candidate's coefficients with the remainder `ρ / (1 - κ)`;
* `kepler_lipschitz`: the Kepler map is `(‖a‖ + ‖b‖) e^B`-Lipschitz on a ball where
  `|Im (c + ψ)| ≤ B` (complex domain: `‖cos w‖, ‖sin w‖ ≤ e^{|Im w|}`).

The residual bound `ρ` comes from a Taylor × Fourier model of `φ̃ - T φ̃` (its `sin`/`cos` by the
packed exponential), the constants `‖a‖, ‖b‖, B` from sup bounds; that kernel computation is not
built here.
-/

@[expose] public noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM Complex Metric

/-- **Banach on a ball.** -/
theorem fixed_point_ball {T : ℂ → ℂ} {z0 : ℂ} {ρ δ κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1)
    (hρ : ‖T z0 - z0‖ ≤ ρ) (hδ : ρ ≤ (1 - κ) * δ)
    (hL : ∀ a ∈ closedBall z0 δ, ∀ b ∈ closedBall z0 δ, ‖T a - T b‖ ≤ κ * ‖a - b‖) :
    ∃ z ∈ closedBall z0 δ, T z = z ∧ ‖z - z0‖ ≤ ρ / (1 - κ) ∧
      ∀ y ∈ closedBall z0 δ, T y = y → y = z := by
  have hpos : 0 < 1 - κ := by linarith
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hρ
  have hδ0 : 0 ≤ δ := by nlinarith
  have hz0 : z0 ∈ closedBall z0 δ := mem_closedBall_self hδ0
  have hmaps : Set.MapsTo T (closedBall z0 δ) (closedBall z0 δ) := by
    intro a ha
    rw [mem_closedBall, dist_eq_norm] at ha ⊢
    have h1 := hL a (by rw [mem_closedBall, dist_eq_norm]; exact ha) z0 hz0
    calc ‖T a - z0‖ = ‖(T a - T z0) + (T z0 - z0)‖ := by ring_nf
      _ ≤ κ * ‖a - z0‖ + ρ := (norm_add_le _ _).trans (add_le_add h1 hρ)
      _ ≤ κ * δ + ρ := by gcongr
      _ ≤ δ := by linarith
  have : CompleteSpace (closedBall z0 δ) := isClosed_closedBall.completeSpace_coe
  have : Nonempty (closedBall z0 δ) := ⟨⟨z0, hz0⟩⟩
  have hc : ContractingWith ⟨κ, hκ0⟩ (hmaps.restrict T (closedBall z0 δ) (closedBall z0 δ)) := by
    refine ⟨by exact_mod_cast hκ, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact hL a.1 a.2 b.1 b.2
  set z := ContractingWith.fixedPoint _ hc
  have hfix : T z.1 = z.1 := congrArg Subtype.val hc.fixedPoint_isFixedPt
  refine ⟨z.1, z.2, hfix, ?_, fun y hy hTy => ?_⟩
  · have h := hc.dist_fixedPoint_le ⟨z0, hz0⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_comm, dist_eq_norm, dist_eq_norm] at h
    simp only [Set.MapsTo.val_restrict_apply] at h
    rw [norm_sub_rev (T z0)] at hρ
    exact h.trans (div_le_div_of_nonneg_right hρ hpos.le)
  · exact congrArg Subtype.val (hc.fixedPoint_unique (x := ⟨y, hy⟩) (Subtype.ext hTy))

variable {n d M : ℕ} {ρ : ℝ} {mons : ℕ → List ℕ}

/-- **The fixed-point witness on `T_ρ × D(1)`.** -/
theorem TFRep.fixedPoint {φ : ℕ → (Fin n → ℂ) → ℂ} {T : (Fin n → ℂ) → (Fin d → ℂ) → ℂ → ℂ}
    {r δ κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1) (hδ : r ≤ (1 - κ) * δ)
    (hres : ∀ θ ∈ complexStrip n ρ, ∀ u ∈ polyDisc d 1,
      ‖T θ u (tfPoly M mons φ θ u) - tfPoly M mons φ θ u‖ ≤ r)
    (hL : ∀ θ ∈ complexStrip n ρ, ∀ u ∈ polyDisc d 1,
      ∀ a ∈ closedBall (tfPoly M mons φ θ u) δ, ∀ b ∈ closedBall (tfPoly M mons φ θ u) δ,
        ‖T θ u a - T θ u b‖ ≤ κ * ‖a - b‖) :
    ∃ g : (Fin n → ℂ) → (Fin d → ℂ) → ℂ,
      (∀ θ ∈ complexStrip n ρ, ∀ u ∈ polyDisc d 1, T θ u (g θ u) = g θ u ∧
        ∀ y ∈ closedBall (tfPoly M mons φ θ u) δ, T θ u y = y → y = g θ u) ∧
      TFRep n d ρ M mons φ (r / (1 - κ)) g := by
  have h : ∀ θ u, ∃ z : ℂ, θ ∈ complexStrip n ρ → u ∈ polyDisc d 1 →
      T θ u z = z ∧ (∀ y ∈ closedBall (tfPoly M mons φ θ u) δ, T θ u y = y → y = z) ∧
        ‖z - tfPoly M mons φ θ u‖ ≤ r / (1 - κ) := by
    intro θ u
    by_cases hθu : θ ∈ complexStrip n ρ ∧ u ∈ polyDisc d 1
    · obtain ⟨z, -, hz, hd, hu⟩ := fixed_point_ball hκ0 hκ (hres θ hθu.1 u hθu.2) hδ
        (hL θ hθu.1 u hθu.2)
      exact ⟨z, fun _ _ => ⟨hz, hu, hd⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hθu⟩
  choose g hg using h
  exact ⟨g, fun θ hθ u hu => ⟨(hg θ u hθ hu).1, (hg θ u hθ hu).2.1⟩,
    fun θ hθ u hu => (hg θ u hθ hu).2.2⟩

theorem norm_cos_le_exp (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h1 : ‖Complex.exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simp [neg_le_abs])
  have h2 : ‖Complex.exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simp [le_abs_self])
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have := norm_add_le (Complex.exp (w * I)) (Complex.exp (-w * I))
  linarith

theorem norm_sin_le_exp (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h1 : ‖Complex.exp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simp [neg_le_abs])
  have h2 : ‖Complex.exp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (by simp [le_abs_self])
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have := norm_sub_le (Complex.exp (-w * I)) (Complex.exp (w * I))
  linarith

/-- **The Kepler map is Lipschitz** on a ball where `|Im (c + ψ)| ≤ B`. -/
theorem kepler_lipschitz (a b c z0 : ℂ) {δ B : ℝ}
    (hB : ∀ w ∈ closedBall z0 δ, |(c + w).im| ≤ B) :
    ∀ x ∈ closedBall z0 δ, ∀ y ∈ closedBall z0 δ,
      ‖(a * Complex.sin (c + x) - b * Complex.cos (c + x)) -
          (a * Complex.sin (c + y) - b * Complex.cos (c + y))‖ ≤
        (‖a‖ + ‖b‖) * Real.exp B * ‖x - y‖ := by
  intro x hx y hy
  have hd : ∀ w ∈ closedBall z0 δ, HasDerivWithinAt
      (fun ψ => a * Complex.sin (c + ψ) - b * Complex.cos (c + ψ))
      (a * Complex.cos (c + w) + b * Complex.sin (c + w)) (closedBall z0 δ) w := by
    intro w _
    have hs := ((Complex.hasDerivAt_sin (c + w)).comp w ((hasDerivAt_id w).const_add c))
    have hc := ((Complex.hasDerivAt_cos (c + w)).comp w ((hasDerivAt_id w).const_add c))
    have := (hs.const_mul a).sub (hc.const_mul b)
    refine HasDerivAt.hasDerivWithinAt ?_
    convert this using 1
    · funext ψ
      simp
    · ring
  have hbd : ∀ w ∈ closedBall z0 δ,
      ‖a * Complex.cos (c + w) + b * Complex.sin (c + w)‖ ≤ (‖a‖ + ‖b‖) * Real.exp B := by
    intro w hw
    have hE : Real.exp |(c + w).im| ≤ Real.exp B := Real.exp_le_exp.mpr (hB w hw)
    calc ‖a * Complex.cos (c + w) + b * Complex.sin (c + w)‖
        ≤ ‖a‖ * ‖Complex.cos (c + w)‖ + ‖b‖ * ‖Complex.sin (c + w)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ ‖a‖ * Real.exp B + ‖b‖ * Real.exp B := by
          gcongr
          · exact (norm_cos_le_exp _).trans hE
          · exact (norm_sin_le_exp _).trans hE
      _ = (‖a‖ + ‖b‖) * Real.exp B := by ring
  have := (convex_closedBall z0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd hy hx
  exact this

end KAM.CertificateSharp.PackedTF
