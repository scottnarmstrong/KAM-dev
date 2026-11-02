/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.CertificateSharp.PackedTF.ModelS
public import KAM.CertificateSharp.PackedTF.Kepler

/-!
# The packed exponential of a model (the Kepler leaves check, `HD11964-PILOT.md` §6.3)

The Kepler witness (`Kepler.lean`) validates a candidate eccentric correction `φ̃` by the residual
`φ̃ - T φ̃`, with `T(ψ) = v₀ sin(λ + ψ) - v₁ cos(λ + ψ)`. In the kernel, `sin(λ + φ̃)` and
`cos(λ + φ̃)` are the imaginary and real parts of `e^{iλ} e^{iφ̃}`: `e^{iλ}` is one character (an
exact packed node) and `e^{iφ̃}` is the truncated exponential series of the model, computed by the
blocks of `Block.lean` (products, dyadic scales `1/m!` rounded, sums). This file supplies the
analytic step:

* `TFModelS.cexp_of_partial`: a model of the partial sum `Σ_{m<N} G^m/m!` with `‖G‖ ≤ g ≤ 1` on
  `T_ρ × D(1)` is a model of `exp ∘ G`, with the remainder enlarged by
  `g^N (N + 1) / (N! N)` (`Complex.exp_bound`);
* `sin_eq_exp`, `cos_eq_exp`: `sin`, `cos` from `exp(± i w)` (combined by the linear blocks).
-/

@[expose] public noncomputable section

namespace KAM.CertificateSharp.PackedTF

open KAM KAM.Certificate KAM.Certificate.CertArith KAM.CertificateSharp.Packed

variable {α : Type} [CertArith α] {n : ℕ} {W : CertWeight} {jb : JBook} {d M : ℕ}
  {mons : ℕ → List ℕ}

/-- The remainder of the exponential series truncated at `N` terms, for `‖x‖ ≤ g ≤ 1`. -/
def expTail (g : ℝ) (N : ℕ) : ℝ := g ^ N * ((N.succ : ℝ) * (N.factorial * N : ℝ)⁻¹)

theorem norm_exp_sub_partial_le {x : ℂ} {g : ℝ} (hx : ‖x‖ ≤ g) (hg : g ≤ 1) {N : ℕ}
    (hN : 0 < N) :
    ‖Complex.exp x - ∑ m ∈ Finset.range N, x ^ m / m.factorial‖ ≤ expTail g N := by
  refine (Complex.exp_bound (hx.trans hg) hN).trans ?_
  unfold expTail
  have h0 : (0 : ℝ) ≤ (N.succ : ℝ) * (N.factorial * N : ℝ)⁻¹ := by positivity
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx N) h0

/-- **The exponential of a model** from the model of its truncated series. -/
theorem TFModelS.cexp_of_partial {ρ : ℝ} {N : ℕ} (hN : 0 < N) {g : ℝ} (hg : g ≤ 1)
    {G : (Fin n → ℂ) → (Fin d → ℂ) → ℂ}
    (hG : ∀ θ ∈ complexStrip n ρ, ∀ u ∈ polyDisc d 1, ‖G θ u‖ ≤ g) {nE : ℕ → JNode α} {r r' : α}
    (hE : TFModelS n W jb ρ d M mons nE r
      (fun θ u => ∑ m ∈ Finset.range N, G θ u ^ m / m.factorial))
    (hr : val r + expTail g N ≤ val r') :
    TFModelS n W jb ρ d M mons nE r' (fun θ u => Complex.exp (G θ u)) :=
  hE.perturb (fun θ hθ u hu => norm_exp_sub_partial_le (hG θ hθ u hu) hg hN) hr

/-- `sin w = (e^{iw} - e^{-iw}) / (2i)`: a model of `sin ∘ w` from models of `e^{± i w}` combined
by the linear blocks (as `-(i/2)(e^{iw} - e^{-iw})`). -/
theorem sin_eq_exp (w : ℂ) :
    Complex.sin w =
      -(Complex.I / 2) * (Complex.exp (w * Complex.I) - Complex.exp (-w * Complex.I)) := by
  rw [Complex.sin]
  field_simp
  ring_nf

/-- `cos w = (e^{iw} + e^{-iw}) / 2`. -/
theorem cos_eq_exp (w : ℂ) :
    Complex.cos w = (Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2 := by
  rw [Complex.cos]

end KAM.CertificateSharp.PackedTF
