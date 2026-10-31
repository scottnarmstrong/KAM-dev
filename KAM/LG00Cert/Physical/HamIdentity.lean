/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Physical.Reify
public import KAM.LG00Cert.Data.Cert

/-!
# LG00-PHYS: the certificate's Hamiltonian is LG00's (11) in the chart

`lg00_ham_identity`, conjunct 1 of `KAM.LG00Cert.lg00_kamTorus` verbatim: at every real point
`(θ, a)` with positive actions `I_j = I_c,j + ℓ a_j`, the certificate's Hamiltonian
`lg00Cert.H` (the `HamExpr` `lg00Ham`, sqrt form) equals `(κ/ℓ) H₁₁(ξ(θ, a), η(θ, a))`, LG00's
69-monomial polynomial (11) in the chart `Ψ` (LG00 eq. (14), `ξ = Q⁻ᵀX`, `η = QY`).

Proof: both sides are polynomials in `σ_j = √(I_j/I_c,j)`, `cos 2πθ_j`, `sin 2πθ_j` and `√2`
(`KAM/LG00Cert/Physical/Reify.lean`); the kernel checks (`decide +kernel`, exact rational
arithmetic, no native code) that their difference reduces to zero modulo `cos² + sin² = 1` and
`√2² = 2` (`hamCheck_eq_true`), and `Poly.eval_eq_of_check` turns this into the identity.
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.LG00Cert.Physical

/-- The kernel check of the 69-monomial identity passes. -/
theorem hamCheck_eq_true : hamCheck = true := by
  decide +kernel

/-- **LG00's Hamiltonian identity** (conjunct 1 of `lg00_kamTorus`): at every real point with
positive actions, `lg00Cert.H (θ, a) = (κ/ℓ) H₁₁(ξ(θ, a), η(θ, a))`. -/
theorem lg00_ham_identity :
    ∀ θ a : Fin 2 → ℝ, (∀ j, 0 < lg00Act a j) →
      lg00Cert.H (fun j => (θ j : ℂ), fun j => (a j : ℂ)) =
        ((((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 (lg00Xi θ a) (lg00Eta θ a) : ℝ) : ℂ) := by
  intro θ a hpos
  have hc := hamCheck_eq_true
  unfold hamCheck at hc
  split at hc
  · next P hP =>
    rw [show lg00Cert.H = lg00Ham.eval from rfl, reify_sound θ hpos lg00Ham P hP,
      Poly.eval_eq_of_check hc (lg00Env_rel θ a), eval_rhsPoly θ hpos]
  · exact absurd hc Bool.false_ne_true

end KAM.LG00Cert
