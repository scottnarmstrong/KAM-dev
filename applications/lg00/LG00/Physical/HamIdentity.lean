/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Physical.Reify
public import LG00.Confinement.Facts

/-!
# The chart's Hamiltonian is LG00's (11)

`lg00Ham_identity : IsLG00Ham lg00Ham.eval`: at every real point `(θ, a)` with positive actions
`I_j = I_c,j + ℓ a_j`, the chart's `HamExpr` `lg00Ham` (sqrt form, shared by both tori) equals
`(κ/ℓ) H₁₁(ξ(θ, a), η(θ, a))`, LG00's 69-monomial polynomial (11) in the chart `Ψ` (LG00 eq. (14),
`ξ = Q⁻ᵀX`, `η = QY`). A certificate `c` with `c.ham = lg00Ham` has `c.H = lg00Ham.eval` by `rfl`,
so this is TF1 (`IsLG00Ham c.H`) and conjunct 1 of each torus theorem.

Proof (LG00-PHYS): both sides are polynomials in `σ_j = √(I_j/I_c,j)`, `cos 2πθ_j`, `sin 2πθ_j`
and `√2` (`LG00/Physical/Reify.lean`); the kernel checks (`decide +kernel`, exact rational
arithmetic) that their difference reduces to zero modulo `cos² + sin² = 1` and `√2² = 2`
(`hamCheck_eq_true`), and `Poly.eval_eq_of_check` turns this into the identity.
-/

@[expose] public noncomputable section

namespace LG00

open KAM KAM.Certificate LG00.Physical LG00.Confinement

/-- The kernel check of the 69-monomial identity passes. -/
theorem hamCheck_eq_true : hamCheck = true := by
  decide +kernel

/-- **LG00's Hamiltonian identity** for the chart's Hamiltonian: at every real point with positive
actions, `lg00Ham.eval (θ, a) = (κ/ℓ) H₁₁(ξ(θ, a), η(θ, a))`. -/
theorem lg00Ham_identity : IsLG00Ham lg00Ham.eval := by
  intro θ a hpos
  have hc := hamCheck_eq_true
  unfold hamCheck at hc
  split at hc
  · next P hP =>
    rw [reify_sound θ hpos lg00Ham P hP, Poly.eval_eq_of_check hc (lg00Env_rel θ a),
      eval_rhsPoly θ hpos]
  · exact absurd hc Bool.false_ne_true

end LG00
