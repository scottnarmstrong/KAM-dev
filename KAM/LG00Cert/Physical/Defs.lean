/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Model
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# LG00-PHYS: Hamilton's equations of LG00's model

`lg00H11Field` is the Hamiltonian vector field of LG00's secular Hamiltonian (11) in LG00's
variables, in the order (momentum `ξ`, position `η`) of LG00 eq. (2): `ξ̇ = -∂_η H₁₁`,
`η̇ = ∂_ξ H₁₁` (time in years, the units of LG00 Table 1). It is the right-hand side of the
physical corollary `lg00_physical_orbits` (`KAM/LG00Cert/Physical/Orbits.lean`); the orientation
is derived from LG00 eq. (2) in AUDIT-LG00-STMT-1 §3.
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

/-- **Hamilton's equations of LG00's (11)** in LG00's (momentum `ξ`, position `η`) order:
the vector field `(ξ̇, η̇) = (-∂_η H₁₁, ∂_ξ H₁₁)` at the phase point `z = (ξ, η)`. -/
def lg00H11Field (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (fun j => -fderiv ℝ (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) => lg00H11 w.1 w.2) z (0, Pi.single j 1),
    fun j => fderiv ℝ (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) => lg00H11 w.1 w.2) z (Pi.single j 1, 0))

end KAM.LG00Cert
