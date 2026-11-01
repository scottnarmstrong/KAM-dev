/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Confinement.Check.InitEval

/-!
# LG00-CONF: the enclosures of the initial point's amplitudes

`lg00RhoData`: rational bounds `ρ_lo ≤ ρⱼ ≤ ρ_hi` of the amplitudes `ρⱼ = √(X₀ⱼ² + Y₀ⱼ²)` of the
Table 3 point's normal modes (`ρ₀ ≈ 0.0359891`, `ρ₁ ≈ 0.0258326`), to `10⁻⁴⁴`. They depend only on
the initial point, not on any certificate; `lg00RhoData_check` verifies them (`decide +kernel`).
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM.Application.Confinement

/-- The amplitudes of the Table 3 point, enclosed to `10⁻⁴⁴`. -/
def lg00RhoData : InitAngleData where
  rhoLo := ![0.035989110738734050809406673742352279824011955 - 1 / 10 ^ 44,
    0.025832551418401191450853617424970454532665647 - 1 / 10 ^ 44]
  rhoHi := ![0.035989110738734050809406673742352279824011955 + 1 / 10 ^ 44,
    0.025832551418401191450853617424970454532665647 + 1 / 10 ^ 44]

theorem lg00RhoData_check : checkRhoEncl lg00RhoData = true := by
  decide +kernel

end LG00.Confinement
