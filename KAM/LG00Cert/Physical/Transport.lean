/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Physical.Chart
public import KAM.Frozen.Defs.HamiltonianVectorField

/-!
# LG00-PHYS: the chart carries the certificate's flow to LG00's, at clock `2πκ`

AUDIT-LG00-STMT-1 §3: `Ψ*(Σ dξ∧dη) = 2πℓ Σ da∧dθ` and `Hc = (κ/ℓ) H₁₁∘Ψ` give
`DΨ X_Hc = 2πκ X_H₁₁∘Ψ`. Here this is proved without differential forms, as an identity of
vectors (`lg00_transport`): at every point of `lg00PositivePhase`,
`DΨ(p) (hamiltonianVectorField lg00Hc p) = (2πκ) • lg00H11Field (Ψ p)`, where `lg00Hc` is the
real form `(κ/ℓ) H₁₁∘Ψ` of the certificate's Hamiltonian and `hamiltonianVectorField` the frozen
real field `(∂_a, -∂_θ)` (`KAM/Frozen/Defs/HamiltonianVectorField.lean`).

The computation (`transport_algebra`, `lg00dPsi_transport`): for any linear `g` (here
`g = DH₁₁(Ψ p)`), with `G = (Q⁻ᵀ)ᵀ g_ξ`, `E = Qᵀ g_η`, the field `(g∘DΨ(0, e_k), -g∘DΨ(e_k, 0))`
has `dX_k = -2πℓ E_k` and `dY_k = 2πℓ G_k` (`cos² + sin² = 1`, `(ℓ/ρ_k) ρ_k = ℓ`), and
`Q⁻ᵀ Qᵀ = 1` (`lg00QinvT_Q`, exact rationals) turns `(Q⁻ᵀ dX, Q dY)` into `2πℓ (-g_η, g_ξ)`.
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM

/-! ### The abstract algebra -/

/-- The transport identity for abstract `2 × 2` matrices with `R Qᵀ = 1`, one cosine–sine pair
per mode and `u_k ρ_k = ℓ`. -/
theorem transport_algebra (R Q : Fin 2 → Fin 2 → ℝ)
    (h00 : R 0 0 * Q 0 0 + R 0 1 * Q 0 1 = 1) (h01 : R 0 0 * Q 1 0 + R 0 1 * Q 1 1 = 0)
    (h10 : R 1 0 * Q 0 0 + R 1 1 * Q 0 1 = 0) (h11 : R 1 0 * Q 1 0 + R 1 1 * Q 1 1 = 1)
    (u ρ c s : Fin 2 → ℝ) (ℓ π' : ℝ) (hu : ∀ k, u k * ρ k = ℓ)
    (hcs : ∀ k, c k ^ 2 + s k ^ 2 = 1) (gξ gη V1 V2 : Fin 2 → ℝ)
    (hV1 : ∀ k, V1 k = u k * (c k * (R 0 k * gξ 0 + R 1 k * gξ 1) +
      s k * (Q 0 k * gη 0 + Q 1 k * gη 1)))
    (hV2 : ∀ k, V2 k = -(2 * π' * ρ k * (-(s k * (R 0 k * gξ 0 + R 1 k * gξ 1)) +
      c k * (Q 0 k * gη 0 + Q 1 k * gη 1)))) :
    (R 0 0 * (u 0 * c 0 * V2 0 - 2 * π' * ρ 0 * s 0 * V1 0) +
        R 0 1 * (u 1 * c 1 * V2 1 - 2 * π' * ρ 1 * s 1 * V1 1) = -(2 * π' * ℓ * gη 0) ∧
      R 1 0 * (u 0 * c 0 * V2 0 - 2 * π' * ρ 0 * s 0 * V1 0) +
        R 1 1 * (u 1 * c 1 * V2 1 - 2 * π' * ρ 1 * s 1 * V1 1) = -(2 * π' * ℓ * gη 1)) ∧
    (Q 0 0 * (u 0 * s 0 * V2 0 + 2 * π' * ρ 0 * c 0 * V1 0) +
        Q 0 1 * (u 1 * s 1 * V2 1 + 2 * π' * ρ 1 * c 1 * V1 1) = 2 * π' * ℓ * gξ 0 ∧
      Q 1 0 * (u 0 * s 0 * V2 0 + 2 * π' * ρ 0 * c 0 * V1 0) +
        Q 1 1 * (u 1 * s 1 * V2 1 + 2 * π' * ρ 1 * c 1 * V1 1) = 2 * π' * ℓ * gξ 1) := by
  have hX : ∀ k, u k * c k * V2 k - 2 * π' * ρ k * s k * V1 k =
      -(2 * π' * ℓ * (Q 0 k * gη 0 + Q 1 k * gη 1)) := by
    intro k
    rw [hV1, hV2]
    linear_combination (-(2 * π' * (Q 0 k * gη 0 + Q 1 k * gη 1) * (c k ^ 2 + s k ^ 2))) * hu k +
      (-(2 * π' * ℓ * (Q 0 k * gη 0 + Q 1 k * gη 1))) * hcs k
  have hY : ∀ k, u k * s k * V2 k + 2 * π' * ρ k * c k * V1 k =
      2 * π' * ℓ * (R 0 k * gξ 0 + R 1 k * gξ 1) := by
    intro k
    rw [hV1, hV2]
    linear_combination (2 * π' * (R 0 k * gξ 0 + R 1 k * gξ 1) * (c k ^ 2 + s k ^ 2)) * hu k +
      (2 * π' * ℓ * (R 0 k * gξ 0 + R 1 k * gξ 1)) * hcs k
  rw [hX 0, hX 1, hY 0, hY 1]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · linear_combination (-(2 * π' * ℓ * gη 0)) * h00 + (-(2 * π' * ℓ * gη 1)) * h01
  · linear_combination (-(2 * π' * ℓ * gη 0)) * h10 + (-(2 * π' * ℓ * gη 1)) * h11
  · linear_combination (2 * π' * ℓ * gξ 0) * h00 + (2 * π' * ℓ * gξ 1) * h10
  · linear_combination (2 * π' * ℓ * gξ 0) * h01 + (2 * π' * ℓ * gξ 1) * h11

/-! ### `Q⁻ᵀ Qᵀ = 1` (exact) -/

theorem lg00QinvT_Q_00 :
    (lg00QinvT 0 0 : ℝ) * lg00Q 0 0 + (lg00QinvT 0 1 : ℝ) * lg00Q 0 1 = 1 := by
  have h : (lg00QinvT 0 0 * lg00Q 0 0 + lg00QinvT 0 1 * lg00Q 0 1 : ℚ) = 1 := by decide +kernel
  exact_mod_cast h

theorem lg00QinvT_Q_01 :
    (lg00QinvT 0 0 : ℝ) * lg00Q 1 0 + (lg00QinvT 0 1 : ℝ) * lg00Q 1 1 = 0 := by
  have h : (lg00QinvT 0 0 * lg00Q 1 0 + lg00QinvT 0 1 * lg00Q 1 1 : ℚ) = 0 := by decide +kernel
  exact_mod_cast h

theorem lg00QinvT_Q_10 :
    (lg00QinvT 1 0 : ℝ) * lg00Q 0 0 + (lg00QinvT 1 1 : ℝ) * lg00Q 0 1 = 0 := by
  have h : (lg00QinvT 1 0 * lg00Q 0 0 + lg00QinvT 1 1 * lg00Q 0 1 : ℚ) = 0 := by decide +kernel
  exact_mod_cast h

theorem lg00QinvT_Q_11 :
    (lg00QinvT 1 0 : ℝ) * lg00Q 1 0 + (lg00QinvT 1 1 : ℝ) * lg00Q 1 1 = 1 := by
  have h : (lg00QinvT 1 0 * lg00Q 1 0 + lg00QinvT 1 1 * lg00Q 1 1 : ℚ) = 1 := by decide +kernel
  exact_mod_cast h

/-! ### The chart's derivative against a linear form -/

theorem lg00dPsi_fst_apply (p v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (i : Fin 2) :
    (lg00dPsi p v).1 i =
      (lg00QinvT i 0 : ℝ) * lg00dX p v 0 + (lg00QinvT i 1 : ℝ) * lg00dX p v 1 := by
  simp [lg00dPsi, Fin.sum_univ_two]

theorem lg00dPsi_snd_apply (p v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (i : Fin 2) :
    (lg00dPsi p v).2 i = (lg00Q i 0 : ℝ) * lg00dY p v 0 + (lg00Q i 1 : ℝ) * lg00dY p v 1 := by
  simp [lg00dPsi, Fin.sum_univ_two]

/-- A real-linear form on `ℝ² × ℝ²` in coordinates. -/
theorem clm_apply_eq (g : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ) (w : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    g w = w.1 0 * g (Pi.single 0 1, 0) + w.1 1 * g (Pi.single 1 1, 0) +
      w.2 0 * g (0, Pi.single 0 1) + w.2 1 * g (0, Pi.single 1 1) := by
  have hw : w = w.1 0 • ((Pi.single 0 1, 0) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) +
      w.1 1 • ((Pi.single 1 1, 0) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) +
      w.2 0 • ((0, Pi.single 0 1) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) +
      w.2 1 • ((0, Pi.single 1 1) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
    ext i <;> fin_cases i <;> simp
  conv_lhs => rw [hw]
  simp only [map_add, map_smul, smul_eq_mul]

theorem g_lg00dPsi_snd (p : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (g : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ) (k : Fin 2) :
    g (lg00dPsi p (0, Pi.single k 1)) =
      (lg00Ell : ℝ) / lg00Rho p.2 k * (Real.cos (2 * Real.pi * p.1 k) *
        ((lg00QinvT 0 k : ℝ) * g (Pi.single 0 1, 0) + (lg00QinvT 1 k : ℝ) * g (Pi.single 1 1, 0)) +
        Real.sin (2 * Real.pi * p.1 k) *
        ((lg00Q 0 k : ℝ) * g (0, Pi.single 0 1) + (lg00Q 1 k : ℝ) * g (0, Pi.single 1 1))) := by
  rw [clm_apply_eq]
  revert k
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
    simp [lg00dPsi, lg00dX, lg00dY, Fin.sum_univ_two] <;> ring

theorem g_lg00dPsi_fst (p : (Fin 2 → ℝ) × (Fin 2 → ℝ))
    (g : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ) (k : Fin 2) :
    -g (lg00dPsi p (Pi.single k 1, 0)) =
      -(2 * Real.pi * lg00Rho p.2 k * (-(Real.sin (2 * Real.pi * p.1 k) *
        ((lg00QinvT 0 k : ℝ) * g (Pi.single 0 1, 0) + (lg00QinvT 1 k : ℝ) * g (Pi.single 1 1, 0))) +
        Real.cos (2 * Real.pi * p.1 k) *
        ((lg00Q 0 k : ℝ) * g (0, Pi.single 0 1) + (lg00Q 1 k : ℝ) * g (0, Pi.single 1 1)))) := by
  rw [clm_apply_eq]
  revert k
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
    simp [lg00dPsi, lg00dX, lg00dY, Fin.sum_univ_two] <;> ring

/-- **The transport identity for the explicit derivative**: for every linear `g`,
`DΨ (g∘DΨ(0, e_k), -g∘DΨ(e_k, 0))_k = 2πℓ (-g(0, e_j), g(e_j, 0))_j`. -/
theorem lg00dPsi_transport {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hp : p ∈ lg00PositivePhase)
    (g : (Fin 2 → ℝ) × (Fin 2 → ℝ) →L[ℝ] ℝ) :
    lg00dPsi p (fun i => g (lg00dPsi p (0, Pi.single i 1)),
        fun i => -g (lg00dPsi p (Pi.single i 1, 0))) =
      (2 * Real.pi * (lg00Ell : ℝ)) • ((fun j => -g (0, Pi.single j 1),
        fun j => g (Pi.single j 1, 0)) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
  have key := transport_algebra (fun i k => (lg00QinvT i k : ℝ)) (fun i k => (lg00Q i k : ℝ))
    lg00QinvT_Q_00 lg00QinvT_Q_01 lg00QinvT_Q_10 lg00QinvT_Q_11
    (fun k => (lg00Ell : ℝ) / lg00Rho p.2 k) (fun k => lg00Rho p.2 k)
    (fun k => Real.cos (2 * Real.pi * p.1 k)) (fun k => Real.sin (2 * Real.pi * p.1 k))
    (lg00Ell : ℝ) Real.pi (fun k => div_mul_cancel₀ _ (lg00Rho_pos hp k).ne')
    (fun k => Real.cos_sq_add_sin_sq _)
    (fun j => g (Pi.single j 1, 0)) (fun j => g (0, Pi.single j 1))
    (fun i => g (lg00dPsi p (0, Pi.single i 1))) (fun i => -g (lg00dPsi p (Pi.single i 1, 0)))
    (g_lg00dPsi_snd p g) (g_lg00dPsi_fst p g)
  obtain ⟨⟨k0, k1⟩, k2, k3⟩ := key
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
      simp only [lg00dPsi_fst_apply, lg00dX, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    · linear_combination k0
    · linear_combination k1
  · revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
      simp only [lg00dPsi_snd_apply, lg00dY, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    · linear_combination k2
    · linear_combination k3

/-! ### The certificate's Hamiltonian in real form and the transport -/

/-- The real form `(κ/ℓ) H₁₁∘Ψ` of the certificate's Hamiltonian (conjunct 1 of `lg00_kamTorus`
identifies it with `lg00Cert.H` at real positive-action points). -/
def lg00Hc (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  ((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 (lg00Xi p.1 p.2) (lg00Eta p.1 p.2)

/-- LG00's (11) is differentiable (a polynomial). -/
theorem differentiable_lg00H11 :
    Differentiable ℝ (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) => lg00H11 w.1 w.2) := by
  unfold lg00H11
  generalize lg00H11Table = T
  induction T with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Differentiable.add (by fun_prop) ih

theorem lg00Hc_fderiv_apply {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hp : p ∈ lg00PositivePhase)
    (v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    fderiv ℝ lg00Hc p v = ((lg00Kappa / lg00Ell : ℚ) : ℝ) *
      fderiv ℝ (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) => lg00H11 w.1 w.2) (lg00Psi p)
        (lg00dPsi p v) := by
  have hH := (differentiable_lg00H11 (lg00Psi p)).hasFDerivAt
  have hΨ := (analyticAt_lg00Psi hp).differentiableAt.hasFDerivAt
  have hc : HasFDerivAt lg00Hc (((lg00Kappa / lg00Ell : ℚ) : ℝ) •
      (fderiv ℝ (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) => lg00H11 w.1 w.2) (lg00Psi p)).comp
        (fderiv ℝ lg00Psi p)) p :=
    (hH.comp p hΨ).const_mul _
  rw [hc.fderiv]
  simp [lg00Psi_fderiv_apply hp]

/-- **The transport identity** (AUDIT-LG00-STMT-1 §3, `DΨ X_Hc = 2πκ X_H₁₁∘Ψ`): on the
positive-action phase space, the chart's derivative carries the certificate's real Hamiltonian
field to `2πκ` times LG00's Hamilton field. -/
theorem lg00_transport {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hp : p ∈ lg00PositivePhase) :
    fderiv ℝ lg00Psi p (hamiltonianVectorField lg00Hc p) =
      (2 * Real.pi * (lg00Kappa : ℝ)) • lg00H11Field (lg00Psi p) := by
  set g := fderiv ℝ (fun w : (Fin 2 → ℝ) × (Fin 2 → ℝ) => lg00H11 w.1 w.2) (lg00Psi p) with hg
  have hX : hamiltonianVectorField lg00Hc p = ((lg00Kappa / lg00Ell : ℚ) : ℝ) •
      ((fun i => g (lg00dPsi p (0, Pi.single i 1)),
        fun i => -g (lg00dPsi p (Pi.single i 1, 0))) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      simp [hamiltonianVectorField, lg00Hc_fderiv_apply hp, hg]
  rw [hX, map_smul, lg00Psi_fderiv_apply hp, lg00dPsi_transport hp g, smul_smul]
  have hl : (lg00Ell : ℝ) ≠ 0 := by simp [lg00Ell]
  have hk : ((lg00Kappa / lg00Ell : ℚ) : ℝ) * (2 * Real.pi * lg00Ell) =
      2 * Real.pi * lg00Kappa := by
    push_cast
    field_simp
  rw [hk]
  rfl

end KAM.LG00Cert
