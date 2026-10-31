/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Physical.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# LG00-PHYS: the chart `Ψ`, its derivative, analyticity and periodicity

`lg00Psi (θ, a) = (ξ, η)` is the chart of LG00 eq. (14) followed by the normal-mode matrices
(`ξ = Q⁻ᵀX`, `η = QY`, `X_k = √(2 I_k) cos 2πθ_k`, `Y_k = √(2 I_k) sin 2πθ_k`,
`I_k = I_c,k + ℓ a_k`), written with the total formula helpers `lg00Xi`, `lg00Eta`; on
`lg00PositivePhase` it is the source chart `lg00Chart` (`lg00Psi_eq_lg00Chart`).

On `lg00PositivePhase`:
* `analyticAt_lg00Psi`: `Ψ` is real-analytic;
* `lg00Psi_fderiv_apply`: its derivative is the explicit `lg00dPsi` (with `ρ_k = √(2 I_k)`,
  `dX_k = (ℓ/ρ_k) cos 2πθ_k da_k - 2π ρ_k sin 2πθ_k dθ_k`,
  `dY_k = (ℓ/ρ_k) sin 2πθ_k da_k + 2π ρ_k cos 2πθ_k dθ_k`).

Everywhere: `lg00Psi_add_int`, `Ψ` is `ℤ²`-periodic in the angles.
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

/-- The chart `Ψ (θ, a) = (ξ, η)` on the whole phase space (total formula helpers; the source chart
`lg00Chart` on `lg00PositivePhase`). -/
def lg00Psi (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (lg00Xi p.1 p.2, lg00Eta p.1 p.2)

theorem lg00Psi_eq_lg00Chart (z : lg00PositivePhase) : lg00Psi z.val = lg00Chart z := rfl

/-- `ρ_k = √(2 I_k)`. -/
def lg00Rho (a : Fin 2 → ℝ) (k : Fin 2) : ℝ := Real.sqrt (2 * lg00Act a k)

theorem lg00Rho_pos {a : Fin 2 → ℝ} (ha : ∀ j, 0 < lg00Act a j) (k : Fin 2) : 0 < lg00Rho a k :=
  Real.sqrt_pos.2 (by linarith [ha k])

/-- The derivative of `X_k` at `p` in the direction `v`. -/
def lg00dX (p v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (k : Fin 2) : ℝ :=
  (lg00Ell : ℝ) / lg00Rho p.2 k * Real.cos (2 * Real.pi * p.1 k) * v.2 k -
    2 * Real.pi * lg00Rho p.2 k * Real.sin (2 * Real.pi * p.1 k) * v.1 k

/-- The derivative of `Y_k` at `p` in the direction `v`. -/
def lg00dY (p v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (k : Fin 2) : ℝ :=
  (lg00Ell : ℝ) / lg00Rho p.2 k * Real.sin (2 * Real.pi * p.1 k) * v.2 k +
    2 * Real.pi * lg00Rho p.2 k * Real.cos (2 * Real.pi * p.1 k) * v.1 k

/-- The derivative of the chart `Ψ` at `p` in the direction `v` (explicit). -/
def lg00dPsi (p v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (fun i => ∑ k, (lg00QinvT i k : ℝ) * lg00dX p v k,
    fun i => ∑ k, (lg00Q i k : ℝ) * lg00dY p v k)

/-! ### Analyticity -/

theorem analyticAt_coord_fst (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (k : Fin 2) :
    AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.1 k) p :=
  ((ContinuousLinearMap.proj k).comp
    (ContinuousLinearMap.fst ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).analyticAt p

theorem analyticAt_coord_snd (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (k : Fin 2) :
    AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.2 k) p :=
  ((ContinuousLinearMap.proj k).comp
    (ContinuousLinearMap.snd ℝ (Fin 2 → ℝ) (Fin 2 → ℝ))).analyticAt p

theorem analyticAt_two_lg00Act (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (k : Fin 2) :
    AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => 2 * lg00Act q.2 k) p :=
  analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul (analyticAt_coord_snd p k)))

theorem analyticAt_lg00Rho {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hp : p ∈ lg00PositivePhase)
    (k : Fin 2) : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => lg00Rho q.2 k) p :=
  ((analyticAt_two_lg00Act p k).contDiffAt.sqrt (by linarith [hp k])).analyticAt

theorem analyticAt_lg00X {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hp : p ∈ lg00PositivePhase)
    (k : Fin 2) : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => lg00X q.1 q.2 k) p := by
  have hc : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Real.cos (2 * Real.pi * q.1 k)) p :=
    Real.analyticAt_cos.comp (analyticAt_const.mul (analyticAt_coord_fst p k))
  exact (analyticAt_lg00Rho hp k).mul hc

theorem analyticAt_lg00Y {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hp : p ∈ lg00PositivePhase)
    (k : Fin 2) : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => lg00Y q.1 q.2 k) p := by
  have hs : AnalyticAt ℝ (fun q : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Real.sin (2 * Real.pi * q.1 k)) p :=
    Real.analyticAt_sin.comp (analyticAt_const.mul (analyticAt_coord_fst p k))
  exact (analyticAt_lg00Rho hp k).mul hs

/-- `Ψ` is real-analytic on the positive-action phase space. -/
theorem analyticAt_lg00Psi {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hp : p ∈ lg00PositivePhase) :
    AnalyticAt ℝ lg00Psi p := by
  refine AnalyticAt.prod (AnalyticAt.pi fun i => ?_) (AnalyticAt.pi fun i => ?_)
  · simp only [lg00Xi, Fin.sum_univ_two]
    exact (analyticAt_const.mul (analyticAt_lg00X hp 0)).add
      (analyticAt_const.mul (analyticAt_lg00X hp 1))
  · simp only [lg00Eta, Fin.sum_univ_two]
    exact (analyticAt_const.mul (analyticAt_lg00Y hp 0)).add
      (analyticAt_const.mul (analyticAt_lg00Y hp 1))

/-! ### The derivative -/

theorem hasDerivAt_lg00Rho_line {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hp : p ∈ lg00PositivePhase)
    (v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (k : Fin 2) :
    HasDerivAt (fun t : ℝ => lg00Rho (p + t • v).2 k)
      ((lg00Ell : ℝ) / lg00Rho p.2 k * v.2 k) 0 := by
  have hA : HasDerivAt (fun t : ℝ => 2 * ((lg00Ic k : ℝ) + lg00Ell * (p.2 k + t * v.2 k)))
      (2 * ((lg00Ell : ℝ) * (1 * v.2 k))) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).mul_const (v.2 k)).const_add (p.2 k)).const_mul
      (lg00Ell : ℝ)).const_add (lg00Ic k : ℝ) |>.const_mul 2
  have hA0 : 2 * ((lg00Ic k : ℝ) + lg00Ell * (p.2 k + 0 * v.2 k)) ≠ 0 := by
    have := hp k
    simp only [lg00Act] at this
    simp only [zero_mul, add_zero]
    linarith
  have hS := hA.sqrt hA0
  have hρ := (lg00Rho_pos hp k).ne'
  convert hS using 1
  · funext t
    simp [lg00Rho, lg00Act]
  · simp only [lg00Rho, lg00Act, zero_mul, add_zero] at hρ ⊢
    field_simp

theorem hasDerivAt_lg00X_line {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hp : p ∈ lg00PositivePhase)
    (v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (k : Fin 2) :
    HasDerivAt (fun t : ℝ => lg00X (p + t • v).1 (p + t • v).2 k) (lg00dX p v k) 0 := by
  have hC : HasDerivAt (fun t : ℝ => Real.cos (2 * Real.pi * (p.1 k + t * v.1 k)))
      (-Real.sin (2 * Real.pi * (p.1 k + 0 * v.1 k)) * (2 * Real.pi * (1 * v.1 k))) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (v.1 k)).const_add (p.1 k)).const_mul
      (2 * Real.pi) |>.cos
  have := (hasDerivAt_lg00Rho_line hp v k).mul hC
  convert this using 1
  · funext t
    simp [lg00X, lg00Rho]
  · simp only [lg00dX, zero_mul, add_zero, zero_smul]
    ring

theorem hasDerivAt_lg00Y_line {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hp : p ∈ lg00PositivePhase)
    (v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (k : Fin 2) :
    HasDerivAt (fun t : ℝ => lg00Y (p + t • v).1 (p + t • v).2 k) (lg00dY p v k) 0 := by
  have hS : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * (p.1 k + t * v.1 k)))
      (Real.cos (2 * Real.pi * (p.1 k + 0 * v.1 k)) * (2 * Real.pi * (1 * v.1 k))) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (v.1 k)).const_add (p.1 k)).const_mul
      (2 * Real.pi) |>.sin
  have := (hasDerivAt_lg00Rho_line hp v k).mul hS
  convert this using 1
  · funext t
    simp [lg00Y, lg00Rho]
  · simp only [lg00dY, zero_mul, add_zero, zero_smul]
    ring

/-- **The derivative of the chart** on the positive-action phase space is `lg00dPsi`. -/
theorem lg00Psi_fderiv_apply {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hp : p ∈ lg00PositivePhase)
    (v : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : fderiv ℝ lg00Psi p v = lg00dPsi p v := by
  have hd := (analyticAt_lg00Psi hp).differentiableAt
  have hline : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hl : HasFDerivAt lg00Psi (fderiv ℝ lg00Psi p) ((fun t : ℝ => p + t • v) 0) := by
    simpa using hd.hasFDerivAt
  have h1 := hl.comp_hasDerivAt (0 : ℝ) hline
  have h2 : HasDerivAt (fun t : ℝ => lg00Psi (p + t • v)) (lg00dPsi p v) 0 := by
    refine HasDerivAt.prodMk ?_ ?_
    · rw [hasDerivAt_pi]
      intro i
      simp only [lg00Xi, Fin.sum_univ_two]
      exact ((hasDerivAt_lg00X_line hp v 0).const_mul _).add
        ((hasDerivAt_lg00X_line hp v 1).const_mul _)
    · rw [hasDerivAt_pi]
      intro i
      simp only [lg00Eta, Fin.sum_univ_two]
      exact ((hasDerivAt_lg00Y_line hp v 0).const_mul _).add
        ((hasDerivAt_lg00Y_line hp v 1).const_mul _)
  exact h1.unique h2

/-! ### Periodicity -/

/-- `Ψ` is `ℤ²`-periodic in the angles. -/
theorem lg00Psi_add_int (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (m : Fin 2 → ℤ) :
    lg00Psi (p + (fun i => (m i : ℝ), 0)) = lg00Psi p := by
  have hX : ∀ k, lg00X (p.1 + fun i => (m i : ℝ)) p.2 k = lg00X p.1 p.2 k := by
    intro k
    simp only [lg00X, Pi.add_apply]
    rw [mul_add, show 2 * Real.pi * (m k : ℝ) = (m k : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  have hY : ∀ k, lg00Y (p.1 + fun i => (m i : ℝ)) p.2 k = lg00Y p.1 p.2 k := by
    intro k
    simp only [lg00Y, Pi.add_apply]
    rw [mul_add, show 2 * Real.pi * (m k : ℝ) = (m k : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_int_mul_two_pi]
  have h1 : lg00Xi (p.1 + fun i => (m i : ℝ)) p.2 = lg00Xi p.1 p.2 := by
    funext i
    simp only [lg00Xi, hX]
  have h2 : lg00Eta (p.1 + fun i => (m i : ℝ)) p.2 = lg00Eta p.1 p.2 := by
    funext i
    simp only [lg00Eta, hY]
  simp only [lg00Psi, Prod.fst_add, Prod.snd_add, add_zero, h1, h2]

end KAM.LG00Cert
