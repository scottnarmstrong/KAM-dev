/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Physical.HamIdentity
public import KAM.LG00Cert.Physical.Positivity
public import KAM.LG00Cert.Physical.Transport

/-!
# LG00-PHYS: the certified torus solves LG00's secular equations

`lg00_physical_orbits` (AUDIT-LG00-STMT-1 §6): from the statement of `lg00_kamTorus` (taken as
the explicit hypothesis `h`, the exact conjunction; the draft theorem itself is quarantined and not
imported), the image `L = Ψ ∘ Re K∞` of the certified torus under LG00's chart is a real-analytic,
`ℤ²`-periodic parametrization on LG00's energy level `(ℓ/κ) E₀`, whose translates along `ω*` at
`s∞/(2πκ)` turns per year solve Hamilton's equations of LG00's (11) in LG00's (momentum `ξ`,
position `η`) order, with LG00's eq. (51) window on the same `s∞`; `L` is the source chart
`lg00Chart` applied to the certified torus, whose real points lie in the chart's domain.

The ingredients:
* the certificate's Hamiltonian is holomorphic on the square-root domain
  (`differentiableOn_lg00Cert_H`, from `reify_nonvanishing`), real at real points, and equal to
  the real `lg00Hc = (κ/ℓ) H₁₁∘Ψ` at the real positive-action points (`lg00_ham_identity`), so its
  complex field restricts to the real field of `lg00Hc` (`lg00_hamField_real`, by
  `KAM.hamiltonianVectorField_eq_of_real`);
* the real restriction `Re ∘ K∞ ∘ ι` is analytic, `ℤ²`-equivariant, with derivative the
  restriction of the complex one (`KAM.real_restriction`), and takes values in the chart's domain
  (`lg00_realRestriction_mem_positivePhase`);
* the chart transports the certificate's field to `2πκ` times LG00's (`lg00_transport`), and the
  invariance clause gives `D(Re K∞)(s∞ ω*) = X_Hc`, so the clock `τ = 2πκ t` gives LG00's flow.
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate KAM.LG00Cert.Physical Filter
open scoped Topology

/-! ### The certificate's Hamiltonian near the real positive-action points -/

theorem reify_lg00Ham_isSome : (reify lg00Ham).isSome = true := by
  decide +kernel

theorem isOpen_lg00SqrtDomain : IsOpen lg00SqrtDomain := by
  have : lg00SqrtDomain = ⋂ j : Fin 2,
      {z : (Fin 2 → ℂ) × (Fin 2 → ℂ) | 0 < (1 + ((lg00X0 j : ℚ) : ℂ) * z.2 j).re} := by
    ext z
    simp [lg00SqrtDomain]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by fun_prop)

/-- The certificate's Hamiltonian is holomorphic where both square-root operands have positive
real part. -/
theorem differentiableOn_lg00Cert_H : DifferentiableOn ℂ lg00Cert.H lg00SqrtDomain := by
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp reify_lg00Ham_isSome
  exact (lg00Ham.contDiffOn_eval isOpen_lg00SqrtDomain
    (reify_nonvanishing lg00Ham P hP)).differentiableOn (by simp)

theorem realInclusion₂_mem_lg00SqrtDomain {z : (Fin 2 → ℝ) × (Fin 2 → ℝ)}
    (hz : z ∈ lg00PositivePhase) : realInclusion₂ 2 z ∈ lg00SqrtDomain := by
  intro j
  have := one_add_lg00X0_pos hz j
  simpa using this

theorem isOpen_lg00PositivePhase : IsOpen lg00PositivePhase := by
  have : lg00PositivePhase = ⋂ j : Fin 2, {z : (Fin 2 → ℝ) × (Fin 2 → ℝ) | 0 < lg00Act z.2 j} := by
    ext z
    simp [lg00PositivePhase]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by unfold lg00Act; fun_prop)

/-- At a real positive-action point the certificate's Hamiltonian is the real `lg00Hc`
(`lg00_ham_identity`). -/
theorem lg00Cert_H_realInclusion₂ {z : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hz : z ∈ lg00PositivePhase) :
    lg00Cert.H (realInclusion₂ 2 z) = (lg00Hc z : ℂ) :=
  lg00_ham_identity z.1 z.2 hz

/-- At a real positive-action point the complex Hamiltonian field of the certificate is the real
Hamiltonian field of `lg00Hc`. -/
theorem lg00_hamField_real {z : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hz : z ∈ lg00PositivePhase) :
    realInclusion₂ 2 (hamiltonianVectorField lg00Hc z) =
      hamiltonianVectorFieldℂ lg00Cert.H (realInclusion₂ 2 z) := by
  refine hamiltonianVectorField_eq_of_real isOpen_lg00SqrtDomain differentiableOn_lg00Cert_H
    (fun y _ => lg00Ham.eval_real y.1 y.2) (realInclusion₂_mem_lg00SqrtDomain hz) ?_
  filter_upwards [isOpen_lg00PositivePhase.mem_nhds hz] with y hy
  rw [lg00Cert_H_realInclusion₂ hy, Complex.ofReal_re]

/-! ### The physical corollary -/

/-- **The certified torus solves LG00's secular Sun–Jupiter–Saturn equations** (AUDIT-LG00-STMT-1
§6). Given the statement of `lg00_kamTorus` (the exact conjunction, as the hypothesis `h`), there
are a real-analytic, `ℤ²`-periodic `L : ℝ² → ℝ² × ℝ²` and `s∞ ∈ (1, σ_ω)` such that

* `L` lies on LG00's energy level `H₁₁ = (ℓ/κ) E₀`;
* for every `θ`, the curve `τ ↦ L (θ + (τ s∞/(2πκ)) ω*)` (`τ` in years; the angle advances at
  `s∞ ω*/(2πκ)` turns per year, the physical angular frequency `(s∞/s) ω₂,centre (r′, 1)` rad/yr)
  solves Hamilton's equations of LG00's (11) in LG00's (momentum `ξ`, position `η`) order;
* the physical frequency satisfies LG00's eq. (51) window `|1 + ω₂/0.000259234375151694060| ≤
  5·10⁻¹⁰`, with `ω₂ = (s∞/s) ω₂,centre`;
* `L` is the source chart applied to a certified torus `K∞` with the same `s∞`
  (`lg00TorusWith lg00Cert lg00OmegaStar K∞ s∞`): its real restriction `Re ∘ K∞ ∘ ι` takes values
  in the chart's domain `lg00PositivePhase` and `L = Ψ ∘ Re K∞`. -/
theorem lg00_physical_orbits
    (h : (∀ θ a : Fin 2 → ℝ, (∀ j, 0 < lg00Act a j) →
      lg00Cert.H (fun j => (θ j : ℂ), fun j => (a j : ℂ)) =
        ((((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 (lg00Xi θ a) (lg00Eta θ a) : ℝ) : ℂ)) ∧
    ∃ (Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (sinf : ℝ),
      lg00TorusWith lg00Cert lg00OmegaStar Kinf sinf ∧
      |1 + (sinf / (lg00Cert.params.s : ℝ)) * (-0.000259234375151694060 : ℝ) /
        0.000259234375151694060| ≤ 5e-10) :
    ∃ (L : (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (sinf : ℝ),
      1 < sinf ∧ sinf < (lg00Cert.params.σω : ℝ) ∧
      AnalyticOnNhd ℝ L Set.univ ∧
      (∀ (θ : Fin 2 → ℝ) (k : Fin 2 → ℤ), L (θ + fun j => (k j : ℝ)) = L θ) ∧
      (∀ θ : Fin 2 → ℝ, lg00H11 (L θ).1 (L θ).2 =
        (((lg00Ell / lg00Kappa : ℚ) * lg00Cert.params.E0 : ℚ) : ℝ)) ∧
      (∀ (θ : Fin 2 → ℝ) (t : ℝ), HasDerivAt
        (fun u : ℝ => L (θ + (u * sinf / (2 * Real.pi * (lg00Kappa : ℝ))) • lg00OmegaStar))
        (lg00H11Field
          (L (θ + (t * sinf / (2 * Real.pi * (lg00Kappa : ℝ))) • lg00OmegaStar))) t) ∧
      |1 + (sinf / (lg00Cert.params.s : ℝ)) * (-0.000259234375151694060 : ℝ) /
        0.000259234375151694060| ≤ 5e-10 ∧
      ∃ Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ),
        lg00TorusWith lg00Cert lg00OmegaStar Kinf sinf ∧
        ∀ θ : Fin 2 → ℝ, realRestriction Kinf θ ∈ lg00PositivePhase ∧
          L θ = (lg00Xi (realRestriction Kinf θ).1 (realRestriction Kinf θ).2,
            lg00Eta (realRestriction Kinf θ).1 (realRestriction Kinf θ).2) := by
  obtain ⟨-, Kinf, sinf, hT, hwin⟩ := h
  have hT' := hT
  obtain ⟨h1, h2, hdiff, hprim, hreal, hinv, hen, hdom, -, -, -⟩ := hT'
  have hρ : (0 : ℝ) < (lg00Cert.params.rhoInf : ℝ) := by
    simp [lg00Cert, lg00Params]
  have hpos : ∀ x, realRestriction Kinf x ∈ lg00PositivePhase :=
    lg00_realRestriction_mem_positivePhase hdom
  have hKreal : ∀ x, Kinf (realInclusion 2 x) = realInclusion₂ 2 (realRestriction Kinf x) :=
    isRealOnReals_iff.mp hreal
  have hstrip : ∀ x : Fin 2 → ℝ, realInclusion 2 x ∈ complexStrip 2 lg00Cert.params.rhoInf :=
    realInclusion_mem_complexStrip hρ
  obtain ⟨hKan, hKd, -, hKper⟩ := real_restriction hρ hdiff hreal
  have hκ : (lg00Kappa : ℝ) ≠ 0 := by simp [lg00Kappa]
  have hl : (lg00Ell : ℝ) ≠ 0 := by simp [lg00Ell]
  refine ⟨fun θ => lg00Psi (realRestriction Kinf θ), sinf, h1, h2, ?_, ?_, ?_, ?_, hwin, Kinf, hT,
    fun θ => ⟨hpos θ, rfl⟩⟩
  · -- analyticity
    intro x _
    exact (analyticAt_lg00Psi (hpos x)).comp (hKan x (Set.mem_univ x))
  · -- periodicity
    intro θ k
    simp only [hKper hprim θ k, lg00Psi_add_int]
  · -- the energy level
    intro θ
    have he := hen _ (hstrip θ)
    rw [hKreal θ, lg00Cert_H_realInclusion₂ (hpos θ)] at he
    have he' : lg00Hc (realRestriction Kinf θ) = (lg00Cert.params.E0 : ℝ) := by exact_mod_cast he
    simp only [lg00Hc] at he'
    show lg00H11 (lg00Xi (realRestriction Kinf θ).1 (realRestriction Kinf θ).2)
      (lg00Eta (realRestriction Kinf θ).1 (realRestriction Kinf θ).2) = _
    have hk : ((lg00Kappa / lg00Ell : ℚ) : ℝ) ≠ 0 := by
      push_cast
      exact div_ne_zero hκ hl
    have hH : lg00H11 (lg00Xi (realRestriction Kinf θ).1 (realRestriction Kinf θ).2)
        (lg00Eta (realRestriction Kinf θ).1 (realRestriction Kinf θ).2) =
          (lg00Cert.params.E0 : ℝ) / ((lg00Kappa / lg00Ell : ℚ) : ℝ) := by
      rw [eq_div_iff hk, mul_comm]
      exact he'
    rw [hH]
    push_cast
    field_simp
  · -- Hamilton's equations
    intro θ t
    have hγ : HasDerivAt
        (fun u : ℝ => θ + (u * sinf / (2 * Real.pi * (lg00Kappa : ℝ))) • lg00OmegaStar)
        ((sinf / (2 * Real.pi * (lg00Kappa : ℝ))) • lg00OmegaStar) t := by
      have := (((hasDerivAt_id t).mul_const (sinf / (2 * Real.pi * (lg00Kappa : ℝ)))).smul_const
        lg00OmegaStar).const_add θ
      convert this using 1
      · funext u
        simp [mul_div_assoc]
      · simp
    set x := θ + (t * sinf / (2 * Real.pi * (lg00Kappa : ℝ))) • lg00OmegaStar with hx
    have hKx : HasFDerivAt (realRestriction Kinf) (fderiv ℝ (realRestriction Kinf) x) x :=
      (hKd x).1.hasFDerivAt
    have hΨx : HasFDerivAt lg00Psi (fderiv ℝ lg00Psi (realRestriction Kinf x))
        (realRestriction Kinf x) :=
      (analyticAt_lg00Psi (hpos x)).differentiableAt.hasFDerivAt
    have hcomp := (hΨx.comp x hKx).comp_hasDerivAt t hγ
    have hinvx : fderiv ℝ (realRestriction Kinf) x (sinf • lg00OmegaStar) =
        hamiltonianVectorField lg00Hc (realRestriction Kinf x) := by
      apply realInclusion₂_injective 2
      rw [(hKd x).2, lg00_hamField_real (hpos x), ← hKreal x]
      have hix := hinv _ (hstrip x)
      unfold invarianceError at hix
      exact (sub_eq_zero.mp hix).symm
    have hsmul : (sinf / (2 * Real.pi * (lg00Kappa : ℝ))) • lg00OmegaStar =
        (1 / (2 * Real.pi * (lg00Kappa : ℝ))) • (sinf • lg00OmegaStar) := by
      rw [smul_smul]
      congr 1
      ring
    have hval : lg00H11Field (lg00Psi (realRestriction Kinf x)) =
        ((fderiv ℝ lg00Psi (realRestriction Kinf x)).comp (fderiv ℝ (realRestriction Kinf) x))
          ((sinf / (2 * Real.pi * (lg00Kappa : ℝ))) • lg00OmegaStar) := by
      rw [ContinuousLinearMap.comp_apply, hsmul, map_smul, hinvx, map_smul,
        lg00_transport (hpos x), smul_smul, one_div_mul_cancel (by positivity), one_smul]
    rw [hval]
    exact hcomp

end KAM.LG00Cert
