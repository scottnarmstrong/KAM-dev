/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Confinement.CertTorus
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# LG00-CONF: the derivative facts from complex bounds, and uniqueness of LG00's solutions

* `lg00Hc_fderiv_act_eq`: at a real positive-action point of a domain `D` on which a Hamiltonian
  `h` with `IsLG00Ham h` (e.g. LG00's certificate Hamiltonian) is holomorphic and real
  (`IsRealHolo`), the action derivatives of `lg00Hc` are the real parts of the complex ones.
* `der₂_of_complex`, `der₁_of_complex`: the facts CF2 and CF3 of `LG00ConfFacts` from bounds of
  the complex derivatives on `D` (a ball pass of the certificate's jet on a polydisc over the box).
* `lg00_solution_unique_Ioo`: two solutions of Hamilton's equations of (11) on an open interval
  that agree at one time of it agree on the whole interval (`lg00H11Field` is analytic, hence
  locally Lipschitz; the agreement set is clopen in the interval); `lg00_solution_unique` is the
  global case.
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM.Application.Confinement

open Set Filter KAM KAM.Application
open scoped Topology

/-- The action derivatives of `lg00Hc` are the real parts of the complex ones. -/
theorem lg00Hc_fderiv_act_eq {D : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ))}
    {h : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hh : IsLG00Ham h) (hD : IsRealHolo D h) {p : Phase}
    (hp : p ∈ lg00PositivePhase) (hpD : realInclusion₂ 2 p ∈ D) (j : Fin 2) :
    fderiv ℝ lg00Hc p ((0 : Fin 2 → ℝ), Pi.single j 1) =
      (fderiv ℂ h (realInclusion₂ 2 p) ((0 : Fin 2 → ℂ), Pi.single j 1)).re := by
  have hev : lg00Hc =ᶠ[𝓝 p] realHam h := by
    filter_upwards [isOpen_lg00PositivePhase'.mem_nhds hp] with y hy
    exact (realHam_eq_lg00Hc hh hy).symm
  have hX := congrArg (fun v => v.1 j) (hD.realInclusion₂_hamiltonianVectorField hpD)
  simp only [realInclusion₂_apply, realInclusion_apply, hamiltonianVectorField,
    hamiltonianVectorFieldℂ] at hX
  rw [hev.fderiv_eq, realInclusion₂_apply, ← hX, Complex.ofReal_re]

/-- **CF2 from a complex bound** on a domain containing the real box. -/
theorem der₂_of_complex {D : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ))}
    {h : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hh : IsLG00Ham h) (hD : IsRealHolo D h)
    {α β : Fin 2 → ℝ} (hpos : ∀ j, 0 < (lg00Ic j : ℝ) + (lg00Ell : ℝ) * α j)
    (hsub : ∀ p ∈ boxSet α β, realInclusion₂ 2 p ∈ D) {m : ℝ}
    (hm : ∀ z ∈ D, (fderiv ℂ h z ((0 : Fin 2 → ℂ), Pi.single 1 1)).re ≤ -m) :
    ∀ p : Phase, p.2 ∈ Icc α β → fderiv ℝ lg00Hc p ((0 : Fin 2 → ℝ), Pi.single 1 1) ≤ -m :=
  fun p hp => by
    rw [lg00Hc_fderiv_act_eq hh hD (boxSet_subset_positivePhase hpos hp) (hsub p hp)]
    exact hm _ (hsub p hp)

/-- **CF3 from a complex bound** on a domain containing the real box. -/
theorem der₁_of_complex {D : Set ((Fin 2 → ℂ) × (Fin 2 → ℂ))}
    {h : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hh : IsLG00Ham h) (hD : IsRealHolo D h)
    {α β : Fin 2 → ℝ} (hpos : ∀ j, 0 < (lg00Ic j : ℝ) + (lg00Ell : ℝ) * α j)
    (hsub : ∀ p ∈ boxSet α β, realInclusion₂ 2 p ∈ D) {M : ℝ}
    (hM : ∀ z ∈ D, ‖fderiv ℂ h z ((0 : Fin 2 → ℂ), Pi.single 0 1)‖ ≤ M) :
    ∀ p : Phase, p.2 ∈ Icc α β → |fderiv ℝ lg00Hc p ((0 : Fin 2 → ℝ), Pi.single 0 1)| ≤ M :=
  fun p hp => by
    rw [lg00Hc_fderiv_act_eq hh hD (boxSet_subset_positivePhase hpos hp) (hsub p hp)]
    exact (Complex.abs_re_le_norm _).trans (hM _ (hsub p hp))

/-! ### Uniqueness of the solutions of LG00's (11) -/

theorem analyticAt_lg00H11Field (z : Phase) : AnalyticAt ℝ lg00H11Field z := by
  have hD : AnalyticAt ℝ (fderiv ℝ (fun w : Phase => lg00H11 w.1 w.2)) z :=
    (analyticAt_lg00H11 z).fderiv
  have happ : ∀ v : Phase,
      AnalyticAt ℝ (fun q => fderiv ℝ (fun w : Phase => lg00H11 w.1 w.2) q v) z := fun v =>
    ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp hD
  unfold lg00H11Field
  exact (analyticAt_pi_iff.2 fun i => (happ _).neg).prod (analyticAt_pi_iff.2 fun i => happ _)

/-- **Uniqueness**: two global solutions of Hamilton's equations of (11) that agree at one time
agree at all times. -/
theorem lg00_solution_unique {z z' : ℝ → Phase} (hz : ∀ t, HasDerivAt z (lg00H11Field (z t)) t)
    (hz' : ∀ t, HasDerivAt z' (lg00H11Field (z' t)) t) {t₀ : ℝ} (h0 : z t₀ = z' t₀) :
    z = z' := by
  have hc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  have hc' : Continuous z' := continuous_iff_continuousAt.2 fun t => (hz' t).continuousAt
  have hopen : IsOpen {t | z t = z' t} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨K, U, hU, hlip⟩ :=
      (analyticAt_lg00H11Field (z t)).contDiffAt.exists_lipschitzOnWith (𝕂 := ℝ)
    have hzU : ∀ᶠ s in 𝓝 t, z s ∈ U := hc.continuousAt.preimage_mem_nhds hU
    have hz'U : ∀ᶠ s in 𝓝 t, z' s ∈ U := by
      have : U ∈ 𝓝 (z' t) := by rw [← show z t = z' t from ht]; exact hU
      exact hc'.continuousAt.preimage_mem_nhds this
    have heq := ODE_solution_unique_of_eventually (v := fun _ => lg00H11Field) (s := fun _ => U)
      (K := K) (Eventually.of_forall fun _ => hlip)
      (hzU.mono fun s hs => ⟨hz s, hs⟩) (hz'U.mono fun s hs => ⟨hz' s, hs⟩) ht
    exact heq
  have hclosed : IsClosed {t | z t = z' t} := isClosed_eq hc hc'
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨t₀, h0⟩
  funext t
  have : t ∈ {t | z t = z' t} := huniv ▸ mem_univ t
  exact this

/-- **Local uniqueness on intervals**: two solutions of Hamilton's equations of (11) on an open
interval that agree at one of its times agree on the whole interval. -/
theorem lg00_solution_unique_Ioo {z z' : ℝ → Phase} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hz : ∀ t ∈ Ioo a b, HasDerivAt z (lg00H11Field (z t)) t)
    (hz' : ∀ t ∈ Ioo a b, HasDerivAt z' (lg00H11Field (z' t)) t) (h0 : z t₀ = z' t₀) :
    ∀ t ∈ Ioo a b, z t = z' t := by
  have hcz : ContinuousOn z (Ioo a b) := fun t ht => (hz t ht).continuousAt.continuousWithinAt
  have hcz' : ContinuousOn z' (Ioo a b) := fun t ht =>
    (hz' t ht).continuousAt.continuousWithinAt
  have : PreconnectedSpace (Ioo a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  set S : Set (Ioo a b) := {t | z t = z' t}
  have hclosed : IsClosed S :=
    isClosed_eq hcz.domRestrict hcz'.domRestrict
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have hI : Ioo a b ∈ 𝓝 (t : ℝ) := isOpen_Ioo.mem_nhds t.2
    obtain ⟨K, U, hU, hlip⟩ :=
      (analyticAt_lg00H11Field (z t)).contDiffAt.exists_lipschitzOnWith (𝕂 := ℝ)
    have hzU : ∀ᶠ s in 𝓝 (t : ℝ), z s ∈ U :=
      ((hcz t t.2).continuousAt hI).preimage_mem_nhds hU
    have hz'U : ∀ᶠ s in 𝓝 (t : ℝ), z' s ∈ U := by
      have : U ∈ 𝓝 (z' t) := by rw [← show z t = z' t from ht]; exact hU
      exact ((hcz' t t.2).continuousAt hI).preimage_mem_nhds this
    have heq := ODE_solution_unique_of_eventually (v := fun _ => lg00H11Field)
      (s := fun _ => U) (K := K) (Eventually.of_forall fun _ => hlip)
      ((hzU.and hI).mono fun s hs => ⟨hz s hs.2, hs.1⟩)
      ((hz'U.and hI).mono fun s hs => ⟨hz' s hs.2, hs.1⟩) ht
    exact continuous_subtype_val.continuousAt.preimage_mem_nhds heq
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨t₀, ht₀⟩, h0⟩
  intro t ht
  have : (⟨t, ht⟩ : Ioo a b) ∈ S := huniv ▸ mem_univ _
  exact this

end LG00.Confinement
