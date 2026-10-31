/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Data.Cert
public import KAM.LG00Cert.Model
public import KAM.Strip.RealRestriction

/-!
# LG00-PHYS: the certified torus has positive physical actions

AUDIT-LG00-STMT-1 §4: the domain clause of `CertifiedTorus lg00Cert _`,
`∀ θ ∈ T_{ρ∞}, ball (K∞ θ) (μ/2) ⊆ D`, forces every real point `K∞ (θ)` of the torus into the
positive-action locus of LG00's chart. Every real angle lies in the strip and a ball of positive
radius contains its centre, so `K∞ (θ) ∈ D`; on the real locus, `D`'s polydisc gives
`a_j > c_j - r_j`, and the margins `I_c,j + ℓ (c_j - r_j)` are positive rationals
(`≈ 6.08·10⁻⁴` and `≈ 2.96·10⁻⁴`). Derived from the certificate's domain data, not assumed.

* `lg00Cert_D_act_pos`: every point of `D` has positive physical actions (real parts).
* `lg00_positive_actions`: the positivity lemma for any `K∞` with the domain clause.
* `lg00_realRestriction_mem_positivePhase`: the same, as membership of the real restriction
  `Re ∘ K∞ ∘ ι` in the chart's domain `lg00PositivePhase`.
-/

@[expose] public noncomputable section

namespace KAM.LG00Cert

open KAM KAM.Certificate

/-- Every point of the certificate's domain `D` has positive physical actions: the real parts
`a_j` of its action coordinates have `I_c,j + ℓ a_j > 0`. -/
theorem lg00Cert_D_act_pos {z : (Fin 2 → ℂ) × (Fin 2 → ℂ)} (hz : z ∈ lg00Cert.D) (j : Fin 2) :
    0 < lg00Act (fun i => (z.2 i).re) j := by
  have hz' : z ∈ certDomain 2 lg00WH.rho lg00Centre lg00Radius := hz
  have h := hz'.2 j
  have hre : |(z.2 j).re - ((lg00Centre.getD j.val 0 : ℚ) : ℝ)| <
      ((lg00Radius.getD j.val 0 : ℚ) : ℝ) := by
    calc |(z.2 j).re - ((lg00Centre.getD j.val 0 : ℚ) : ℝ)|
        = |(z.2 j - ((lg00Centre.getD j.val 0 : ℚ) : ℂ)).re| := by simp
      _ ≤ ‖z.2 j - ((lg00Centre.getD j.val 0 : ℚ) : ℂ)‖ := Complex.abs_re_le_norm _
      _ < _ := h
  have hlo := (abs_lt.mp hre).1
  fin_cases j <;>
    simp [lg00Act, lg00Ic, lg00Ell, lg00Centre, lg00Radius] at hlo ⊢ <;>
    linarith

/-- **The positivity lemma** (AUDIT-LG00-STMT-1 §4). For any `K∞` satisfying the domain clause
of `CertifiedTorus lg00Cert _`, every real point `K∞ (θ)` has positive physical actions. -/
theorem lg00_positive_actions {Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)}
    (hdom : ∀ θ ∈ complexStrip 2 lg00Cert.params.rhoInf,
      Metric.ball (Kinf θ) ((lg00Cert.params.μ : ℝ) / 2) ⊆ lg00Cert.D)
    (θ : Fin 2 → ℝ) (j : Fin 2) :
    0 < lg00Act (fun i => ((Kinf (fun k => (θ k : ℂ))).2 i).re) j := by
  have hθ : (fun k => (θ k : ℂ)) ∈ complexStrip 2 lg00Cert.params.rhoInf := fun i => by
    simp [lg00Cert, lg00Params]
  have hμ : (0 : ℝ) < (lg00Cert.params.μ : ℝ) / 2 := by
    simp [lg00Cert, lg00Params]
  exact lg00Cert_D_act_pos (hdom _ hθ (Metric.mem_ball_self hμ)) j

/-- The positivity lemma for the real restriction `Re ∘ K∞ ∘ ι`: it takes values in the chart's
domain `lg00PositivePhase`. -/
theorem lg00_realRestriction_mem_positivePhase {Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)}
    (hdom : ∀ θ ∈ complexStrip 2 lg00Cert.params.rhoInf,
      Metric.ball (Kinf θ) ((lg00Cert.params.μ : ℝ) / 2) ⊆ lg00Cert.D)
    (θ : Fin 2 → ℝ) : realRestriction Kinf θ ∈ lg00PositivePhase :=
  fun j => lg00_positive_actions hdom θ j

end KAM.LG00Cert
