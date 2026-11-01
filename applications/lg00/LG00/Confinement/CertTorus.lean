/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Confinement.Facts
public import LG00.Confinement.TwoTorus
public import LG00.Confinement.Localize
public import KAM.LG00Cert.Physical.HamIdentity

/-!
# LG00-CONF: a certified LG00 torus as a graph torus of the chart field

For a certificate `c` in LG00's chart (`c.ham = lg00Ham`) with the per-torus facts `TorusFacts c`
and a certified torus `lg00TorusWith c ω K∞ s∞`:

* `lg00Ham_eval_real`, `realHam_eq_lg00Hc`: at real positive-action points the certificate
  Hamiltonian is `lg00Hc` (LG00-PHYS's `lg00_ham_identity`).
* `re_mem_range_of_ball`: the domain clause puts the torus's real actions in
  `[rangeLo c, rangeHi c]`.
* `certGraphTorus`: `k = Re ∘ K∞ ∘ ι` with `Θ = (torusAngle k)⁻¹` is a `GraphTorus` of
  `X_{lg00Hc}` at the frequency `s∞ ω`, on the level `E₀ = (κ/ℓ) E*`, with actions in
  `[rangeLo c, rangeHi c]` (kamx-adapt's `CertifiedTorusAt.isRealModelTorus`, `.congr`,
  `CertifiedTorusAt.isAngleGraph`).
* `abs_graph₁_sub_le`: over any angle `φ`, the torus's `a₁` is within `TorusFacts.err` of the
  emitted `Re K_{a₁}(ι φ)` (`abs_act₁_sub_ref_of_angle`).
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open Set Function KAM KAM.Certificate KAM.Application KAM.LG00Cert

/-- At a real positive-action point, LG00's certificate Hamiltonian is `lg00Hc`. -/
theorem lg00Ham_eval_real {y : Phase} (hy : y ∈ lg00PositivePhase) :
    lg00Ham.eval (realInclusion₂ 2 y) = (lg00Hc y : ℂ) :=
  lg00_ham_identity y.1 y.2 hy

theorem realHam_eq_lg00Hc {α : Type} [CertArith α] {c : TorusCertificate 2 α}
    (hc : c.ham = lg00Ham) {y : Phase} (hy : y ∈ lg00PositivePhase) :
    realHam c.H y = lg00Hc y := by
  simp only [realHam, TorusCertificate.H, hc, lg00Ham_eval_real hy, Complex.ofReal_re]

/-- **The domain clause bounds the real actions**: if the ball of radius `r > 0` around `z` lies in
the certificate domain, then `Re z.2 j ∈ [cen − rad + r, cen + rad − r]`. -/
theorem re_mem_range_of_ball {z : (Fin 2 → ℂ) × (Fin 2 → ℂ)} {r : ℝ} (hr : 0 < r) {ρH : ℚ}
    {cen rad : List ℚ} (h : Metric.ball z r ⊆ certDomain 2 ρH cen rad) (j : Fin 2) :
    (cen.getD j 0 : ℝ) - rad.getD j 0 + r ≤ (z.2 j).re ∧
      (z.2 j).re ≤ (cen.getD j 0 : ℝ) + rad.getD j 0 - r := by
  have key : ∀ t : ℝ, |t| < r →
      |(z.2 j).re + t - cen.getD j 0| < (rad.getD j 0 : ℝ) := by
    intro t ht
    have hw : ((z.1, z.2 + Pi.single j (t : ℂ)) : (Fin 2 → ℂ) × (Fin 2 → ℂ)) ∈
        Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : ((z.1, z.2 + Pi.single j (t : ℂ)) : (Fin 2 → ℂ) × (Fin 2 → ℂ)) - z =
          (0, Pi.single j (t : ℂ)) := by
        ext i <;> simp
      rw [this, Prod.norm_def]
      simpa [Pi.norm_single] using ht
    have hD := (h hw).2 j
    have hwj : (z.2 + (Pi.single j (t : ℂ) : Fin 2 → ℂ)) j = z.2 j + t := by simp
    simp only [hwj] at hD
    refine lt_of_le_of_lt ?_ hD
    calc |(z.2 j).re + t - cen.getD j 0|
        = |(z.2 j + (t : ℂ) - ((cen.getD j 0 : ℚ) : ℂ)).re| := by simp
      _ ≤ ‖z.2 j + (t : ℂ) - ((cen.getD j 0 : ℚ) : ℂ)‖ := Complex.abs_re_le_norm _
  constructor
  · by_contra hc
    replace hc := not_le.mp hc
    set ε := (cen.getD j 0 : ℝ) - rad.getD j 0 + r - (z.2 j).re
    have hε : 0 < ε := by simp only [ε]; linarith
    have hm1 := min_le_left ε r
    have hm2 := min_le_right ε r
    have hm3 : 0 < min ε r := lt_min hε hr
    have h := key (-(r - min ε r / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    have := neg_abs_le ((z.2 j).re + -(r - min ε r / 2) - cen.getD j 0)
    simp only [ε] at hm1
    linarith
  · by_contra hc
    replace hc := not_le.mp hc
    set ε := (z.2 j).re - ((cen.getD j 0 : ℝ) + rad.getD j 0 - r)
    have hε : 0 < ε := by simp only [ε]; linarith
    have hm1 := min_le_left ε r
    have hm2 := min_le_right ε r
    have hm3 : 0 < min ε r := lt_min hε hr
    have h := key (r - min ε r / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    have := le_abs_self ((z.2 j).re + (r - min ε r / 2) - cen.getD j 0)
    simp only [ε] at hm1
    linarith

variable {α : Type} [CertArith α] [LawfulCertArith α] {c : TorusCertificate 2 α}
  {ω : Fin 2 → ℝ} {Kinf : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)} {sinf : ℝ}

/-- The real torus has its actions in the range `[rangeLo c, rangeHi c]`. -/
theorem realRestriction_mem_range (hT : lg00TorusWith c ω Kinf sinf)
    (hs : checkStatic c = true) (θ : Fin 2 → ℝ) :
    (realRestriction Kinf θ).2 ∈
      Icc (fun j => (rangeLo c j : ℝ)) (fun j => (rangeHi c j : ℝ)) := by
  have S := checkStatic_sound hs
  have hball := hT.2.2.2.2.2.2.2.1 _ (realInclusion_mem_complexStrip S.hρinf θ)
  have hR := re_mem_range_of_ball (half_pos S.hμ) hball
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have := (hR j).1
    simp only [rangeLo]
    push_cast
    simpa [realRestriction] using this
  · have := (hR j).2
    simp only [rangeHi]
    push_cast
    simpa [realRestriction] using this

omit [LawfulCertArith α] in
/-- The graph margin in real form. -/
theorem TorusFacts.small (F : TorusFacts c) :
    (F.lam : ℝ) + (c.params.disp : ℝ) / c.params.rhoInf < 1 := by
  have h := F.tr1
  simp only [corr] at h
  exact_mod_cast h

/-- **A certified LG00 torus is a graph torus of the chart field.** -/
def certGraphTorus (hT : lg00TorusWith c ω Kinf sinf) (F : TorusFacts c)
    (hpos : ∀ j, 0 < (lg00Ic j : ℝ) + (lg00Ell : ℝ) * (rangeLo c j : ℝ)) :
    GraphTorus (hamiltonianVectorField lg00Hc) lg00Hc
      ((lg00Kappa / lg00Ell * lg00EStarQ : ℚ) : ℝ)
      (fun j => (rangeLo c j : ℝ)) (fun j => (rangeHi c j : ℝ)) :=
  have hT' : CertifiedTorusAt c ω Kinf sinf := hT
  have hkpos : ∀ θ, realRestriction Kinf θ ∈ lg00PositivePhase := fun θ =>
    boxSet_subset_positivePhase (β := fun j => (rangeHi c j : ℝ)) hpos
      (realRestriction_mem_range hT F.static θ)
  have hRM : IsRealModelTorus lg00Hc (sinf • ω) (c.params.E0 : ℝ) (realRestriction Kinf) :=
    (hT'.isRealModelTorus F.static F.holo).congr isOpen_lg00PositivePhase' hkpos
      fun _ hy => (realHam_eq_lg00Hc F.ham hy).symm
  have hG := hT'.isAngleGraph F.static F.angle F.small
  { k := realRestriction Kinf
    Θ := invFun (torusAngle (realRestriction Kinf))
    ν := sinf • ω
    continuous_k := continuousOn_univ.1 hRM.analytic.continuousOn
    continuous_Θ := continuousOn_univ.1 hG.analytic_angleInv.continuousOn
    angle_Θ := fun φ => hG.nearId.apply_invFun hG.lt_one φ
    Θ_angle := fun θ => hG.nearId.invFun_apply hG.lt_one θ
    hasDerivAt_orbit := hRM.flow
    energy := fun θ => (hRM.energy θ).trans (by rw [F.energy])
    mem_Icc := realRestriction_mem_range hT F.static }

/-- **Localization over an angle**: the torus's first action over `φ` is within `TorusFacts.err`
of the emitted `Re K_{a₁}(ι φ)`. -/
theorem abs_graph₁_sub_le (hT : lg00TorusWith c ω Kinf sinf) (F : TorusFacts c)
    (hpos : ∀ j, 0 < (lg00Ic j : ℝ) + (lg00Ell : ℝ) * (rangeLo c j : ℝ)) (φ : Fin 2 → ℝ) :
    |(certGraphTorus hT F hpos).graph₁ φ - ((c.K (realInclusion 2 φ)).2 0).re| ≤
      (F.err : ℝ) := by
  have S := checkStatic_sound F.static
  have h := abs_act₁_sub_ref_of_angle S.hρinf hT.2.2.1 hT.2.2.2.2.1
    (CertEmbedding.differentiable_eval 2 c.emb).differentiableOn hT.2.2.2.2.2.2.2.2.2.1
    F.act.1 F.act.2 F.supU ((certGraphTorus hT F hpos).angle_Θ φ)
  simp only [TorusFacts.err, corr]
  push_cast
  exact h

end LG00.Confinement
