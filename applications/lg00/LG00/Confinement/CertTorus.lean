/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Confinement.Facts
public import KAM.Application.Confinement.TwoTorus
public import LG00.Confinement.Localize

/-!
# LG00-CONF: a certified LG00 torus as a graph torus of the chart field

For a certificate `c` in LG00's chart (`IsLG00Ham c.H`) with the per-torus facts `TorusFacts c`
and a certified torus `lg00TorusWith c ω K∞ s∞`:

* `realHam_eq_lg00Hc`: at real positive-action points the real form of a Hamiltonian with
  `IsLG00Ham` is `lg00Hc`.
* `re_mem_range_of_ball`, `realRestriction_mem_range`: the domain clause puts the torus's real
  actions in `[rangeLo c, rangeHi c]`; `realRestriction_mem_torusRange`: in the range
  `[F.lo, F.hi]` of `TorusFacts` (the domain clause or an action-range check, coordinatewise).
* `certGraphTorus`: `k = Re ∘ K∞ ∘ ι` with `Θ = (torusAngle k)⁻¹` is a `GraphTorus` of
  `X_{lg00Hc}` at the frequency `s∞ ω`, on the level `E₀ = (κ/ℓ) E*`, with actions in
  `[F.lo, F.hi]` (kamx-adapt's `CertifiedTorusAt.isRealModelTorus`, `.congr`,
  `CertifiedTorusAt.isAngleGraph`).
* `abs_graph₁_sub_le`: over any angle `φ`, the torus's `a₁` is within `TorusFacts.err` of the
  emitted `Re K_{a₁}(ι φ)` (`abs_act₁_sub_ref_of_angle`).
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM.Application.Confinement

open Set Function KAM KAM.Certificate KAM.Application

/-- At a real positive-action point, a Hamiltonian with `IsLG00Ham` takes the value `lg00Hc`. -/
theorem IsLG00Ham.apply_realInclusion₂ {h : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hh : IsLG00Ham h)
    {y : Phase} (hy : y ∈ lg00PositivePhase) : h (realInclusion₂ 2 y) = (lg00Hc y : ℂ) :=
  hh y.1 y.2 hy

theorem realHam_eq_lg00Hc {h : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hh : IsLG00Ham h) {y : Phase}
    (hy : y ∈ lg00PositivePhase) : realHam h y = lg00Hc y := by
  simp only [realHam, hh.apply_realInclusion₂ hy, Complex.ofReal_re]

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

/-- **The real torus has its actions in the range `[F.lo, F.hi]`** of its `TorusRange`
(coordinatewise the domain clause, or the emitted torus's action range widened by `disp`). -/
theorem realRestriction_mem_torusRange (hT : lg00TorusWith c ω Kinf sinf)
    (hs : checkStatic c = true) {lo hi : Fin 2 → ℚ} (hR : TorusRange c lo hi) (θ : Fin 2 → ℝ) :
    (realRestriction Kinf θ).2 ∈ Icc (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)) := by
  have S := checkStatic_sound hs
  have hD := realRestriction_mem_range hT hs θ
  have hclose := norm_realRestriction_sub_le_of_strip S.hρinf hT.2.2.2.2.2.2.2.2.2.1 θ
  have hj : ∀ j, (lo j : ℝ) ≤ (realRestriction Kinf θ).2 j ∧
      (realRestriction Kinf θ).2 j ≤ (hi j : ℝ) := by
    intro j
    rcases hR j with ⟨hl, hh⟩ | ⟨ctr, r, hK, hl, hh⟩
    · have hl' : (lo j : ℝ) ≤ rangeLo c j := by exact_mod_cast hl
      have hh' : (rangeHi c j : ℝ) ≤ hi j := by exact_mod_cast hh
      exact ⟨hl'.trans (hD.1 j), (hD.2 j).trans hh'⟩
    · have h1 : |(realRestriction Kinf θ).2 j - (realRestriction c.K θ).2 j| ≤ c.params.disp :=
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm ((realRestriction Kinf θ - realRestriction c.K θ).2)
          j).trans ((norm_snd_le _).trans hclose)
      have h2 : |(realRestriction c.K θ).2 j - ctr| ≤ r := by
        have e : (realRestriction c.K θ).2 j - ctr =
            ((c.K (realInclusion 2 θ)).2 j - ((ctr : ℝ) : ℂ)).re := by
          simp [realRestriction]
        rw [e]
        exact (Complex.abs_re_le_norm _).trans (hK θ)
      have hl' : (lo j : ℝ) ≤ ctr - r - c.params.disp := by exact_mod_cast hl
      have hh' : (ctr : ℝ) + r + c.params.disp ≤ hi j := by exact_mod_cast hh
      rw [abs_le] at h1 h2
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  exact ⟨fun j => (hj j).1, fun j => (hj j).2⟩

omit [LawfulCertArith α] in
/-- The graph margin in real form. -/
theorem TorusFacts.small (F : TorusFacts c) :
    (F.lam : ℝ) + (c.params.disp : ℝ) / c.params.rhoInf < 1 := by
  have h := F.tr1
  simp only [corr] at h
  exact_mod_cast h

/-- **A certified LG00 torus is a graph torus of the chart field.** -/
def certGraphTorus (hT : lg00TorusWith c ω Kinf sinf) (F : TorusFacts c)
    (hpos : ∀ j, 0 < (lg00Ic j : ℝ) + (lg00Ell : ℝ) * (F.lo j : ℝ)) :
    GraphTorus (hamiltonianVectorField lg00Hc) lg00Hc
      ((lg00Kappa / lg00Ell * lg00EStarQ : ℚ) : ℝ)
      (fun j => (F.lo j : ℝ)) (fun j => (F.hi j : ℝ)) :=
  have hT' : CertifiedTorusAt c ω Kinf sinf := hT
  have hkpos : ∀ θ, realRestriction Kinf θ ∈ lg00PositivePhase := fun θ =>
    boxSet_subset_positivePhase (β := fun j => (F.hi j : ℝ)) hpos
      (realRestriction_mem_torusRange hT F.static F.range θ)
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
    mem_Icc := realRestriction_mem_torusRange hT F.static F.range }

/-- **Localization over an angle**: the torus's first action over `φ` is within `TorusFacts.err`
of the emitted `Re K_{a₁}(ι φ)`. -/
theorem abs_graph₁_sub_le (hT : lg00TorusWith c ω Kinf sinf) (F : TorusFacts c)
    (hpos : ∀ j, 0 < (lg00Ic j : ℝ) + (lg00Ell : ℝ) * (F.lo j : ℝ)) (φ : Fin 2 → ℝ) :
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
