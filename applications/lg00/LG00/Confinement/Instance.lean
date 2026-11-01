/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Confinement.Bridge

/-!
# LG00-CONF: confinement of the Table 3 orbit between two certified tori

`lg00_confinement_of`: from two certified-torus statements of LG00's secular model (11), each with
a predicate `P` on its frequency scalar (the eq. (51) windows of `Γ′` and `Γ″` in the final
theorem), and the certificate-side facts `LG00ConfFacts c₁ c₂` (design section 4, revision 2):
the solution of Hamilton's equations of (11) (LG00's orientation, time in years) through the
Table 3 point exists for all time, and every solution through that point on an open interval
around `0` is its restriction; it keeps the energy `H₁₁(Table 3)`; its two normal-mode actions
stay in explicit open intervals; and at every time its chart point lies strictly between the two
certified tori `T′` (certificate `c₁`) and `T″` (certificate `c₂`): over its own angle, its action
`a₁` is strictly between the tori's.

The proof: `twoTorus_confinement` in the chart, with the tori `certGraphTorus` and the faces from
`face_of_cone`; the chart orbit `w` is carried to LG00's variables by `z(τ) = Ψ(w(τ/(2πκ)))`
(LG00-PHYS's transport identity `lg00_transport`).
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM.Application.Confinement

open Set Function KAM KAM.Certificate KAM.Application

/-- **Confinement of the Table 3 orbit between two certified tori** (LG00 Theorem 1 for the model
(11); parametric in the two certificates). -/
theorem lg00_confinement_of {α₁ α₂ : Type} [CertArith α₁] [LawfulCertArith α₁] [CertArith α₂]
    [LawfulCertArith α₂] {c₁ : TorusCertificate 2 α₁} {c₂ : TorusCertificate 2 α₂}
    {ω₁ ω₂ : Fin 2 → ℝ} {P₁ P₂ : ℝ → Prop}
    (hT₁ : ∃ Kinf sinf, lg00TorusWith c₁ ω₁ Kinf sinf ∧ P₁ sinf)
    (hT₂ : ∃ Kinf sinf, lg00TorusWith c₂ ω₂ Kinf sinf ∧ P₂ sinf)
    (hF : LG00ConfFacts c₁ c₂) :
    ∃ z : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ),
      z 0 = lg00Table3 ∧ (∀ t, HasDerivAt z (lg00H11Field (z t)) t) ∧
      (∀ (a b : ℝ) (z' : ℝ → (Fin 2 → ℝ) × (Fin 2 → ℝ)), a < 0 → 0 < b → z' 0 = lg00Table3 →
        (∀ t ∈ Set.Ioo a b, HasDerivAt z' (lg00H11Field (z' t)) t) →
          ∀ t ∈ Set.Ioo a b, z' t = z t) ∧
      (∀ t, lg00H11 (z t).1 (z t).2 = lg00H11 lg00Table3.1 lg00Table3.2) ∧
      (∀ t j, ((lg00Ic j + lg00Ell * hF.boxLo j : ℚ) : ℝ) < lg00NormalAction (z t) j ∧
        lg00NormalAction (z t) j < ((lg00Ic j + lg00Ell * hF.boxHi j : ℚ) : ℝ)) ∧
      ∃ (K₁ K₂ : (Fin 2 → ℂ) → (Fin 2 → ℂ) × (Fin 2 → ℂ)) (s₁ s₂ : ℝ),
        lg00TorusWith c₁ ω₁ K₁ s₁ ∧ P₁ s₁ ∧ lg00TorusWith c₂ ω₂ K₂ s₂ ∧ P₂ s₂ ∧
        ∀ t, ∃ p : (Fin 2 → ℝ) × (Fin 2 → ℝ), p ∈ lg00PositivePhase ∧ lg00Psi p = z t ∧
          ∃ θ₁ θ₂ : Fin 2 → ℝ,
            (realRestriction K₁ θ₁).1 = p.1 ∧ (realRestriction K₂ θ₂).1 = p.1 ∧
            (realRestriction K₁ θ₁).2 0 < p.2 0 ∧ p.2 0 < (realRestriction K₂ θ₂).2 0 := by
  obtain ⟨K₁, s₁, hK₁, hP₁⟩ := hT₁
  obtain ⟨K₂, s₂, hK₂, hP₂⟩ := hT₂
  /- the box, its positivity, the ranges -/
  set αR : Fin 2 → ℝ := fun j => (hF.boxLo j : ℝ) with hαR
  set βR : Fin 2 → ℝ := fun j => (hF.boxHi j : ℝ) with hβR
  have hl : (0 : ℝ) < lg00Ell := by norm_num [lg00Ell]
  have hposB : ∀ j, 0 < (lg00Ic j : ℝ) + (lg00Ell : ℝ) * αR j := fun j => by
    have := hF.pos j
    simp only [hαR]
    exact_mod_cast this
  have hpos₁ : ∀ j, 0 < (lg00Ic j : ℝ) + (lg00Ell : ℝ) * (hF.lower.lo j : ℝ) := fun j => by
    have h1 : αR j ≤ hF.lower.lo j := by simp only [hαR]; exact_mod_cast (hF.rb1 j).1
    nlinarith [hposB j]
  have hpos₂ : ∀ j, 0 < (lg00Ic j : ℝ) + (lg00Ell : ℝ) * (hF.upper.lo j : ℝ) := fun j => by
    have h1 : αR j ≤ hF.upper.lo j := by simp only [hαR]; exact_mod_cast (hF.rb1 j).2.2.1
    nlinarith [hposB j]
  set lo₁ : Fin 2 → ℝ := fun j => (hF.lower.lo j : ℝ)
  set hi₁ : Fin 2 → ℝ := fun j => (hF.lower.hi j : ℝ)
  set lo₂ : Fin 2 → ℝ := fun j => (hF.upper.lo j : ℝ)
  set hi₂ : Fin 2 → ℝ := fun j => (hF.upper.hi j : ℝ)
  set E : ℝ := ((lg00Kappa / lg00Ell * lg00EStarQ : ℚ) : ℝ) with hEdef
  obtain ⟨T₁, hT₁k, hT₁g⟩ : ∃ T : GraphTorus (hamiltonianVectorField lg00Hc) lg00Hc E lo₁ hi₁,
      T.k = realRestriction K₁ ∧ ∀ φ, |T.graph₁ φ - ((c₁.K (realInclusion 2 φ)).2 0).re| ≤
        (hF.lower.toTorusFacts.err : ℝ) :=
    ⟨certGraphTorus hK₁ hF.lower.toTorusFacts hpos₁, rfl,
      abs_graph₁_sub_le hK₁ hF.lower.toTorusFacts hpos₁⟩
  obtain ⟨T₂, hT₂k, hT₂g⟩ : ∃ T : GraphTorus (hamiltonianVectorField lg00Hc) lg00Hc E lo₂ hi₂,
      T.k = realRestriction K₂ ∧ ∀ φ, |T.graph₁ φ - ((c₂.K (realInclusion 2 φ)).2 0).re| ≤
        (hF.upper.toTorusFacts.err : ℝ) :=
    ⟨certGraphTorus hK₂ hF.upper.toTorusFacts hpos₂, rfl,
      abs_graph₁_sub_le hK₂ hF.upper.toTorusFacts hpos₂⟩
  have hlo₁ : αR ≤ lo₁ := fun j => by simp only [hαR, lo₁]; exact_mod_cast (hF.rb1 j).1
  have hhi₁ : hi₁ ≤ βR := fun j => by simp only [hβR, hi₁]; exact_mod_cast (hF.rb1 j).2.1
  have hlo₂ : αR ≤ lo₂ := fun j => by simp only [hαR, lo₂]; exact_mod_cast (hF.rb1 j).2.2.1
  have hhi₂ : hi₂ ≤ βR := fun j => by simp only [hβR, hi₂]; exact_mod_cast (hF.rb1 j).2.2.2
  have hα₀ : αR 0 < lo₁ 0 := by simp only [hαR, lo₁]; exact_mod_cast hF.rb2.1
  have hβ₀ : hi₂ 0 < βR 0 := by simp only [hβR, hi₂]; exact_mod_cast hF.rb2.2
  /- the field and the Hamiltonian on the box -/
  have hbox : boxSet αR βR ⊆ lg00PositivePhase := boxSet_subset_positivePhase hposB
  obtain ⟨KV, CV, hVlip, hVC⟩ := exists_lipschitz_hamField (β := βR) hposB
  have hHd : ∀ p ∈ boxSet αR βR, DifferentiableAt ℝ lg00Hc p := fun p hp =>
    (analyticAt_lg00Hc (hbox hp)).differentiableAt
  have hm : 0 < (hF.m : ℝ) := by exact_mod_cast hF.m_pos
  have hHm : ∀ p ∈ boxSet αR βR,
      fderiv ℝ lg00Hc p ((0 : Fin 2 → ℝ), Pi.single 1 1) ≤ -(hF.m : ℝ) := fun p hp =>
    hF.der₂ p hp
  have hHM : ∀ p ∈ boxSet αR βR,
      |fderiv ℝ lg00Hc p ((0 : Fin 2 → ℝ), Pi.single 0 1)| ≤ (hF.M : ℝ) := fun p hp =>
    hF.der₁ p hp
  /- the faces, from the cone -/
  have hface := face_of_cone (x₀ := lo₁ 0) (x₁ := hi₂ 0)
    (Wd := max (hi₂ 0) (hi₁ 0) - lo₁ 0) hHd hHm hHM hm.le
    (fun θ => ⟨T₁.k (T₁.Θ θ), T₁.angle_Θ θ, T₁.mem_Icc _, T₁.energy _⟩) hlo₁ hhi₁ hα₀.le hβ₀.le
    (by linarith [le_max_right (hi₂ 0) (hi₁ 0)]) (by linarith [le_max_left (hi₂ 0) (hi₁ 0)])
    (by have := hF.rb3.1; simp only [hβR, hi₁, hi₂, lo₁]; exact_mod_cast this)
    (by have := hF.rb3.2; simp only [hαR, hi₁, hi₂, lo₁]; exact_mod_cast this)
  /- the initial point -/
  obtain ⟨θ₀, hθ₀⟩ := exists_isInitAngle
  set w₀ : Phase := (θ₀, lg00A0) with hw₀def
  have hw₀ : w₀ ∈ boxSet αR βR :=
    ⟨fun j => by simp only [hαR, w₀, lg00A0]; exact_mod_cast (hF.rb4 j).1,
      fun j => by simp only [hβR, w₀, lg00A0]; exact_mod_cast (hF.rb4 j).2⟩
  have hw₀E : lg00Hc w₀ = E := by
    rw [lg00Hc_eq, hw₀def, lg00Psi_of_isInitAngle hθ₀, lg00H11_table3, hEdef]
    push_cast
    ring
  have hw₀₁ : T₁.graph₁ w₀.1 < w₀.2 0 := by
    have h1 := (abs_le.mp (hT₁g θ₀)).2
    have h2 := hF.lower.sep θ₀ hθ₀
    have h3 : ((hF.lower.Ahat + hF.lower.toTorusFacts.err : ℚ) : ℝ) < (lg00A0Q 0 : ℝ) := by
      exact_mod_cast hF.lower.tr2
    push_cast at h3
    show T₁.graph₁ θ₀ < (lg00A0Q 0 : ℝ)
    linarith
  have hw₀₂ : w₀.2 0 < T₂.graph₁ w₀.1 := by
    have h1 := (abs_le.mp (hT₂g θ₀)).1
    have h2 := hF.upper.sep θ₀ hθ₀
    have h3 : (lg00A0Q 0 : ℝ) < ((hF.upper.Acheck - hF.upper.toTorusFacts.err : ℚ) : ℝ) := by
      exact_mod_cast hF.upper.tr2
    push_cast at h3
    show (lg00A0Q 0 : ℝ) < T₂.graph₁ θ₀
    linarith
  /- the chart orbit -/
  obtain ⟨w, hw0, hw, -⟩ := twoTorus_confinement T₁ T₂ hVlip hVC hHd
    (fun p _ => fderiv_hamiltonianVectorField lg00Hc p) hm hHm hlo₁ hhi₁ hlo₂ hhi₂ hα₀ hβ₀
    hface hw₀ hw₀E hw₀₁ hw₀₂
  have hwpos : ∀ u, w u ∈ lg00PositivePhase := fun u =>
    hbox (openBoxSet_subset αR βR (hw u).2.1)
  /- LG00's time -/
  set κc : ℝ := 2 * Real.pi * (lg00Kappa : ℝ) with hκc
  have hκ : 0 < κc := by
    have : (0 : ℝ) < lg00Kappa := by norm_num [lg00Kappa]
    positivity
  have hκ' : ((lg00Kappa / lg00Ell : ℚ) : ℝ) ≠ 0 := by norm_num [lg00Kappa, lg00Ell]
  have hz0 : lg00Psi (w (0 / κc)) = lg00Table3 := by
    simp only [zero_div, hw0, hw₀def]
    exact lg00Psi_of_isInitAngle hθ₀
  have hzd : ∀ τ, HasDerivAt (fun τ => lg00Psi (w (τ / κc)))
      (lg00H11Field (lg00Psi (w (τ / κc)))) τ := by
    intro τ
    set p := w (τ / κc)
    have hu : HasDerivAt (fun τ : ℝ => τ / κc) (1 / κc) τ := by
      simpa using (hasDerivAt_id τ).div_const κc
    have hcomp := ((hw (τ / κc)).1).scomp τ hu
    have hΨ := (analyticAt_lg00Psi (hwpos (τ / κc))).differentiableAt.hasFDerivAt
    have h := hΨ.comp_hasDerivAt τ hcomp
    have hval : fderiv ℝ lg00Psi p ((1 / κc) • hamiltonianVectorField lg00Hc p) =
        lg00H11Field (lg00Psi p) := by
      rw [map_smul, lg00_transport (hwpos (τ / κc)), smul_smul, one_div,
        inv_mul_cancel₀ hκ.ne', one_smul]
    rw [hval] at h
    exact h
  refine ⟨fun τ => lg00Psi (w (τ / κc)), hz0, hzd,
    fun a b z' ha hb h0 hz' => lg00_solution_unique_Ioo ⟨ha, hb⟩ hz'
      (fun t _ => hzd t) (h0.trans hz0.symm),
    fun τ => ?_, fun τ j => ?_, K₁, K₂, s₁, s₂, hK₁, hP₁, hK₂, hP₂, fun τ => ?_⟩
  · -- the energy
    have hE := (hw (τ / κc)).2.2.1
    rw [lg00Hc_eq] at hE
    rw [lg00H11_table3]
    have : E = ((lg00Kappa / lg00Ell : ℚ) : ℝ) * (lg00EStarQ : ℝ) := by
      rw [hEdef]; push_cast; ring
    rw [this] at hE
    exact mul_left_cancel₀ hκ' hE
  · -- the normal-mode actions
    have hb := ((hw (τ / κc)).2.1 j)
    rw [lg00NormalAction_lg00Psi (hwpos (τ / κc)) j]
    simp only [lg00Act]
    push_cast
    constructor <;> nlinarith [hb.1, hb.2]
  · -- between the tori
    obtain ⟨-, -, -, h1, h2⟩ := hw (τ / κc)
    have ha₁ := T₁.angle_Θ (w (τ / κc)).1
    have ha₂ := T₂.angle_Θ (w (τ / κc)).1
    simp only [GraphTorus.graph₁] at h1 h2
    rw [hT₁k] at ha₁ h1
    rw [hT₂k] at ha₂ h2
    exact ⟨w (τ / κc), hwpos _, rfl, T₁.Θ (w (τ / κc)).1, T₂.Θ (w (τ / κc)).1, ha₁, ha₂, h1, h2⟩

end LG00.Confinement
