/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import KAM.LG00Cert.Physical.Transport
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# LG00-CONF: the initial point of Table 3 in the certificate's chart

Locatelli–Giorgilli (Celest. Mech. Dyn. Astron. 78 (2000) 47–74), Table 3 (p. 8): the initial
secular coordinates `(ξ, η)` of Jupiter and Saturn,
`ξ₁ = 0.013902710681323937`, `η₁ = −0.033461832907706032`,
`ξ₂ = 0.021222294541265476`, `η₂ = 0.013936304647086138`.

* `lg00Table3`, its energy `lg00EStarQ = H₁₁(Table 3)` (an exact rational, `lg00H11_table3`;
  `≈ −1.6986715764625·10⁻⁷`, inside LG00's eq. (52)).
* Its normal-mode coordinates `X₀ = Qᵀξ`, `Y₀ = Q⁻¹η = (lg00QinvT)ᵀη`, actions `I₀ = (X₀² + Y₀²)/2`
  and chart actions `a₀ = (I₀ − I_c)/ℓ` (`lg00A0Q`, exact rationals).
* `lg00IsInitAngle θ`: `θ` is an angle of the initial point (`√(2I₀ⱼ) cos 2πθⱼ = X₀ⱼ`,
  `√(2I₀ⱼ) sin 2πθⱼ = Y₀ⱼ`); one exists (`exists_isInitAngle`, through `Complex.arg`), and then
  `lg00Psi (θ, a₀) = lg00Table3` (`lg00Psi_of_isInitAngle`).
* `lg00NormalAction z j = ((Qᵀξ)ⱼ² + (Q⁻¹η)ⱼ²)/2`, the action of LG00's j-th normal mode
  (eq. (14)); on the positive-action phase space it is `I_c + ℓ a` of the chart point
  (`lg00NormalAction_lg00Psi`).
-/

@[expose] public noncomputable section

namespace LG00.Confinement

open KAM.LG00Cert

/-- Table 3 of LG00 (p. 8), exact: `((ξ₁, ξ₂), (η₁, η₂))`. -/
def lg00Table3Q : (Fin 2 → ℚ) × (Fin 2 → ℚ) :=
  (![0.013902710681323937, 0.021222294541265476], ![-0.033461832907706032, 0.013936304647086138])

/-- The initial point of LG00's Table 3 in `(ξ, η)`. -/
def lg00Table3 : (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (fun i => (lg00Table3Q.1 i : ℝ), fun i => (lg00Table3Q.2 i : ℝ))

/-- LG00's (11) evaluated in `ℚ`. -/
def lg00H11Q (ξ η : Fin 2 → ℚ) : ℚ :=
  (lg00H11Table.map fun t => t.1 * ξ 0 ^ t.2.1 * ξ 1 ^ t.2.2.1 * η 0 ^ t.2.2.2.1 *
    η 1 ^ t.2.2.2.2).sum

theorem lg00H11_cast (ξ η : Fin 2 → ℚ) :
    lg00H11 (fun i => (ξ i : ℝ)) (fun i => (η i : ℝ)) = (lg00H11Q ξ η : ℝ) := by
  unfold lg00H11 lg00H11Q
  induction lg00H11Table with
  | nil => simp
  | cons t T ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, ih]

/-- The energy `E* = H₁₁(Table 3)` (exact). -/
def lg00EStarQ : ℚ := lg00H11Q lg00Table3Q.1 lg00Table3Q.2

theorem lg00H11_table3 : lg00H11 lg00Table3.1 lg00Table3.2 = (lg00EStarQ : ℝ) :=
  lg00H11_cast _ _

/-- `X₀ = Qᵀ ξ`. -/
def lg00X0Q (j : Fin 2) : ℚ := ∑ k, lg00Q k j * lg00Table3Q.1 k

/-- `Y₀ = Q⁻¹ η = (Q⁻ᵀ)ᵀ η`. -/
def lg00Y0Q (j : Fin 2) : ℚ := ∑ k, lg00QinvT k j * lg00Table3Q.2 k

/-- The normal-mode actions `I₀ = (X₀² + Y₀²)/2` of the initial point. -/
def lg00I0Q (j : Fin 2) : ℚ := (lg00X0Q j ^ 2 + lg00Y0Q j ^ 2) / 2

/-- The chart actions `a₀ = (I₀ − I_c)/ℓ` of the initial point. -/
def lg00A0Q (j : Fin 2) : ℚ := (lg00I0Q j - lg00Ic j) / lg00Ell

/-- The chart actions of the initial point, real. -/
def lg00A0 : Fin 2 → ℝ := fun j => (lg00A0Q j : ℝ)

theorem lg00Act_A0 (j : Fin 2) : lg00Act lg00A0 j = (lg00I0Q j : ℝ) := by
  have hl : (lg00Ell : ℝ) ≠ 0 := by norm_num [lg00Ell]
  simp only [lg00Act, lg00A0, lg00A0Q]
  push_cast
  field_simp
  ring

theorem lg00I0Q_pos (j : Fin 2) : 0 < lg00I0Q j := by
  revert j
  decide +kernel

/-- `θ` is an angle of the initial point in the chart: `√(2I₀ⱼ) cos 2πθⱼ = X₀ⱼ` and
`√(2I₀ⱼ) sin 2πθⱼ = Y₀ⱼ` (the total helpers `lg00X`, `lg00Y` at the actions `a₀`). -/
def lg00IsInitAngle (θ : Fin 2 → ℝ) : Prop :=
  ∀ j, lg00X θ lg00A0 j = (lg00X0Q j : ℝ) ∧ lg00Y θ lg00A0 j = (lg00Y0Q j : ℝ)

theorem exists_isInitAngle : ∃ θ, lg00IsInitAngle θ := by
  refine ⟨fun j => Complex.arg ((lg00X0Q j : ℂ) + (lg00Y0Q j : ℂ) * Complex.I) / (2 * Real.pi),
    fun j => ?_⟩
  set z : ℂ := (lg00X0Q j : ℂ) + (lg00Y0Q j : ℂ) * Complex.I with hz
  have h2π : 2 * Real.pi * (Complex.arg z / (2 * Real.pi)) = Complex.arg z := by
    field_simp
  have hnorm : Real.sqrt (2 * lg00Act lg00A0 j) = ‖z‖ := by
    rw [Complex.norm_def, Complex.normSq_apply, lg00Act_A0]
    congr 1
    simp only [hz, lg00I0Q, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · simp only [lg00X]
    rw [h2π, hnorm, Complex.norm_mul_cos_arg]
    simp [hz]
  · simp only [lg00Y]
    rw [h2π, hnorm, Complex.norm_mul_sin_arg]
    simp [hz]

/-- The rational identities `Q⁻ᵀ X₀ = ξ` and `Q Y₀ = η`. -/
theorem lg00QinvT_X0 : ∀ i, ∑ k, lg00QinvT i k * lg00X0Q k = lg00Table3Q.1 i := by
  decide +kernel

theorem lg00Q_Y0 : ∀ i, ∑ k, lg00Q i k * lg00Y0Q k = lg00Table3Q.2 i := by
  decide +kernel

/-- **The chart point of the initial point**: `Ψ(θ, a₀) = Table 3` at an initial angle `θ`. -/
theorem lg00Psi_of_isInitAngle {θ : Fin 2 → ℝ} (hθ : lg00IsInitAngle θ) :
    lg00Psi (θ, lg00A0) = lg00Table3 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [lg00Psi, lg00Xi, lg00Table3, fun k => (hθ k).1]
    rw [← lg00QinvT_X0 i]
    push_cast
    rfl
  · simp only [lg00Psi, lg00Eta, lg00Table3, fun k => (hθ k).2]
    rw [← lg00Q_Y0 i]
    push_cast
    rfl

/-! ### Normal-mode actions -/

/-- The action of LG00's j-th normal mode at `z = (ξ, η)`: `((Qᵀξ)ⱼ² + (Q⁻¹η)ⱼ²)/2`. -/
def lg00NormalAction (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (j : Fin 2) : ℝ :=
  ((∑ k, (lg00Q k j : ℝ) * z.1 k) ^ 2 + (∑ k, (lg00QinvT k j : ℝ) * z.2 k) ^ 2) / 2

/-- `Qᵀ Q⁻ᵀ = 1` and `(Q⁻ᵀ)ᵀ Q = 1` (exact). -/
theorem lg00Q_QinvT_sum : ∀ j m, ∑ k, lg00Q k j * lg00QinvT k m = if j = m then 1 else 0 := by
  decide +kernel

theorem lg00QinvT_Q_sum : ∀ j m, ∑ k, lg00QinvT k j * lg00Q k m = if j = m then 1 else 0 := by
  decide +kernel

theorem sum_mul_sum_of_delta {A B : Fin 2 → Fin 2 → ℚ}
    (h : ∀ j m, ∑ k, A k j * B k m = if j = m then 1 else 0) (x : Fin 2 → ℝ) (j : Fin 2) :
    ∑ k, (A k j : ℝ) * ∑ m, (B k m : ℝ) * x m = x j := by
  have h' : ∀ m, ∑ k, (A k j : ℝ) * (B k m : ℝ) = if j = m then 1 else 0 := fun m => by
    have := congrArg (fun q : ℚ => (q : ℝ)) (h j m)
    push_cast at this
    split_ifs at this ⊢ <;> simpa using this
  calc ∑ k, (A k j : ℝ) * ∑ m, (B k m : ℝ) * x m
      = ∑ m, (∑ k, (A k j : ℝ) * (B k m : ℝ)) * x m := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = x j := by simp [h']

/-- On positive actions, the normal-mode action of `Ψ(θ, a)` is `I_c + ℓ a`. -/
theorem lg00NormalAction_lg00Psi {p : (Fin 2 → ℝ) × (Fin 2 → ℝ)} (hp : p ∈ lg00PositivePhase)
    (j : Fin 2) : lg00NormalAction (lg00Psi p) j = lg00Act p.2 j := by
  have hX : ∑ k, (lg00Q k j : ℝ) * (lg00Psi p).1 k = lg00X p.1 p.2 j :=
    sum_mul_sum_of_delta lg00Q_QinvT_sum (lg00X p.1 p.2) j
  have hY : ∑ k, (lg00QinvT k j : ℝ) * (lg00Psi p).2 k = lg00Y p.1 p.2 j :=
    sum_mul_sum_of_delta lg00QinvT_Q_sum (lg00Y p.1 p.2) j
  rw [lg00NormalAction, hX, hY, lg00X, lg00Y, mul_pow, mul_pow,
    Real.sq_sqrt (by linarith [hp j])]
  have := Real.cos_sq_add_sin_sq (2 * Real.pi * p.1 j)
  linear_combination (lg00Act p.2 j) * this

end LG00.Confinement
