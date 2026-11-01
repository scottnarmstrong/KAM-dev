/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import LG00.Physical.Transport
public import KAM.Application.Confinement.Periodic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Constructions

/-!
# LG00-CONF: the chart Hamiltonian and its field on an action box

The certificate's real chart Hamiltonian `lg00Hc = (κ/ℓ) H₁₁ ∘ Ψ` (LG00-PHYS) and its Hamiltonian
field `X = hamiltonianVectorField lg00Hc` (frozen orientation `(∂_a H, −∂_θ H)`):

* `continuous_lg00Hc`; `analyticAt_lg00Hc`, `analyticAt_hamField`: analytic on the positive-action
  phase space `lg00PositivePhase`;
* `lg00Hc_add_int`, `hamField_add_int`: `ℤ²`-periodic in the angles;
* `fderiv_hamiltonianVectorField`: `DH(X_H) = 0` (energy conservation), for any `H`;
* `boxSet_subset_positivePhase`: a box `[α, β]` with `I_c + ℓ α > 0` lies in positive actions;
* `exists_lipschitz_hamField`: `X` is Lipschitz and bounded on `ℝ² × [α, β]`
  (`exists_lipschitzOnWith_of_periodic`).
-/

@[expose] public noncomputable section

open Set KAM
open scoped NNReal

namespace LG00.Confinement

open KAM.Application.Confinement

/-- **Energy conservation**: `DH(p)(X_H(p)) = 0`. -/
theorem fderiv_hamiltonianVectorField (H : Phase → ℝ) (p : Phase) :
    fderiv ℝ H p (hamiltonianVectorField H p) = 0 := by
  set L := fderiv ℝ H p with hL
  have hv : hamiltonianVectorField H p =
      L ((0 : Fin 2 → ℝ), Pi.single 0 1) • ((Pi.single 0 1 : Fin 2 → ℝ), (0 : Fin 2 → ℝ)) +
      L ((0 : Fin 2 → ℝ), Pi.single 1 1) • ((Pi.single 1 1 : Fin 2 → ℝ), (0 : Fin 2 → ℝ)) +
      (-L ((Pi.single 0 1 : Fin 2 → ℝ), (0 : Fin 2 → ℝ))) •
        ((0 : Fin 2 → ℝ), (Pi.single 0 1 : Fin 2 → ℝ)) +
      (-L ((Pi.single 1 1 : Fin 2 → ℝ), (0 : Fin 2 → ℝ))) •
        ((0 : Fin 2 → ℝ), (Pi.single 1 1 : Fin 2 → ℝ)) := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;>
      simp [hamiltonianVectorField, hL]
  rw [hv]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

theorem analyticAt_lg00H11 (w : Phase) : AnalyticAt ℝ (fun w : Phase => lg00H11 w.1 w.2) w := by
  unfold lg00H11
  generalize lg00H11Table = T
  induction T with
  | nil => simpa using analyticAt_const
  | cons t T ih =>
    simp only [List.map_cons, List.sum_cons]
    refine AnalyticAt.add ?_ ih
    exact (((analyticAt_const.mul ((analyticAt_coord_fst w 0).pow _)).mul
      ((analyticAt_coord_fst w 1).pow _)).mul ((analyticAt_coord_snd w 0).pow _)).mul
      ((analyticAt_coord_snd w 1).pow _)

theorem continuous_lg00H11 : Continuous (fun w : Phase => lg00H11 w.1 w.2) :=
  differentiable_lg00H11.continuous

theorem continuous_lg00Psi : Continuous lg00Psi := by
  unfold lg00Psi lg00Xi lg00Eta lg00X lg00Y lg00Act
  fun_prop

theorem continuous_lg00Hc : Continuous lg00Hc := by
  unfold lg00Hc
  exact continuous_const.mul (continuous_lg00H11.comp continuous_lg00Psi)

theorem analyticAt_lg00Hc {p : Phase} (hp : p ∈ lg00PositivePhase) : AnalyticAt ℝ lg00Hc p := by
  unfold lg00Hc
  exact analyticAt_const.mul ((analyticAt_lg00H11 (lg00Psi p)).comp (analyticAt_lg00Psi hp))

theorem analyticAt_hamField {p : Phase} (hp : p ∈ lg00PositivePhase) :
    AnalyticAt ℝ (hamiltonianVectorField lg00Hc) p := by
  have hD : AnalyticAt ℝ (fderiv ℝ lg00Hc) p := (analyticAt_lg00Hc hp).fderiv
  have happ : ∀ v : Phase, AnalyticAt ℝ (fun q => fderiv ℝ lg00Hc q v) p := fun v =>
    ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp hD
  unfold hamiltonianVectorField
  exact (analyticAt_pi_iff.2 fun i => happ _).prod (analyticAt_pi_iff.2 fun i => (happ _).neg)

theorem isOpen_lg00PositivePhase' : IsOpen lg00PositivePhase := by
  have : lg00PositivePhase = ⋂ j : Fin 2, {z : Phase | 0 < lg00Act z.2 j} := by
    ext z
    simp [lg00PositivePhase]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (by unfold lg00Act; fun_prop)

theorem lg00Hc_eq (q : Phase) :
    lg00Hc q = ((lg00Kappa / lg00Ell : ℚ) : ℝ) * lg00H11 (lg00Psi q).1 (lg00Psi q).2 := rfl

/-- `ℤ²`-periodicity of the chart Hamiltonian. -/
theorem lg00Hc_add_int (p : Phase) (k : Fin 2 → ℤ) :
    lg00Hc (p.1 + (fun j => (k j : ℝ)), p.2) = lg00Hc p := by
  rw [lg00Hc_eq, lg00Hc_eq, shift_eq, lg00Psi_add_int]

/-- `ℤ²`-periodicity of the field. -/
theorem hamField_add_int (p : Phase) (k : Fin 2 → ℤ) :
    hamiltonianVectorField lg00Hc (p.1 + (fun j => (k j : ℝ)), p.2) =
      hamiltonianVectorField lg00Hc p := by
  have hshift : (fun q : Phase => lg00Hc (q + ((fun j => (k j : ℝ)), (0 : Fin 2 → ℝ)))) =
      lg00Hc := by
    funext q
    rw [← shift_eq]
    exact lg00Hc_add_int q k
  have hD : fderiv ℝ lg00Hc (p.1 + (fun j => (k j : ℝ)), p.2) = fderiv ℝ lg00Hc p := by
    have h := congrArg (fun f => fderiv ℝ f p) hshift
    rw [fderiv_comp_add_right, ← shift_eq] at h
    exact h
  simp only [hamiltonianVectorField, hD]

theorem boxSet_subset_positivePhase {α β : Fin 2 → ℝ}
    (hpos : ∀ j, 0 < (lg00Ic j : ℝ) + (lg00Ell : ℝ) * α j) :
    boxSet α β ⊆ lg00PositivePhase := by
  intro p hp j
  have hl : (0 : ℝ) ≤ lg00Ell := by norm_num [lg00Ell]
  have := mul_le_mul_of_nonneg_left (hp.1 j) hl
  simp only [lg00Act]
  linarith [hpos j]

/-- **The field is Lipschitz and bounded on the action box.** -/
theorem exists_lipschitz_hamField {α β : Fin 2 → ℝ}
    (hpos : ∀ j, 0 < (lg00Ic j : ℝ) + (lg00Ell : ℝ) * α j) :
    ∃ K : ℝ≥0, ∃ C : ℝ, LipschitzOnWith K (hamiltonianVectorField lg00Hc) (boxSet α β) ∧
      ∀ p ∈ boxSet α β, ‖hamiltonianVectorField lg00Hc p‖ ≤ C :=
  exists_lipschitzOnWith_of_periodic isOpen_lg00PositivePhase'
    (boxSet_subset_positivePhase hpos)
    (AnalyticOnNhd.contDiffOn_of_completeSpace fun _ hp => analyticAt_hamField hp)
    hamField_add_int

end LG00.Confinement
