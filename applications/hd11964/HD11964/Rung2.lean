/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/
module

public import HD11964.ChiRot
public import HD11964.CoverPlan
public import HD11964.NoCrossingObs

/-!
# HD 11964: the rung `T = 10²` yr with the reduced-mass observable (statements)

Owner decision (3 November 2026): build the rung `T = 10²` yr, forward-mode design A, in the
`F − G` form. This module holds the consumer side's statements, for the owner's approval.

* **The horizon.** `horizon = 3371/5` model units, at least 100 Julian years (`horizon_years`;
  the time unit is `1 yr/(2π√1.151343)`, design `HD11964-PILOT.md` §1).
* **The drift data.** `data η lo hi : ObsDriftData 2` has `T = horizon`, `d = 1727/10⁶`,
  `ε = 273/10⁶`, `r = 1/250` and the analytic range of `G − Λ` (`loGan`, `hiGan`). Its decided
  check is exactly the per-planet budget `η_i T + (hi_i − lo_i) < d` (`data_ok_iff`).
  `loT`, `hiT` are proposed targets for the range of `F − G` and `etaMax` the bracket bounds they
  leave (`data_ok_of_le`).
* **The headline.** `NoCrossing100` is design §2's statement with `T = horizon`. It is a `Prop`,
  not proved here.
* **Its reduction to the layer's outputs** (`noCrossing100_of_cellBounds`, proved). On the fitted
  cover `fitPlan` of `R(1/500) = R(d + ε)`, it needs the per-cell bounds on the layer's rate
  function `G i` and its `F − G` function `Gr i`, their links to `FHD` and `reducedAction` on the
  representatives, and the budget.

The reduced action `G_i` is rotation-invariant (`reducedAction_chartRot`), so the range glue of
`HD11964.Cover` serves `F − G` (`rangeObs_of_cellBounds`). For the layer's model of `G − Λ`,
`reducedAction_eq_div_sqrt` gives `G_i` on `R(r)` from `Λ_i` and the star distance `r_i` alone.
-/

@[expose] public noncomputable section

open Set KAM KAM.Planetary KAM.Planetary.StrongAMD KAM.Application.LambdaDrift HD11964.Cover
open scoped Real

namespace HD11964.Rung2

/-! ### The horizon and the drift data -/

/-- The horizon `T = 3371/5 = 674.2` model units (at least 100 Julian years). -/
def horizon : ℚ := 3371 / 5

/-- The certified drift `d = 1727/10⁶` of the observable (`d + ε = 1/500`). -/
def drift : ℚ := 1727 / 1000000

/-- `ε = 273/10⁶`, the width of the analytic range of `G_b − Λ_b` on `R(r)` (`hiGan − loGan`). -/
def epsG : ℚ := 273 / 1000000

/-- **The horizon in years**: the time unit is `1 yr/(2π√1.151343)` (Gaussian `G M☉ = 4π²`,
`M⋆ = 1.151343 M☉`), so `T ≥ 100` Julian years. -/
theorem horizon_years : (100 : ℝ) ≤ (horizon : ℝ) / (2 * π * √(1151343 / 1000000)) := by
  have hs0 : 0 < √(1151343 / 1000000 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hs : √(1151343 / 1000000 : ℝ) < 10730066 / 10000000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h1 : 2 * π * √(1151343 / 1000000 : ℝ) < 6741901 / 1000000 :=
    calc 2 * π * √(1151343 / 1000000 : ℝ) < 2 * 3.141593 * (10730066 / 10000000) :=
          mul_lt_mul'' (by linarith [Real.pi_lt_d6]) hs (by linarith [Real.pi_pos]) hs0.le
      _ ≤ 6741901 / 1000000 := by norm_num
  have hT : (horizon : ℝ) = 3371 / 5 := by norm_num [horizon]
  rw [le_div_iff₀ (by positivity), hT]
  linarith

/-- **The drift data of the rung** for the certificate's bracket bounds `η` and range `[lo, hi]`
of `F − G`: `T = horizon`, `d = drift`, `ε = epsG`, `r = 1/250`, `[loG, hiG] = [loGan, hiGan]`. -/
def data (eta lo hi : Fin 2 → ℚ) : ObsDriftData 2 where
  eta := eta
  lo := lo
  hi := hi
  loG := loGan
  hiG := hiGan
  eps := epsG
  T := horizon
  d := drift
  r := 1 / 250

/-- **The decided check of the rung is the budget**: `(data η lo hi).ok` holds iff
`η_i T + (hi_i − lo_i) < d` for both planets. -/
theorem data_ok_iff {eta lo hi : Fin 2 → ℚ} :
    (data eta lo hi).ok = true ↔ ∀ i, eta i * horizon + (hi i - lo i) < drift := by
  constructor
  · intro h
    unfold ObsDriftData.ok at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.1.2
  · intro h
    have hG : ∀ i, (data eta lo hi).hiG i - (data eta lo hi).loG i ≤ (data eta lo hi).eps := by
      intro i; fin_cases i <;> norm_num [data, hiGan, loGan, epsG]
    unfold ObsDriftData.ok
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨decide_eq_true ?_, decide_eq_true ?_⟩, decide_eq_true ?_⟩, decide_eq_true ?_⟩,
      decide_eq_true h⟩, decide_eq_true hG⟩
    all_goals norm_num [data, horizon, drift, epsG]

/-- Proposed target lower ends of the range of `F_i − G_i` on `R(d + ε)`: the high-precision
producer's ranges (HD11964-PROD-G: `[−2.43957, 2.43986]·10⁻⁵` (c), `[−4.57614, 4.56489]·10⁻⁵`
(b)) widened to `±2.5·10⁻⁵` and `±5·10⁻⁵`. -/
def loT : Fin 2 → ℚ := ![-1 / 40000, -1 / 20000]

/-- Proposed target upper ends of the range of `F_i − G_i` (see `loT`). -/
def hiT : Fin 2 → ℚ := ![1 / 40000, 1 / 20000]

/-- The bracket bounds the targets leave: `η_c ≤ 2.48·10⁻⁶`, `η_b ≤ 2.41·10⁻⁶`. -/
def etaMax : Fin 2 → ℚ := ![248 / 100000000, 241 / 100000000]

/-- With the target ranges, every `η ≤ etaMax` passes the decided check. -/
theorem data_ok_of_le {eta : Fin 2 → ℚ} (h : ∀ i, eta i ≤ etaMax i) :
    (data eta loT hiT).ok = true := by
  rw [data_ok_iff]
  intro i
  have h1 := mul_le_mul_of_nonneg_right (h i) (by norm_num [horizon] : (0 : ℚ) ≤ horizon)
  fin_cases i <;> norm_num [etaMax, loT, hiT, horizon, drift] at h1 ⊢ <;> linarith

/-! ### The reduced action: rotation invariance and closed form -/

private theorem planeSq_rot_eq (g : ℝ) (v : Fin 2 → ℝ) : planeSq (Kepler.rot g v) = planeSq v := by
  have h := Kepler.planeLength_rot g v
  unfold planeLength at h
  have h1 : 0 ≤ planeSq (Kepler.rot g v) := by unfold planeSq; positivity
  have h2 : 0 ≤ planeSq v := by unfold planeSq; positivity
  rw [← Real.sq_sqrt h1, ← Real.sq_sqrt h2, h]

/-- The Kepler energies are invariant under the rotation of every body vector. -/
theorem keplerEnergy_rotatePhysical (m : Fin 2 → ℝ) (θ : ℝ) (z : Phase (2 * 2)) (i : Fin 2) :
    keplerEnergy m (SecularForm.rotatePhysical θ z) i = keplerEnergy m z i := by
  unfold keplerEnergy SecularForm.rotatePhysical
  simp only [bodyVector_ofBodies, planeSq_rot_eq, Kepler.planeLength_rot]

/-- **`G_i` is invariant under the chart rotation.** -/
theorem reducedAction_chartRot (i : Fin 2) (θ : ℝ) {w : Phase (2 + 2)}
    (hw : w ∈ poincareProdDom 2) : reducedAction i (chartRot θ w) = reducedAction i w := by
  unfold reducedAction keplerAction keplerAxis
  rw [poincareProd_chartRot nu 1 θ hw, keplerEnergy_rotatePhysical]

/-- **`G_i` on `R(r)` in closed form** (for the layer's model of `G − Λ`): with `k = μ ν_i`,
`a_i = (Λ_i/ν_i)²` and the star distance `r_i = |q_i|` of `Ψ w`,
`G_i = Λ_i / √((1 + k)(1 − k (2 a_i/r_i − 1)))`. -/
theorem reducedAction_eq_div_sqrt {i : Fin 2} {w : Phase (2 + 2)} (hw : w ∈ region rTube) :
    reducedAction i w = fast w.2 i / √((1 + mu * nu i) *
      (1 - mu * nu i * (2 * (fast w.2 i / nu i) ^ 2 /
        planeLength (bodyVector (poincareProd nu 1 w).1 i) - 1))) := by
  obtain ⟨hs, hΛ, hA⟩ := hw
  have hdom := chartSafe_subset_dom nu hs
  obtain ⟨hpro, hfacts, -⟩ := sec_domain_chart_facts nu_pos hdom
  have hact : nu i * √(keplerAxis nu (poincareProd nu 1 w) i) = fast w.2 i := (hfacts i).1
  have hq := (hpro i).2.1
  have hE := (hpro i).2.2.1
  have hΓ : lpGamma w i ≤ cBar + 2 * rTube := (lpGamma_le_chartAMD w i).trans hA
  have hecc : planeLength (keplerEccVector nu (poincareProd nu 1 w) i) ≤ 93 / 125 := by
    refine chart_ecc_le nu_pos hdom i (Λmin := lamLo i - rTube) ?_ (hΛ i).1 hΓ ?_ (by norm_num) ?_
    all_goals fin_cases i <;> norm_num [lamLo, rTube, cBar]
  obtain ⟨ha, -, -, -, -, -, -, hperi, -, -⟩ := orbital_identities i ⟨nu_pos i, hq, hE⟩
  have hperi' : keplerAxis nu (poincareProd nu 1 w) i * (32 / 125) ≤
      planeLength (bodyVector (poincareProd nu 1 w).1 i) := by
    refine le_trans ?_ hperi
    exact mul_le_mul_of_nonneg_left (by linarith) ha.le
  have hk0 : 0 ≤ mu * nu i := mul_nonneg mu_nonneg (nu_pos i).le
  have hk : mu * nu i ≤ 1 / 1000 := by fin_cases i <;> norm_num [mu, nu]
  have h2 : 2 * keplerAxis nu (poincareProd nu 1 w) i /
      planeLength (bodyVector (poincareProd nu 1 w).1 i) ≤ 125 / 16 := by
    rw [div_le_iff₀ hq]; linarith
  have hku : mu * nu i * (2 * keplerAxis nu (poincareProd nu 1 w) i /
      planeLength (bodyVector (poincareProd nu 1 w).1 i) - 1) < 1 := by
    calc _ ≤ mu * nu i * (125 / 16) := mul_le_mul_of_nonneg_left (by linarith) hk0
      _ < 1 := by linarith
  have hax : keplerAxis nu (poincareProd nu 1 w) i = (fast w.2 i / nu i) ^ 2 := by
    rw [← hact, mul_div_cancel_left₀ _ (nu_pos i).ne', Real.sq_sqrt ha.le]
  have heq := keplerAction_redMass_eq_div_sqrt (nu_pos i) mu_nonneg hq hE hku
  unfold reducedAction
  rw [heq, ← hax]
  exact congrArg (· / _) hact

/-! ### The range glue for `F − G` -/

/-- **Range glue for `F − G`.** Per-cell bounds `‖Gr − c₀‖ ≤ ρ` on the layer's function (at real
`θ`), the cover of `R(d)`, `Gr`'s link to `F − G_i` on the representatives and `F`'s rotation
invariance give `c₀ − ρ ≤ F − G_i ≤ c₀ + ρ` on `R(d)`, for `d ≤ 1/500`. -/
theorem rangeObs_of_cellBounds {F : Phase (2 + 2) → ℝ} (i : Fin 2)
    (hFrot : ∀ θ, ∀ w ∈ openHD, F (chartRot θ w) = F w) {d : ℝ} (hd : d ≤ 1 / 500)
    {cells : List AffineCell} (hcov : CoversReps cells d)
    (Gr : (Fin 2 → ℂ) → (Fin 6 → ℂ) → ℂ) {c₀ ρ : ℝ}
    (hlink : ∀ w ∈ repSet cells d,
      F w - reducedAction i w = (Gr (chartAngle w) (fun j => (cellCoord w j : ℂ))).re)
    (hcell : ∀ k ∈ cells, ∀ θ : Fin 2 → ℝ, ∀ u : Fin 6 → ℝ, (∀ j, |u j| ≤ 1) →
      ‖Gr (fun i => (θ i : ℂ)) (cellMapC k.c k.toMx (fun j => (u j : ℂ))) - c₀‖ ≤ ρ) :
    ∀ w ∈ region d, c₀ - ρ ≤ F w - reducedAction i w ∧ F w - reducedAction i w ≤ c₀ + ρ := by
  have hrot : ∀ θ, ∀ w ∈ openHD,
      F (chartRot θ w) - reducedAction i (chartRot θ w) + fast (chartRot θ w).2 i =
        F w - reducedAction i w + fast w.2 i := by
    intro θ w hw
    rw [hFrot θ w hw, reducedAction_chartRot i θ
      (chartSafe_subset_dom nu (openHD_subset_chartSafe hw)), fast_chartRot]
  have h := range_bound_of_cellBounds (F := fun w => F w - reducedAction i w + fast w.2 i)
    hrot (region_subset_openHD hd) hcov i Gr
    (fun w hw => by rw [← hlink w hw]; ring) hcell
  intro w hw
  have h' := h w hw
  simp only [add_sub_cancel_right] at h'
  exact h'

/-! ### The headline statement and its reduction to the layer's outputs -/

/-- **HD 11964: no orbit crossing for 10² years** (the statement, for the owner's approval; not
proved here). Design `HD11964-PILOT.md` §2 with `T = horizon` (`horizon_years`: at least 100
Julian years). There are separations `dStar, dPair > 0` such that every physical initial state with
Kepler actions in `[Λlo, Λhi]`, strong AMD at most `1/100` and positive angular momentum has a
unique moving solution on `[-T, T]` along which the osculating perihelia, the annulus gap, the star
distances and the pair distance stay at least `dStar`, resp. `dPair`. -/
def NoCrossing100 : Prop :=
  ∃ dStar dPair : ℝ, 0 < dStar ∧ 0 < dPair ∧
    ∀ z₀ : Phase (2 * 2), IsPhysicalState nu z₀ →
      (∀ i, lamLo i ≤ keplerAction nu z₀ i ∧ keplerAction nu z₀ i ≤ lamHi i) →
      strongAMD nu z₀ ≤ cBar → 0 < totalMomentum z₀ →
      ∃ z : ℝ → Phase (2 * 2), z 0 = z₀ ∧
        IsMovingSolutionOn nu mu (Icc (-(horizon : ℝ)) horizon) z ∧
        MovingUniqueOn nu mu (Icc (-(horizon : ℝ)) horizon) z ∧
        ∀ t ∈ Icc (-(horizon : ℝ)) horizon,
          (∀ i, dStar ≤
            keplerAxis nu (z t) i * (1 - planeLength (keplerEccVector nu (z t) i))) ∧
          (∀ a : AdjIdx 2, dPair ≤ keplerAxis nu (z t) a.upperIdx *
              (1 - planeLength (keplerEccVector nu (z t) a.upperIdx)) -
            keplerAxis nu (z t) a.1 * (1 + planeLength (keplerEccVector nu (z t) a.1))) ∧
          (∀ i, dStar ≤ planeLength (bodyVector (z t).1 i)) ∧
          (∀ i j, i ≠ j →
            dPair ≤ planeLength (bodyVector (z t).1 i - bodyVector (z t).1 j))

/-- **The headline from the layer's outputs** (proved). On the fitted cover `fitPlan` of
`R(1/500) = R(d + ε)`, `NoCrossing100` follows from:
* the budget `η_i T + (hi_i − lo_i) < d` (the decided check of `data η lo hi`);
* the links, on the representatives: the layer's rate function `G i` is the chart rate of `FHD i`,
  and its range function `Gr i` is `FHD i − G_i` (`G_i = reducedAction i`);
* the per-cell bounds, at real angles and cell variables: `‖G i‖ ≤ η_i` and
  `‖Gr i − (lo_i + hi_i)/2‖ ≤ (hi_i − lo_i)/2`.
The range of `G − Λ` on `R(r)` is analytic (`reducedAction_sub_mem_region`). -/
theorem noCrossing100_of_cellBounds {eta lo hi : Fin 2 → ℚ}
    (hbud : ∀ i, eta i * horizon + (hi i - lo i) < drift)
    (G Gr : Fin 2 → (Fin 2 → ℂ) → (Fin 6 → ℂ) → ℂ)
    (hG : ∀ i, ∀ w ∈ repSet fitPlan.cells ((1 / 500 : ℚ) : ℝ),
      fderiv ℝ (FHD i) w (hamiltonianVectorField (liftChartHam nu mu) w) =
        (G i (chartAngle w) (fun j => (cellCoord w j : ℂ))).re)
    (hGr : ∀ i, ∀ w ∈ repSet fitPlan.cells ((1 / 500 : ℚ) : ℝ),
      FHD i w - reducedAction i w = (Gr i (chartAngle w) (fun j => (cellCoord w j : ℂ))).re)
    (hcG : ∀ i, ∀ k ∈ fitPlan.cells, ∀ θ : Fin 2 → ℝ, ∀ u : Fin 6 → ℝ, (∀ j, |u j| ≤ 1) →
      ‖G i (fun i => (θ i : ℂ)) (cellMapC k.c k.toMx (fun j => (u j : ℂ)))‖ ≤ eta i)
    (hcGr : ∀ i, ∀ k ∈ fitPlan.cells, ∀ θ : Fin 2 → ℝ, ∀ u : Fin 6 → ℝ, (∀ j, |u j| ≤ 1) →
      ‖Gr i (fun i => (θ i : ℂ)) (cellMapC k.c k.toMx (fun j => (u j : ℂ))) -
        (((lo i + hi i) / 2 : ℚ) : ℝ)‖ ≤ (((hi i - lo i) / 2 : ℚ) : ℝ)) :
    NoCrossing100 := by
  obtain ⟨dS, dP, hdS, hdP, hmain⟩ := noCrossing_of_regionBounds_obs_analytic
  have hD : (data eta lo hi).ok = true := data_ok_iff.2 hbud
  have hr : ((data eta lo hi).r : ℝ) = rTube := by norm_num [data, rTube]
  have hde : ((data eta lo hi).d : ℝ) + (data eta lo hi).eps = ((1 / 500 : ℚ) : ℝ) := by
    norm_num [data, drift, epsG]
  have hd5 : ((1 / 500 : ℚ) : ℝ) ≤ 1 / 500 := by norm_num
  have hη : ∀ i, ∀ w ∈ region (((data eta lo hi).d : ℝ) + (data eta lo hi).eps),
      |fderiv ℝ (FHD i) w (hamiltonianVectorField (liftChartHam nu mu) w)| ≤
        ((data eta lo hi).eta i : ℝ) := by
    intro i w hw
    rw [hde] at hw
    exact bracket_bound_of_cellBounds isOpen_openHD openHD_subset_chartSafe
      (differentiableOn_FHD i) (fun θ w hw => rotInv_FHD i θ hw) (region_subset_openHD hd5)
      fitPlan_covers (G i) (hG i) (hcG i) w hw
  have hFG : ∀ i, ∀ w ∈ region (((data eta lo hi).d : ℝ) + (data eta lo hi).eps),
      ((data eta lo hi).lo i : ℝ) ≤ FHD i w - reducedAction i w ∧
        FHD i w - reducedAction i w ≤ (data eta lo hi).hi i := by
    intro i w hw
    rw [hde] at hw
    have h := rangeObs_of_cellBounds i (fun θ w hw => (rotInv_FHD i θ hw).2) hd5
      fitPlan_covers (Gr i) (hGr i) (hcGr i) w hw
    have e1 : (((lo i + hi i) / 2 : ℚ) : ℝ) - (((hi i - lo i) / 2 : ℚ) : ℝ) = (lo i : ℝ) := by
      push_cast; ring
    have e2 : (((lo i + hi i) / 2 : ℚ) : ℝ) + (((hi i - lo i) / 2 : ℚ) : ℝ) = (hi i : ℝ) := by
      push_cast; ring
    rw [e1, e2] at h
    exact h
  refine ⟨dS, dP, hdS, hdP, fun z₀ hphys hbox hC hL => ?_⟩
  exact hmain (data eta lo hi) hD hr (fun i => ⟨le_rfl, le_rfl⟩) FHD openHD isOpen_openHD
    (by rw [hde]; exact region_subset_openHD hd5) differentiableOn_FHD hη hFG
    z₀ hphys hbox hC hL

end HD11964.Rung2

end
