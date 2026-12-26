/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.AbsoluteSum
public import SS9Wide.Refined
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Accumulate the original tangent-column checks with their individual weights

The forcing for each column is bounded by the stored inequalities.
Linearity gives a sum proportional to the absolute coefficient sum.
Only the drift since the start of the leg pays the full factor of 54.
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 SS9.Data SS9.Wide SS9.Coeff SS9.Million SS9L Set

def columnError : ℝ := 296/10^21

theorem weighted_columns {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : Label 3 → E} {r : ℝ} (hh : ∀ i, ‖z i‖ ≤ r) (w : State 3) :
    ‖combine z w‖ ≤ r * totalSize w := by
  rw [totalSize,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right (hh i) (abs_nonneg _)

theorem weighted_variation {s : Segment} {h : ℚ}
    (c : ResidualTest s h solarMass planetRatios directLimits)
    {t : ℝ} (ht : t ∈ Icc 0 (h:ℝ)) (w : State 3) :
    ‖Jac ((stepPath s.q s.y).state t).1 ((stepPath s.q s.y).basis t w).1 -
      (stepPath s.q s.y).second t w‖ ≤ columnError * totalSize w := by
  change ‖newtonJac kappa masses (read s.q t) (combine (fun i ↦ arc (s.y i) t) w).1 -
    combine (fun i ↦ read (second (s.y i)) t) w‖ ≤ _
  rw [combine_fst,linear_combine,combined_sub]
  apply weighted_columns
  intro i
  have mass : MassBound (ratios planetRatios) := ratios_eq.symm ▸ parameters.mass
  have col := c.tangent_error ht solar_pos mass Million.valid i
  rw [solar_eq,ratios_eq] at col
  exact col.trans (by norm_num [directLimits,columnError])

def sumCost (r S : ℝ) : ℝ := charge r (columnError * S)

theorem sumCost_mono {r R S U : ℝ} (hr : 0 ≤ r) (h : r ≤ R) (k : S ≤ U) :
    sumCost r S ≤ sumCost R U := by
  have reach : tightReach r ≤ tightReach R := by unfold tightReach; linarith only [h]
  have pos : 0 ≤ tightReach r := by unfold tightReach; linarith only [hr]
  have sq := pow_le_pow_left₀ pos reach 2
  norm_num [sumCost,charge,columnError,Budget.resize,budget,Budget.joinError,
    stateUnit,matrixUnit]
  linarith only [sq,h,k]

structure SumRate (r : ℝ → ℝ) (T S : ℝ) : Prop where
  range : ∀ t ∈ Icc 0 T, r t ∈ Icc 0 ceiling
  pay : ∀ t h : ℝ, 0 ≤ t → t+h ≤ T → h ∈ Icc (1/8:ℝ) (1/4) →
    h * sumCost (r t) (54 * (r t - r 0) + S) ≤ r (t+h) - r t

variable {v w : SS9.Wide.Node} {u : Tape} {M t : ℕ} {S T : ℝ} {r : ℝ → ℝ}
    {z : State 3}

theorem SumRate.sweep (rate : SumRate r T S) (l : Section v w M t u)
    (fin : l.mesh.time M ≤ T) (init : totalSize ((l.mesh.node 0).coeff z) ≤ S) :
    Sweep l.mesh M z r := by
  have bound (i : ℕ) (hi : i ≤ M) : l.mesh.time i ≤ T :=
    (l.leg.checked.mono hi le_rfl).trans fin
  constructor
  · intro i hi
    exact (rate.range _ ⟨l.leg.checked.nonneg hi,bound i hi⟩).2
  · intro i hi y x drift cap sol
    have nonneg := l.leg.checked.nonneg hi.le
    have clock : l.mesh.time i + l.mesh.width i ≤ T := by
      rw [l.mesh.next_time]
      exact bound _ hi
    have c := l.leg.checked.checks i hi
    have paid := rate.pay _ _ nonneg clock c.duration
    rw [l.mesh.next_time] at paid
    refine le_trans ?_ paid
    have current := (total_gap drift).trans (add_le_add le_rfl init)
    apply charge_step (rate.range _ ⟨nonneg,bound i hi.le⟩) c (smooth l.leg i hi) cap sol
    intro s hs
    rw [l.width hi] at hs
    exact (weighted_variation (l.valid i hi).residual hs _).trans
      (mul_le_mul_of_nonneg_left current (by norm_num [columnError]))

theorem SumRate.reciprocal {b : Barrier}
    (fits : b.Fits T ceiling)
    (governs : ∀ u ∈ Icc 0 ceiling,
      sumCost u (54 * (u - b.radius 0) + S) ≤ b.g*(u+b.d)^2) :
    SumRate b.radius T S := by
  refine ⟨fun _ h ↦ fits.range h,?_⟩
  intro t h ht fin step
  have dur : 0 ≤ h := (by norm_num : (0:ℝ) ≤ 1/8).trans step.1
  have grow := le_add_of_nonneg_right (a := t) dur
  have cap := fits.range (t := t) ⟨ht,grow.trans fin⟩
  have top := fits.range (t := t+h) ⟨ht.trans grow,fin⟩
  have up := fits.mono grow fin
  have scale := sumCost_mono (S := 54 * (b.radius t - b.radius 0) + S) cap.1 up
    (show 54 * (b.radius t - b.radius 0) + S ≤ 54 * (b.radius (t+h) - b.radius 0) + S by
      linarith only [up])
  have pay := fits.step grow fin (by rw [add_sub_cancel_left]; exact step.2)
  rw [add_sub_cancel_left] at pay
  exact (mul_le_mul_of_nonneg_left (scale.trans (governs _ top)) dur).trans
    (le_sub_iff_add_le'.mpr pay)

end SS9Wide
end
end
