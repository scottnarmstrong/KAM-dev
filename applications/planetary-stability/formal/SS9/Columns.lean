/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from KAM-dev at a5e39faadf1ac4d2cbb800853d2f1e0931060d0a for the spatial ten-body problem.
-/
module
public import SS9.Polynomials
public import SS9.Transport
public import SS9.Frame
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Phase components in the order position, velocity, then body and coordinate. -/
@[expose] public section
noncomputable section
namespace SS9.Coeff
open SS9

variable {d : ℕ}

theorem config_bound {f : Configuration d} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i a, |f i a| ≤ r) : ‖f‖ ≤ r := by
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hr).mpr
  intro a
  rw [Real.norm_eq_abs]
  exact h i a

def pick (w : State d) (i : Label d) : ℝ :=
  if i.1 = 0 then w.1 i.2.1 i.2.2 else w.2 i.2.1 i.2.2

theorem pick_add (w v : State d) (i : Label d) : pick (w+v) i = pick w i + pick v i := by
  unfold pick
  split <;> rfl
theorem pick_sub (w v : State d) (i : Label d) : pick (w-v) i = pick w i - pick v i := by
  unfold pick
  split <;> rfl
theorem pick_smul (r : ℝ) (w : State d) (i : Label d) : pick (r • w) i = r * pick w i := by
  unfold pick
  split <;> rfl

theorem pick_bound (w : State d) (i : Label d) : |pick w i| ≤ ‖w‖ := by
  unfold pick
  rw [← Real.norm_eq_abs]
  split
  · exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (fst_le _))
  exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (snd_le _))

theorem phase_bound {w : State d} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i, |pick w i| ≤ r) : ‖w‖ ≤ r := by
  rw [Prod.norm_def]
  exact max_le (config_bound hr fun i k ↦ h (0,i,k)) (config_bound hr fun i k ↦ h (1,i,k))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def combine (z : Label d → E) (w : State d) : E := ∑ i, pick w i • z i

def columnsMap (z : Label d → E) : State d →ₗ[ℝ] E :=
  {
    toFun := combine z
    map_add' := by
      intro w v
      simp only [combine,pick_add,add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro r w
      simp only [RingHom.id_apply,combine,pick_smul,Finset.smul_sum,smul_smul] }

theorem columns_apply (z : Label d → E) (w : State d) : columnsMap z w = combine z w := rfl

theorem combined_bound {z : Label d → E} {r : ℝ} (hh : ∀ i, ‖z i‖ ≤ r) (w : State d) :
    ‖combine z w‖ ≤ (18*d:ℝ)*r*‖w‖ := by
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _i : Label d, ‖w‖*r)
  · apply Finset.sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (pick_bound _ _) (hh _) (norm_nonneg _) (norm_nonneg _)
  rw [Finset.sum_const,Finset.card_univ,show Fintype.card (Label d) = 18*d by
    simp [Label,Fintype.card_prod,← mul_assoc],nsmul_eq_mul]
  push_cast
  ring_nf
  exact le_rfl

theorem combined_sub (z z' : Label d → E) (w : State d) :
    combine z w - combine z' w = combine (fun i ↦ z i-z' i) w := by
  simp only [combine,smul_sub,Finset.sum_sub_distrib]

theorem combine_fst (z : Label d → State d) (w : State d) :
    (combine z w).1 = combine (fun i ↦ (z i).1) w := by
  simp only [combine,Prod.fst_sum,Prod.smul_fst]

theorem combine_snd (z : Label d → State d) (w : State d) :
    (combine z w).2 = combine (fun i ↦ (z i).2) w := by
  simp only [combine,Prod.snd_sum,Prod.smul_snd]

def stepPath (x : Orbit d) (y : Plan d) : Arc (Configuration d) where
  state := arc x
  accel := read (speed (speed x))
  basis t := columnsMap fun i ↦ arc (y i) t
  second t w := combine (fun i ↦ read (speed (speed (y i))) t) w

theorem step_deriv (x : Orbit d) (y : Plan d) (t : ℝ) (w : State d) :
    HasDerivAt (fun s ↦ (stepPath x y).basis s w)
      (((stepPath x y).basis t w).2,(stepPath x y).second t w) t := by
  have hh : HasDerivAt (fun s ↦ combine (fun i ↦ arc (y i) s) w)
      (combine (fun i ↦ ((arc (y i) t).2,read (speed (speed (y i))) t)) w) t :=
    HasDerivAt.fun_sum fun i _ ↦ (arc_deriv (y i) t).const_smul (pick w i)
  apply (show combine (fun i ↦ ((arc (y i) t).2,read (speed (speed (y i))) t)) w =
      (((stepPath x y).basis t w).2,(stepPath x y).second t w) from ?_) ▸ hh
  apply Prod.ext
  · rw [combine_fst]
    exact (combine_snd (fun i ↦ arc (y i) t) w).symm
  exact combine_snd _ _

end SS9.Coeff
end
end
