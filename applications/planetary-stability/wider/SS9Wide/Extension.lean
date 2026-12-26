/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9Wide.Elements
public import SS9Wide.Distance
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Local continuation with no reference orbit

Every state passing the orbital-element tests admits a fixed positive
extension inside a much looser region. The small existence interval is
only for the continuation argument. It is not a numerical time step.
-/
@[expose] public section
noncomputable section
namespace SS9Wide.Elements
open SS9 SS9.Edge SS9.Data SS9.Bands SS9.ExtendedAxis SS9L Set Metric

def Safe (x : State 3) : Prop := Separated x.1 ∧ ‖x.2‖ ≤ 20

variable {x y : State 3}

theorem Guard.speed (g : Guard x) : ‖x.2‖ ≤ 18 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 18)).mpr
  intro i
  have p := (g.axis i).1
  unfold alpha at p
  have r := ((bounds g.bands).1 i).1
  have s := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) < 27/100) r.le
  have v := (div_lt_iff₀ (mu_pos i)).mp ((sub_pos.mp p).trans_le s)
  apply (norm_le_len (x.2 i)).trans
  apply le_of_sq_le_sq _ (by norm_num)
  rw [len_sq]
  linarith only [v,(mu_bounds i).2]

theorem Guard.region (g : Guard x) (near : ‖y-x‖ ≤ 1/2000) : Safe y := by
  have dq : ‖y.1 - x.1‖ ≤ 1/2000 := (fst_le (y-x)).trans near
  have dv : ‖y.2 - x.2‖ ≤ 1/2000 := (snd_le (y-x)).trans near
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    have d := sublower (by decide : 3 ≤ 3) (x.1 i) (y.1 i - x.1 i)
    rw [add_sub_cancel] at d
    have low : 27/100 ≤ lowerAU i.val := by fin_cases i <;> norm_num [lowerAU,Bands.low]
    have b : ‖y.1 i - x.1 i‖ ≤ 1/2000 := (norm_le_pi_norm _ i).trans dq
    linarith only [d,low,b,(g.radial_margin i).1]
  · intro i j ne
    have d := sublower (by decide : 3 ≤ 3) (x.1 i - x.1 j)
      ((y.1 i - x.1 i) - (y.1 j - x.1 j))
    rw [sub_sub_sub_comm (y.1 i),add_sub_cancel] at d
    have b : ‖(y.1 i - x.1 i) - (y.1 j - x.1 j)‖ ≤ 2 * ‖y.1-x.1‖ :=
      pair_norm (y.1-x.1) i j
    rw [sub_sub_sub_comm (y.1 i)] at b
    linarith only [d,b,dq,((bounds g.bands).2.1 i j ne).1]
  · linarith only [norm_le_norm_sub_add y.2 x.2,dv,g.speed]

theorem Guard.safe (g : Guard x) : Safe x := g.region (by norm_num)

def duration : ℝ := 1/10^7

theorem Guard.extend (g : Guard x) :
    ∃ z, Solves (field acceleration) x duration z ∧ ∀ t ∈ Icc 0 duration, Safe (z t) := by
  let t₀ : Icc (0:ℝ) duration := ⟨0,le_rfl,by norm_num [duration]⟩
  have size (s : ℝ) (u : State 3) (hu : ‖u-x‖ ≤ 1/2000) :
      ‖field acceleration s u‖ ≤ 4100 := by
    have safe := g.region hu
    exact max_le (safe.2.trans (by norm_num)) (acceleration_cap safe.1)
  have pl : IsPicardLindelof (field acceleration) t₀ x (1/2000) 0 4100 160000 := by
    constructor
    · norm_num
      intro t _ _
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro u hu v hv
      rw [mem_closedBall,dist_eq_norm] at hu hv
      rw [dist_eq_norm,dist_eq_norm]
      have d := norm_sub_le_norm_sub_add_norm_sub u x v
      rw [norm_sub_rev x] at d
      have near : ‖u-v‖ ≤ 1/1000 := by linarith only [hu,hv,d]
      exact_mod_cast local_field (g.region hv).1 near t
    · intro u _
      exact continuousOn_const
    · intro t _ u hu
      norm_num [mem_closedBall,dist_eq_norm] at hu ⊢
      exact size t u hu
    · norm_num [t₀,duration]
  obtain ⟨z,hz,dz⟩ := pl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have ode : Solves (field acceleration) x duration z := ⟨hz,dz⟩
  refine ⟨z,ode,?_⟩
  intro t ht
  have init : ‖z 0 - x‖ ≤ (4101:ℝ)*0 := by simp [ode.1]
  have dev (s : ℝ) (hs : s ∈ Ico 0 duration) :
      HasDerivWithinAt (fun r ↦ z r - x) (field acceleration s (z s)) (Ici s) s :=
    (ode.right s hs).sub_const x
  have d (s : ℝ) : HasDerivAt (fun r ↦ (4101:ℝ)*r) 4101 s := by
    simpa using (hasDerivAt_id' s).const_mul (4101:ℝ)
  have cap (s : ℝ) (hs : s ∈ Icc 0 duration) : 4101*s ≤ 1/2000 := by
    unfold duration at hs
    linarith only [hs.2]
  apply g.region
  refine le_trans ?_ (cap t ht)
  refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary
    (f' := fun s ↦ field acceleration s (z s)) (B' := fun _ ↦ 4101)
    (ode.continuous.sub continuousOn_const) dev init d ?_ ht
  intro s hs he
  exact lt_of_le_of_lt (size s (z s) (he.le.trans (cap s (Ico_subset_Icc_self hs)))) (by norm_num)

end SS9Wide.Elements
end
end
