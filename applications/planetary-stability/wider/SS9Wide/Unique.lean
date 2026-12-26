/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9L.SizeResult
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniqueness on any subinterval of a separated orbit

For a transformed reference solution, no tube assumption on a competing
solution is necessary. A barrier argument uses a local Lipschitz bound
only where the two solutions are close.
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open SS9 SS9.Data SS9.Edge SS9.Bands SS9.Barycentric SS9.ExtendedAxis Set

theorem tube_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z v : ℝ → E} {T K : ℝ} (hk : 0 ≤ K) (ini : z 0 = 0)
    (der : ∀ s ∈ Icc 0 T, HasDerivWithinAt z (v s) (Icc 0 T) s)
    (lip : ∀ s ∈ Icc 0 T, ‖z s‖ ≤ 1/1000 → ‖v s‖ ≤ K * ‖z s‖)
    {t : ℝ} (ht : t ∈ Icc 0 T) : z t = 0 := by
  by_contra ne
  let ε := min (‖z t‖/2) (1/1000)
  have he : 0 < ε := lt_min (half_pos (norm_pos_iff.mpr ne)) (by norm_num)
  let B (s : ℝ) := ε * Real.exp ((K+1)*(s-T))
  have pos (s : ℝ) : 0 < B s := mul_pos he (Real.exp_pos _)
  have bound (s : ℝ) (hs : s ∈ Icc 0 T) : B s ≤ ε := by
    refine mul_le_of_le_one_right he.le ?_
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hk]) (sub_nonpos.mpr hs.2))
  have init : ‖z 0‖ ≤ B 0 := by rw [ini,norm_zero]; exact (pos 0).le
  have d (s : ℝ) : HasDerivAt B ((K+1)*B s) s := by
    have e := ((((hasDerivAt_id' s).sub_const T).const_mul (K+1)).exp).const_mul ε
    convert e using 1
    unfold B
    ring
  have small : ‖z t‖ ≤ B t := by
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := z) (f' := v)
      (B := B) (B' := fun s ↦ (K+1)*B s)
      (fun s hs ↦ (der s hs).continuousWithinAt)
      (fun s hs ↦ (der s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)) init d ?_ ht
    intro s hs eq
    have hs' := Ico_subset_Icc_self hs
    have l := lip s hs' (eq.le.trans ((bound s hs').trans (min_le_right _ _)))
    rw [eq] at l
    linarith only [l,pos s]
  have u := small.trans ((bound t ht).trans (min_le_left _ _))
  linarith only [u,norm_pos_iff.mpr ne]

theorem local_force {q u : Configuration 3} (sep : Separated q)
    (tiny : ‖u‖ ≤ 1/1000) :
    ‖newton kappa masses (q+u) - newton kappa masses q‖ ≤ 150 * ‖u‖ := by
  have edge {p v : Vec 3} (far : 12/100 ≤ len p) (dv : ‖v‖ ≤ 2/1000) :
      ‖gravity kappa (p+v) - gravity kappa p‖ ≤ 140 * ‖v‖ := by
    have a : (1:ℝ)/10 + 7/4 * (2/1000) ≤ len p := by linarith only [far]
    have b := gravity_lip parameters.dim parameters.grav (by norm_num) a dv
      (show ‖(0:Vec 3)‖ ≤ 2/1000 by norm_num)
    norm_num at b
    exact b
  rw [newton_def,newton_def,assemble_sub]
  have pn := norm_nonneg u
  refine le_trans (assemble_norm (a := 140*‖u‖) (b := 140*(2*‖u‖))
    parameters.mass (by positivity) (by positivity) ?_ ?_) (by linarith only [pn])
  · intro i
    have b := norm_le_pi_norm u i
    exact (edge (p := q i) (v := u i) (by linarith only [sep.1 i])
      (by linarith only [b,tiny])).trans (mul_le_mul_of_nonneg_left b (by norm_num))
  · intro i k ne
    simp only [Pi.sub_apply,Pi.add_apply,add_sub_add_comm]
    exact (edge (sep.2 i k ne) (pair_small tiny i k)).trans
      (mul_le_mul_of_nonneg_left (pair_norm _ i k) (by norm_num))

theorem local_field {x y : State 3} (sep : Separated x.1) (tiny : ‖y-x‖ ≤ 1/1000)
    (t : ℝ) :
    ‖field acceleration t y - field acceleration t x‖ ≤ 160000 * ‖y-x‖ := by
  have hn := norm_nonneg (y-x)
  have u : ‖y.1-x.1‖ ≤ ‖y-x‖ := fst_le (y-x)
  have f := local_force sep (u.trans tiny)
  rw [add_sub_cancel] at f
  apply max_le
  · exact (snd_le (y-x)).trans (by linarith only [hn])
  · change ‖acceleration y.1 - acceleration x.1‖ ≤ _
    rw [acceleration,scale_newton,scale_newton,← smul_sub,norm_smul,Real.norm_eq_abs]
    norm_num
    linarith only [f,u,hn]

theorem unique_separated {T : ℝ} {x y : ℝ → State 3}
    (dx : Follows acceleration x 0 T) (dy : Follows acceleration y 0 T) (ini : y 0 = x 0)
    (sep : ∀ s ∈ Icc 0 T, Separated (x s).1) : EqOn x y (Icc 0 T) := by
  intro t ht
  symm
  apply sub_eq_zero.mp
  exact tube_zero (z := fun s ↦ y s - x s)
    (v := fun s ↦ field acceleration s (y s) - field acceleration s (x s))
    (K := 160000) (by norm_num) (sub_eq_zero.mpr ini)
    (fun s hs ↦ (dy s hs).sub (dx s hs))
    (fun s hs tiny ↦ local_field (sep s hs) tiny s) ht

theorem detailed_of_relative {T : ℝ} {x : ℝ → State 3} (dx : Follows acceleration x 0 T)
    (sep : ∀ s ∈ Icc 0 T, Separated (x s).1)
    (bands : ∀ s ∈ Icc 0 T, InBands (x s).1)
    (axes : ∀ s ∈ Icc 0 T, Within (x s)) : SS9L.Size.Detailed (x 0) T := by
  have unique (y : ℝ → State 3) (hy : y 0 = x 0) (dy : Follows acceleration y 0 T) :=
    unique_separated dx dy hy sep
  obtain ⟨y,hy,dy,uy,rest⟩ :=
    reconstruct (κ := 32^2*kappa) parameters.mass rfl dx unique sep
  have du : Follows acceleration (fun t ↦ observe (y t)) 0 T :=
    map_orbit (relativeMap 3) (relative_law _ _) dy
  have eq := unique _ ((congrArg observe hy).trans (observe_embed _ _)) du
  refine ⟨y,hy,dy,uy,?_⟩
  intro t ht
  obtain ⟨p,q,d⟩ := rest t ht
  have e : x t = observe (y t) := eq ht
  have b := bands t ht
  have a := axes t ht
  rw [e] at a b
  exact ⟨p,q,d,b,a⟩

end SS9Wide
end
end
