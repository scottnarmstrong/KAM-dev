/-
Copyright (c) 2026. All rights reserved.
-/
module
public import SS9.SecondOrder
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Controlling a twice differentiable curve by both of its endpoints

An interior deviation is at most the endpoint bound plus h²/8 times
the largest acceleration. Only one-sided derivatives are needed at
the endpoints of a step.
-/
@[expose] public section
noncomputable section
namespace SS9Wide
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {z v a : ℝ → E} {t h M R : ℝ}

theorem majorize {u : ℝ} {B D : ℝ → ℝ}
    (der : ∀ s ∈ Icc u h, HasDerivWithinAt z (v s) (Icc u h) s)
    (ini : ‖z u‖ ≤ B u) (poly : ∀ s, HasDerivAt B (D s) s)
    (cap : ∀ s ∈ Icc u h, ‖v s‖ ≤ D s)
    (ht : t ∈ Icc u h) : ‖z t‖ ≤ B t :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := z) (f' := v)
    (fun s hs ↦ (der s hs).continuousWithinAt)
    (fun s hs ↦ (der s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    ini poly (fun s hs ↦ cap s (Ico_subset_Icc_self hs)) ht

theorem interpolate_weighted (p q : E)
    (hh : 0 < h) (ht : t ∈ Icc 0 h) (hm : 0 ≤ M)
    (l : ‖p - t • q‖ ≤ R + M/2*t^2)
    (r : ‖p + (h-t) • q‖ ≤ R + M/2*(h-t)^2) :
    ‖p‖ ≤ R + M/8*h^2 := by
  have v := sub_nonneg.mpr ht.2
  have decomp : h • p = (h-t) • (p - t • q) + t • (p + (h-t) • q) := by
    rw [smul_sub,smul_add,smul_smul,smul_smul,mul_comm (h-t) t,sub_smul]
    abel
  have n := norm_add_le ((h-t) • (p - t • q)) (t • (p + (h-t) • q))
  rw [← decomp,norm_smul,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hh,abs_of_nonneg v,abs_of_nonneg ht.1] at n
  have k := n.trans (add_le_add (mul_le_mul_of_nonneg_left l v)
    (mul_le_mul_of_nonneg_left r ht.1))
  apply le_of_mul_le_mul_left _ hh
  linarith only [k,mul_nonneg (mul_nonneg hm hh.le) (sq_nonneg (h-2*t))]

theorem interpolate (hh : 0 < h) (ht : t ∈ Icc 0 h)
    (dz : ∀ s ∈ Icc 0 h, HasDerivWithinAt z (v s) (Icc 0 h) s)
    (dv : ∀ s ∈ Icc 0 h, HasDerivWithinAt v (a s) (Icc 0 h) s)
    (l : ‖z 0‖ ≤ R) (r : ‖z h‖ ≤ R)
    (bound : ∀ s ∈ Icc 0 h, ‖a s‖ ≤ M) :
    ‖z t‖ ≤ R + M/8*h^2 := by
  have hm := (norm_nonneg _).trans (bound t ht)
  apply interpolate_weighted _ (v t) hh ht hm
  · have der (s : ℝ) (hs : s ∈ Icc 0 h) :
        HasDerivWithinAt (fun x ↦ z x - x • v x) (-(s • a s)) (Icc 0 h) s := by
      have e := (dz s hs).sub ((hasDerivAt_id' s).hasDerivWithinAt.smul (dv s hs))
      rw [show -(s • a s) = v s - (s • a s + (1:ℝ) • v s) by rw [one_smul]; abel]
      exact e
    have d (s : ℝ) : HasDerivAt (fun x ↦ R + M/2*x^2) (M*s) s := by
      convert (((hasDerivAt_id' s).pow 2).const_mul (M/2)).const_add R using 1
      ring
    refine majorize der (by simpa using l) d ?_ ht
    intro s hs
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,mul_comm]
    exact mul_le_mul_of_nonneg_right (bound s hs) hs.1
  · let f := fun s ↦ z s + (h-s) • v s
    have sub : Icc t h ⊆ Icc 0 h := Icc_subset_Icc ht.1 le_rfl
    have der (s : ℝ) (hs : s ∈ Icc t h) :
        HasDerivWithinAt (fun x ↦ f x - f t) ((h-s) • a s) (Icc t h) s := by
      have e := ((dz s (sub hs)).add (((hasDerivAt_id' s).const_sub h).hasDerivWithinAt.smul
        (dv s (sub hs)))).sub_const (f t)
      simpa [f,add_comm,add_assoc,add_left_comm] using e.mono sub
    have d (s : ℝ) :
        HasDerivAt (fun x ↦ M/2*((h-t)^2 - (h-x)^2)) (M*(h-s)) s := by
      convert ((((hasDerivAt_id' s).const_sub h).pow 2).const_sub ((h-t)^2)).const_mul
        (M/2) using 1
      ring
    have cap (s : ℝ) (hs : s ∈ Icc t h) : ‖(h-s) • a s‖ ≤ M * (h-s) := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs.2),mul_comm]
      exact mul_le_mul_of_nonneg_right (bound s (sub hs)) (sub_nonneg.mpr hs.2)
    have k := majorize der (by simp) d cap (show h ∈ Icc t h from ⟨ht.2,le_rfl⟩)
    simp only [sub_self,zero_smul,zero_pow (by decide : 2 ≠ 0),sub_zero,f,add_zero] at k
    rw [norm_sub_rev] at k
    exact (norm_le_norm_sub_add _ (z h)).trans (by linarith only [k,r])

theorem interpolate_lip {ε : ℝ} (hh : h ∈ Icc (1/8:ℝ) (1/4))
    (dz : ∀ s ∈ Icc 0 h, HasDerivWithinAt z (v s) (Icc 0 h) s)
    (dv : ∀ s ∈ Icc 0 h, HasDerivWithinAt v (a s) (Icc 0 h) s)
    (l : ‖z 0‖ ≤ R) (r : ‖z h‖ ≤ R)
    (bound : ∀ s ∈ Icc 0 h, ‖a s‖ ≤ 8*‖z s‖ + ε) (ht : t ∈ Icc 0 h) :
    ‖z t‖ ≤ (R + ε/128)/(15/16) := by
  have hz : ContinuousOn z (Icc 0 h) := fun s hs ↦ (dz s hs).continuousWithinAt
  obtain ⟨s,hs,peak⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ hz.norm
  have pos : 0 < h := lt_of_lt_of_le (by norm_num) hh.1
  have cap (u : ℝ) (hu : u ∈ Icc 0 h) : ‖a u‖ ≤ 8 * ‖z s‖ + ε :=
    (bound u hu).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (show ‖z u‖ ≤ ‖z s‖ from peak hu) (by norm_num : (0:ℝ) ≤ 8)) _)
  have k := interpolate pos hs dz dv l r cap
  have q := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le hh.2 2)
    (div_nonneg ((norm_nonneg _).trans (cap t ht)) (by norm_num : (0:ℝ) ≤ 8))
  exact le_trans (show ‖z t‖ ≤ ‖z s‖ from peak ht) (by linarith only [k,q])

end SS9Wide
end
end
