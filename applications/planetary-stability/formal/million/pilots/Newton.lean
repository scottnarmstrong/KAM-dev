/-
Copyright (c) 2026. All rights reserved.
-/
module
public import Inverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three rounded Newton iterations for an inverse proposal

The only assumption on the initial left inverse is a norm bound and
a residual bound. Each iteration takes the floor on the existing
dyadic grid. The conclusion checks the actual Boolean frame predicate.
-/
@[expose] public section
noncomputable section
namespace SS9L.Refinement
open SS9 SS9.Join SS9.Wide SS9L.Inverses
set_option exponentiation.threshold 8192

def step (F P : Rows) : X →ₗ[ℝ] X :=
  act P + ((LinearMap.id : X →ₗ[ℝ] X) - (act P).comp (act F)).comp (act P)

def improve (F P : Rows) : Rows := rounded (entries (step F P))

def refineThree (F P : Rows) : Rows := improve F (improve F (improve F P))

structure Estimate (F P : Rows) (u v : ℝ) : Prop where
  size : ∀ x, ‖act P x‖ ≤ u * ‖x‖
  residual : ∀ x, ‖x - act P (act F x)‖ ≤ v * ‖x‖

def Forward (F : Rows) : Prop := ∀ x, ‖act F x‖ ≤ (220/100:ℝ) * ‖x‖

variable {F P G : Rows} {u v a b : ℝ}

theorem residual_identity (F P : Rows) (x : X) :
    x - step F P (act F x) =
    (x - act P (act F x)) - act P (act F (x - act P (act F x))) := by
  simp only [step,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
    LinearMap.id_apply,map_sub]
  abel

theorem Estimate.next (h : Estimate F P u v) (f : Forward F) (hv : 0 ≤ v)
    (top : a ≤ 649994999) (size : u*(1+v) + 1/10^25 ≤ a)
    (res : v^2 + 22/10^26 ≤ b) :
    Estimate F (improve F P) a b ∧ (∀ i, improve F P i < 2^(128*54)) := by
  have H (x : X) : ‖step F P x‖ ≤ u*(1+v)*‖x‖ := by
    have d := h.residual (act P x)
    have q := mul_le_mul_of_nonneg_left (h.size x) hv
    simp only [step,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply]
    apply (norm_add_le _ _).trans
    linarith only [h.size x,d,q]
  have C (x : X) : ‖step F P x‖ ≤ 649994999*‖x‖ :=
    (H x).trans (mul_le_mul_of_nonneg_right (by linarith only [size,top]) (norm_nonneg x))
  refine ⟨⟨?_,?_⟩,rounded_word (pointwise C)⟩
  · intro x
    apply (norm_le_norm_sub_add (act (improve F P) x) (step F P x)).trans
    have A : ‖act (improve F P) x - step F P x‖ ≤ 1/10^25*‖x‖ := by
      rw [improve]
      exact approximate (T := step F P) C x
    linarith only [A,H x,mul_le_mul_of_nonneg_right size (norm_nonneg x)]
  · intro x
    have H₁ : ‖x - step F P (act F x)‖ ≤ v^2 * ‖x‖ := by
      rw [residual_identity,pow_two,mul_assoc]
      exact (h.residual _).trans (mul_le_mul_of_nonneg_left (h.residual x) hv)
    have H₂ : ‖act (improve F P) (act F x) - step F P (act F x)‖ ≤
        1/10^25*‖act F x‖ := by
      rw [improve]
      exact approximate (T := step F P) C (act F x)
    rw [norm_sub_rev] at H₂
    apply (norm_sub_le_norm_sub_add_norm_sub x (step F P (act F x)) _).trans
    linarith only [H₁,H₂,f x,mul_le_mul_of_nonneg_right res (norm_nonneg x)]

theorem acceptance (state : ℕ → ℤ) (f : Forward F)
    (p : Estimate F P 563000000 (131/1000)) :
    (∀ i, refineThree F P i < 2^(128*54)) ∧
    Frames.frame ⟨state,F,refineThree F P⟩ = true := by
  obtain ⟨h,_⟩ := p.next (a := 637000000) (b := 172/10000) f (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨j,_⟩ := h.next (a := 648000000) (b := 3/10000) f (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨k,word⟩ := j.next (a := 649000000) (b := 1/10^7) f (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [refineThree]
  refine ⟨word,passes_rows state F _ f ?_ ?_⟩
  · intro x
    exact (k.size x).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg x))
  · intro x
    exact (k.residual x).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg x))

def Good (G P : Rows) : Prop :=
  (∀ x, ‖act G x‖ ≤ ‖x‖) ∧ Estimate G P 563000000 (1/1000)

theorem weighted (p : Good G P) (f : Forward F) (state : ℕ → ℤ)
    (err : ∀ x, ‖act P (act G x - act F x)‖ ≤ 13/100 * ‖x‖) :
    (∀ i, refineThree F P i < 2^(128*54)) ∧
    Frames.frame ⟨state,F,refineThree F P⟩ = true := by
  refine acceptance state f ⟨p.2.size,?_⟩
  intro x
  have E := err x
  simp only [map_sub] at E
  apply (norm_sub_le_norm_sub_add_norm_sub x (act P (act G x)) _).trans
  linarith only [p.2.residual x,E]

theorem nearby (p : Good G P) (state : ℕ → ℤ)
    (err : ∀ x, ‖act F x - act G x‖ ≤ 23/10^11 * ‖x‖) :
    (∀ i, refineThree F P i < 2^(128*54)) ∧
    Frames.frame ⟨state,F,refineThree F P⟩ = true := by
  apply weighted p _ state
  · intro x
    have d := p.2.size (act G x - act F x)
    rw [norm_sub_rev (act G x)] at d
    linarith only [d,err x,norm_nonneg x]
  · intro x
    apply (norm_le_norm_sub_add _ (act G x)).trans
    linarith only [err x,p.1 x,norm_nonneg x]

end SS9L.Refinement
end
end
