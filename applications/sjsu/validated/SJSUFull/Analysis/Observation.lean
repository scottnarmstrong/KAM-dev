/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Analysis.Sensitivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Polynomial residual tests for the two scalar observations at a vertex. -/
public section
noncomputable section
namespace SJSUAnalysis.Orbital
open Set Edge
variable {d : ℕ} {q v x y : Vec d} {γ r w η ψ : ℝ}

/-- The data use the full nominal q,v. Values η and ψ approximate 1/a
and e² before rounding down to the output grid. -/
structure Observation (γ : ℝ) (q v : Vec d) (η ψ : ℝ) : Prop where
  position : sqLen q ∈ Icc (16:ℝ) 1089
  speed : sqLen v ≤ 49
  recip : ∃ w : ℝ, 0 ≤ w ∧ |sqLen q*w^2-1| ≤ 1/10^14 ∧
    |γ*(η-2*w)+sqLen v| ≤ 1/10^14
  bound : |η| ≤ 1
  angular : |γ*(ψ-1)+angularSq q v*η| ≤ 1/10^14

theorem reciprocal_check (hr : 4 ≤ r) (hw : 0 ≤ w)
    (ht : |r^2*w^2-1| ≤ 1/10^14) : |1/r-w| ≤ 1/10^14 := by
  have hp : 0 < r := by linarith only [hr]
  have hb : 1 ≤ (r*w+1)*r := by
    linarith only [hr,mul_nonneg (sq_nonneg r) hw]
  calc
    _ ≤ |1/r-w| * ((r*w+1)*r) := le_mul_of_one_le_right (abs_nonneg _) hb
    _ = |r^2*w^2-1| := by
      rw [← abs_of_nonneg (zero_le_one.trans hb), ← abs_mul,← abs_neg ((1/r-w)*((r*w+1)*r))]
      congr 1
      field_simp
      ring
    _ ≤ _ := ht

namespace Observation
variable (h : Observation γ q v η ψ)
include h

theorem nearby (hd : d ≤ 3) (hq : ‖x-q‖ ≤ 1/10^12) (hv : ‖y-v‖ ≤ 1/10^12) :
    Nearby q v x y := by
  refine ⟨hd,⟨?_,?_⟩,?_,hq,hv⟩
  · apply le_of_sq_le_sq _ (len_nonneg _)
    rw [len_sq]
    exact le_trans (by norm_num) h.position.1
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [len_sq]
    exact h.position.2.trans (by norm_num)
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [len_sq]
    exact h.speed.trans (by norm_num)

theorem inverse_error (hg : 39 ≤ γ) (hn : Nearby q v x y) :
    |alpha γ x y - η| ≤ 2/10^12 := by
  obtain ⟨w,hw,ht,hη⟩ := h.recip
  have hp : 0 < γ := by linarith only [hg]
  have hq : 0 < len q := lt_of_lt_of_le (by norm_num) hn.radius.1
  have hx : 0 < len x := lt_of_lt_of_le (by norm_num) hn.radius'.1
  rw [← len_sq] at ht
  have hw' := reciprocal_check hn.radius.1 hw ht
  have hr : |1/len x - 1/len q| ≤ (2/10^12)/12 := by
    rw [show 1/len x - 1/len q = (len q-len x)/(len x*len q) by field_simp,
      abs_div,abs_of_pos (mul_pos hx hq),abs_sub_comm]
    have hb : 12 ≤ len x*len q := le_trans (by norm_num)
      (mul_le_mul hn.radius'.1 hn.radius.1 (by norm_num) hx.le)
    exact (div_le_div_of_nonneg_right ((len_distance x q).trans hn.position)
      (mul_pos hx hq).le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb)
  have he : |(sqLen y - sqLen v + (γ*(η-2*w)+sqLen v))/γ| ≤
      (30/10^12 + 1/10^14)/39 := by
    rw [abs_div,abs_of_pos hp]
    exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
      (add_le_add hn.squaredSpeed hη)) hp.le).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hg)
  rw [show alpha γ x y - η = 2*((1/len x-1/len q)+(1/len q-w)) -
    (sqLen y - sqLen v + (γ*(η-2*w)+sqLen v))/γ by unfold alpha; field_simp; ring]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hwx := (abs_add_le _ _).trans (add_le_add hr hw')
  linarith only [hwx,he]

theorem square_error (hg : 39 ≤ γ) (hn : Nearby q v x y) :
    |ecc γ x y ^ 2 - ψ| ≤ 1/10^8 := by
  have hp : 0 < γ := by linarith only [hg]
  have hx : 0 < len x := lt_of_lt_of_le (by norm_num) hn.radius'.1
  have he := abs_product hn.momentumMax h.bound hn.momentum (h.inverse_error hg hn)
  have hz : ecc γ x y ^ 2 - ψ =
      -((angularSq x y * alpha γ x y - angularSq q v * η) +
        (γ*(ψ-1)+angularSq q v*η))/γ := by
    rw [ecc_square hp hx]
    field_simp
    ring
  rw [hz,abs_div,abs_neg,abs_of_pos hp]
  exact ((div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add he h.angular)) hp.le).trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hg)).trans (by norm_num)
end Observation

end SJSUAnalysis.Orbital
end
