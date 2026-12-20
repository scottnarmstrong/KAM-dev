/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A small fixed-precision interval calculus for the conversion of the initial state.
The supplied integer bounds can be rounded outwards at every operation. -/
public section
noncomputable section
namespace SJSUAnalysis.Fixed

@[expose] def S : ℤ := 10^76
@[expose] def H := (S:ℝ)
theorem positive : 0 < H := by norm_num [H,S]
theorem twice : 0 < H*H := mul_pos positive positive

@[expose] def Has (x : ℝ) (lo hi : ℤ) := (lo:ℝ) ≤ H*x ∧ H*x ≤ hi

variable {x y : ℝ} {a b c d l u : ℤ}

theorem point (h : |x - (a:ℝ)/10^76| ≤ (b:ℝ)/10^76) :
    Has x (a-b) (a+b) := by
  rw [← show H = (10:ℝ)^76 by norm_num [H,S]] at h
  rw [abs_le,← neg_div,div_le_iff₀ positive,le_div_iff₀ positive,
    sub_mul,div_mul_cancel₀ _ positive.ne'] at h
  unfold Has
  push_cast
  constructor <;> linarith [h.1,h.2]

theorem near {z r : ℝ} (h : Has x a b)
    (hl : H*(z-r) ≤ a) (hu : (b:ℝ) ≤ H*(z+r)) :
    |x-z| ≤ r := by
  have ha := le_of_mul_le_mul_left (hl.trans h.1) positive
  have hb := le_of_mul_le_mul_left (h.2.trans hu) positive
  rw [abs_le]
  constructor <;> linarith

theorem relax (h : Has x a b) (test : l ≤ a ∧ b ≤ u) : Has x l u := by
  refine ⟨le_trans ?_ h.1,le_trans h.2 ?_⟩
  · exact_mod_cast test.1
  · exact_mod_cast test.2

theorem add (h : Has x a b) (k : Has y c d) : Has (x+y) (a+c) (b+d) := by
  simp only [Has,mul_add,Int.cast_add]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

theorem neg (h : Has x a b) : Has (-x) (-b) (-a) := by
  simp only [Has,mul_neg,Int.cast_neg,neg_le_neg_iff]
  exact ⟨h.2,h.1⟩

theorem sub (h : Has x a b) (k : Has y c d) : Has (x-y) (a-d) (b-c) := by
  simpa only [sub_eq_add_neg] using add h (neg k)

private theorem corners {p q r t z w L : ℝ} (hp : p ≤ z) (hq : z ≤ q)
    (hr : r ≤ w) (ht : w ≤ t) (hpr : L ≤ p*r) (hpt : L ≤ p*t)
    (hqr : L ≤ q*r) (hqt : L ≤ q*t) : L ≤ z*w := by
  rcases le_total 0 w with hw|hw
  · apply le_trans _ (mul_le_mul_of_nonneg_right hp hw)
    rcases le_total 0 p with hp'|hp'
    · exact hpr.trans (mul_le_mul_of_nonneg_left hr hp')
    · exact hpt.trans (mul_le_mul_of_nonpos_left ht hp')
  apply le_trans _ (mul_le_mul_of_nonpos_right hq hw)
  rcases le_total 0 q with hq'|hq'
  · exact hqr.trans (mul_le_mul_of_nonneg_left hr hq')
  · exact hqt.trans (mul_le_mul_of_nonpos_left ht hq')

theorem mul (h : Has x a b) (k : Has y c d)
    (test : l*S ≤ a*c ∧ l*S ≤ a*d ∧ l*S ≤ b*c ∧ l*S ≤ b*d ∧
        a*c ≤ u*S ∧ a*d ≤ u*S ∧ b*c ≤ u*S ∧ b*d ≤ u*S) : Has (x*y) l u := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := test
  have id : H*(x*y)*H = (H*x)*(H*y) := by ring
  constructor
  · apply le_of_mul_le_mul_right _ positive
    rw [id]
    apply corners h.1 h.2 k.1 k.2
    all_goals unfold H
    · exact_mod_cast h1
    · exact_mod_cast h2
    · exact_mod_cast h3
    · exact_mod_cast h4
  apply le_of_mul_le_mul_right _ positive
  rw [id,← neg_le_neg_iff,← neg_mul,← neg_mul]
  apply corners (neg_le_neg h.2) (neg_le_neg h.1) k.1 k.2
  all_goals rw [neg_mul,neg_mul,neg_le_neg_iff]; unfold H
  · exact_mod_cast h7
  · exact_mod_cast h8
  · exact_mod_cast h5
  · exact_mod_cast h6

theorem divide (h : Has x a b) (k : Has y c d)
    (test : 0 < c ∧ l*c ≤ a*S ∧ l*d ≤ a*S ∧ b*S ≤ u*c ∧ b*S ≤ u*d) :
    Has (x/y) l u := by
  obtain ⟨hc,h1,h2,h3,h4⟩ := test
  have hy : 0 < H*y := lt_of_lt_of_le (by exact_mod_cast hc) k.1
  have yn : y ≠ 0 := right_ne_zero_of_mul hy.ne'
  have id : H*(x/y)*(H*y) = H*x*H := by field_simp
  constructor
  · apply le_of_mul_le_mul_right _ hy
    rw [id]
    apply le_trans _ (mul_le_mul_of_nonneg_right h.1 positive.le)
    rcases le_total 0 (l:ℝ) with hl|hl
    · apply (mul_le_mul_of_nonneg_left k.2 hl).trans
      unfold H
      exact_mod_cast h2
    apply (mul_le_mul_of_nonpos_left k.1 hl).trans
    unfold H
    exact_mod_cast h1
  apply le_of_mul_le_mul_right _ hy
  rw [id]
  apply (mul_le_mul_of_nonneg_right h.2 positive.le).trans
  rcases le_total 0 (u:ℝ) with hu|hu
  · apply le_trans _ (mul_le_mul_of_nonneg_left k.1 hu)
    unfold H
    exact_mod_cast h3
  apply le_trans _ (mul_le_mul_of_nonpos_left k.2 hu)
  unfold H
  exact_mod_cast h4

theorem root (h : Has x a b) (test : 0 ≤ l ∧ 0 ≤ u ∧ l*l ≤ a*S ∧ b*S ≤ u*u) :
    Has (Real.sqrt x) l u := by
  obtain ⟨hl,hu,h1,h2⟩ := test
  have ha : (l:ℝ)*l ≤ (a:ℝ)*H := by unfold H; exact_mod_cast h1
  have hb : (b:ℝ)*H ≤ (u:ℝ)*u := by unfold H; exact_mod_cast h2
  have hx : 0 ≤ H*x*H := le_trans (mul_self_nonneg _) (ha.trans
    (mul_le_mul_of_nonneg_right h.1 positive.le))
  have nx := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left hx positive) positive
  have id : H*Real.sqrt x*(H*Real.sqrt x) = H*x*H := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt nx]
    ring
  constructor
  · apply le_of_sq_le_sq _ (mul_nonneg positive.le (Real.sqrt_nonneg _))
    rw [sq,sq,id]
    exact ha.trans (mul_le_mul_of_nonneg_right h.1 positive.le)
  apply le_of_sq_le_sq _ (by exact_mod_cast hu)
  rw [sq,sq,id]
  exact (mul_le_mul_of_nonneg_right h.2 positive.le).trans hb

end SJSUAnalysis.Fixed
end
