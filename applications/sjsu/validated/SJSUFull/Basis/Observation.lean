/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Basis.Spacing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Each line gives four integer lower bounds on norms of the true flow
derivatives between two times and from the epoch. The last integer
is a lower bound for the square root of the product.
-/

public section
noncomputable section
namespace SJSUBasis.Radius

structure Reading where
  a : ℕ
  b : ℕ
  p : ℕ
  q : ℕ
  root : ℕ
  deriving Inhabited

@[expose] def before (j : ℕ) : ℝ := (3/5:ℝ)^((8-j)+(j-8))
@[expose] def after (j : ℕ) : ℝ := (3/5:ℝ)^((7-j)+(j-7))
@[expose] def scale (j : ℕ) : ℝ := (before j)^2 * after j
@[expose] def price : ℝ := (128/135) / (10^15 * (101/100)^2)
@[expose] def share (r : Reading) (j : ℕ) := price * r.root * scale j

/-- External data still needed to use the result. The first two inequalities
bound transfers from the epoch, and the last two transfers in opposite
directions. The displacement of the times by j-8 steps is allowed for. -/
structure Observed (x : Trial) (r : Reading) (i j : ℕ) : Prop where
  first : r.a * before j ≤ (101/100) * x.b (left i j) * x.g
  second : r.b * before j ≤ (101/100) * x.b (right i j) * x.g
  cross : r.p * (before j * after j) ≤ (101/100) * x.b (left i j) * x.c (right i j)
  back : r.q * (before j * after j) ≤ (101/100) * x.b (right i j) * x.c (left i j)

theorem entrance {x : Trial} {r : Reading} (h : x.Admissible)
    (m : 2000000 ≤ r.b) (obs : Observed x r 0 8) : 100000 ≤ x.g := by
  have high : (2000000:ℝ) ≤ r.b := by exact_mod_cast m
  have hh := obs.second
  rw [show before 8 = 1 by norm_num [before],mul_one] at hh
  have hj : right 0 8 < 4000000 := by decide
  have pos : 0 < (101/100) * x.b (right 0 8) := by linarith [h.bMin _ hj]
  have eg : 0 ≤ x.g := by
    by_contra! e
    linarith [mul_neg_of_pos_of_neg pos e]
  linarith [mul_le_mul_of_nonneg_right (h.bMax _ hj) eg]

theorem scale_nonneg (j : ℕ) : 0 ≤ scale j := by
  unfold scale after before
  positivity

theorem scale_bound (j : ℕ) : scale j ≤ 3/5 := by
  have h : 1 ≤ ((8-j)+(j-8))*2 + ((7-j)+(j-7)) := by omega
  unfold scale before after
  rw [← pow_mul,← pow_add]
  simpa only [pow_one] using
    pow_le_pow_of_le_one (show 0 ≤ (3/5:ℝ) by norm_num) (by norm_num) h

theorem price_pos : 0 < price := by norm_num [price]

theorem share_small {r : Reading} (hr : r.root ≤ 14000000000000) (j : ℕ) :
    share r j ≤ 1/125 := by
  have hh : (r.root : ℝ) ≤ 14000000000000 := by exact_mod_cast hr
  calc
    _ ≤ price * 14000000000000 * (3/5) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hh price_pos.le) (scale_bound j)
        (scale_nonneg j) (by have := price_pos; positivity)
    _ ≤ _ := by norm_num [price]

end SJSUBasis.Radius
end
