/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Basis.Paired
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Check the arithmetic of the lower estimates for 199 pairs. Each line is
used for offsets from minus eight through eight quarter years.
-/

public section
noncomputable section
namespace SJSUBasis.Radius
open Finset

abbrev Readings := ℕ → Reading

@[expose] def tests (r : Reading) : Bool :=
  decide (r.root^2 ≤ r.a*r.b*r.p*r.q ∧ r.root ≤ 14000000000000)

@[expose] def all (s : Readings) : ℕ → Bool
  | 0 => true
  | n+1 => all s n && tests (s n)

@[expose] def sumRoots (s : Readings) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumRoots s n + (s n).root

@[expose] def verify (s : Readings) :=
  decide (2000000 ≤ (s 0).b ∧ 1200000000000000 ≤ sumRoots s 199) && all s 199

theorem verified {s : Readings} {n i : ℕ} (h : all s n = true) (hi : i < n) :
    (s i).root^2 ≤ (s i).a*(s i).b*(s i).p*(s i).q ∧ (s i).root ≤ 14000000000000 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [all,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · exact of_decide_eq_true h.2
    exact ih h.1 hlt

theorem sum_roots (s : Readings) (n : ℕ) :
    (sumRoots s n:ℝ) = ∑ i ∈ range n, ((s i).root:ℝ) := by
  induction n with
  | zero => simp [sumRoots]
  | succ n ih => rw [sumRoots,sum_range_succ,Nat.cast_add,ih]

theorem total_scale : (6/5:ℝ) ≤ ∑ j ∈ range 17, scale j := by
  norm_num [sum_range_succ,scale,before,after]

theorem charges {s : Readings} (h : 1200000000000000 ≤ sumRoots s 199) :
    (33/25:ℝ) < ∑ i ∈ range 199, ∑ j ∈ range 17, share (s i) j := by
  have ha : (1200000000000000:ℝ) ≤ sumRoots s 199 := by exact_mod_cast h
  have hp := price_pos
  calc
    (33/25:ℝ) < price * 1200000000000000 * (6/5) := by norm_num [price]
    _ ≤ price * sumRoots s 199 * ∑ j ∈ range 17, scale j :=
      mul_le_mul (mul_le_mul_of_nonneg_left ha hp.le) total_scale (by norm_num) (by positivity)
    _ = _ := by
      have hsum : price * sumRoots s 199 = ∑ i ∈ range 199, price * (s i).root := by
        rw [sum_roots,Finset.mul_sum]
      rw [hsum,Finset.sum_mul]
      simp only [share,mul_sum]

/-- Every numerical hypothesis left here is an estimate on a transfer.
The conclusion excludes this scalar argument at the specified radius. -/
theorem excluded {s : Readings} (h : verify s = true) (x : Trial) (adm : x.Admissible)
    (obs : ∀ i < 199, ∀ j < 17, Observed x (s i) i j) : False := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  have hg := entrance adm h.1.1 (obs 0 (by decide) 8 (by decide))
  have hw (i : ℕ) (hi : i < 3999999) : 0 ≤ x.weight i :=
    le_min (Trial.cost_nonneg adm hg (by omega)) (by norm_num)
  apply (not_lt_of_ge (Trial.upper adm hg))
  apply lt_of_lt_of_le (charges h.1.2)
  apply le_trans _ (gather x.weight hw)
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  obtain ⟨hl,hu⟩ := verified h.2 hi'
  exact paired adm hg hi' hj' (obs i hi' j hj') hl hu

end SJSUBasis.Radius
end
