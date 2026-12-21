/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Replay.Boundary
public import SJSUFull.Replay.PrefixWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Comparison with at most 400 extra terms for resets. Each is bounded using
the uniform inverse estimate. The quadratic term keeps the measured sum.
-/

public section
noncomputable section
namespace SJSUReplay
open SJSUAnalysis SJSUAnalysis.PlanarRecords PlanarSummary Finset

@[expose] def extra (r : ℝ) := 12000000*(1/2^100 + 1/2^35*r)

@[expose] def charge (B C : Nat → ℝ) (r : ℝ) (i : Nat) :=
  delta (B i) (C (i+1)) (2/10^32) (2/10^16) 1 (allowanceX i) (allowanceF i) r

@[expose] def gross (s : Summary) :=
  summed 4000000 12000000 (2/10^32) (2/10^16) 1 (2*(1/2^160)) (24/2^96)
    (start s) (recordZ s.weighted)

theorem total_limit (rev : Bool) :
    gross (summary rev) + 400*extra (start (summary rev)) ≤ 9/10*start (summary rev) := by
  cases rev <;> norm_num [gross,summary,start,extra,forwardSummary,backwardSummary,
    recordC,recordZ,summed,otherTerms]

theorem fee_total (r : ℝ) (n : Nat) : ∑ i ∈ range n, fee i r = (↑(n/10000 : Nat) : ℝ)*r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,fee]
    split
    · rw [show (n+1)/10000 = n/10000+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [show (n+1)/10000 = n/10000 by omega,add_zero]

variable {B C : Nat → ℝ} {n i : Nat} {rev : Bool}

theorem paid (r : ℝ) (hr : 0 ≤ r) (hc : C (i+1) ≤ 12000000) :
    charge B C r i ≤
      increments B C (2/10^32) (2/10^16) 1 (2*(1/2^160)) (24/2^96) r i + fee i (extra r) := by
  unfold charge allowanceX allowanceF increments delta fee
  split
  · have hh := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ (1/2^100 : ℝ) + 1/2^35*r by positivity)
    unfold extra
    linarith only [hh]
  simp

theorem extra_total (hn : n ≤ 4000000) {r : ℝ} (hr : 0 ≤ r) :
    ∑ i ∈ range n, fee i (extra r) ≤ 400*extra r := by
  rw [fee_total]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n/10000 ≤ 400 by omega))
    (by unfold extra; positivity)

theorem accumulation (hn : n ≤ 4000000)
    (m : Measurement B C n 12000000 (recordZ (summary rev).weighted)) :
    Accumulation (charge B C (start (summary rev))) n (start (summary rev)) := by
  let r := start (summary rev)
  let a := increments B C (2/10^32) (2/10^16) 1 (2*(1/2^160)) (24/2^96) r
  have p := Method.costs hn rev
  have hr : 0 ≤ r := p.Rpos.le
  refine ⟨p.Rpos,?_,?_⟩
  · intro j hj
    have := m.C0 _ hj
    have h₁ := fee_nonneg j (show 0 ≤ (1 : ℝ)/2^35 by norm_num)
    have h₂ := fee_nonneg j (show 0 ≤ (1 : ℝ)/2^100 by norm_num)
    have := p.Rpos
    unfold charge delta forcing allowanceX allowanceF
    positivity
  have ordinary : ∑ i ∈ range n, a i ≤ gross (summary rev) := by
    refine le_trans (sum_le_sum (s := range n)
      (fun i hi => p.inc m (mem_range.mp hi))) ?_
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum,← mul_assoc]
    unfold gross summed
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by norm_num))
        (by unfold otherTerms; have := p.Rpos; positivity)
    exact mul_le_mul_of_nonneg_left m.weighted (by positivity)
  have every (i : Nat) (hi : i ∈ range n) :=
    paid (B := B) (C := C) r hr (m.Cmax _ (mem_range.mp hi))
  refine le_trans (sum_le_sum every) ?_
  rw [sum_add_distrib]
  exact (add_le_add ordinary (extra_total hn hr)).trans (total_limit rev)

end SJSUReplay
end
