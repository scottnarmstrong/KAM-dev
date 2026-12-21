/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Shift.Rates
public import SJSUFull.Shift.Enclosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Bounds on the accumulated interval costs for every possible center time. -/

public section
noncomputable section
namespace SJSUShift.Sparse
open SJSUAnalysis SJSUReplay

structure Estimate (n : ℕ) (Q R u a p : ℝ) : Prop where
  q : 0 ≤ Q
  start : 0 ≤ u
  step : 0 ≤ a
  restart : 0 ≤ p
  cost : Rates Q R a p
  total : u + n*a + (↑(n/10000+1 : ℕ) : ℝ)*p ≤ R
  small : wide*R ≤ 9/10^13

variable {m n i k : ℕ} {u a p Q R ρ : ℝ}

theorem Estimate.bound (h : Estimate n Q R u a p) (b : Bool) (k : ℕ) (hi : i ≤ n) :
    sum b k u a p i ∈ Set.Icc (0:ℝ) R := by
  have hh : number b k i ≤ n/10000+1 := by have := few b k i; omega
  have ha := h.step
  have hp := h.restart
  have hu := h.start
  unfold sum
  refine ⟨by positivity,?_⟩
  exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hi) ha)) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) hp)).trans h.total

theorem Estimate.plan (h : Estimate m Q R u a p) (b : Bool) (k : ℕ) (hn : n ≤ m) :
    Plan n E D Q L (fun i ↦ state (index b k i)) (fun i ↦ matrix (index b k i))
      (sum b k u a p) := by
  refine ⟨fun i hi ↦ ?_,fun i hi ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_left (h.bound b k (hi.trans hn)).2
      (by norm_num [wide])).trans h.small
  · rw [next]
    have eq := monotone ⟨by norm_num [wide],le_rfl⟩ ⟨by norm_num [factor,L],le_rfl⟩
      ⟨h.q,le_rfl⟩ (h.bound b k (hi.le.trans hn)) (index b k i)
    exact add_le_add le_rfl (eq.trans (h.cost.cost _))

theorem central : Estimate 4000000 2 (1/10^18) (1/10^19) (7/10^26) (4/10^22) :=
  ⟨by norm_num,by norm_num,by norm_num,by norm_num,central_rate,
    by norm_num,by norm_num [wide]⟩

@[expose] def input (ρ : ℝ) := 1/10^18 + L*ρ

structure Choice (Q ρ R u a p : ℝ) : Prop where
  estimate : Estimate 400000 Q R u a p
  upper : Q ≤ 2
  beginAt : input ρ ≤ u
  transition : ∀ i, input ρ + factor L * (state i + matrix i * input ρ) ≤ u

theorem Choice.both (h : Choice Q ρ R u a p) (k : ℕ) (hn : n ≤ 400000) :
    Plans n k E D Q L state matrix (sum false k u a p) (sum true k u a p) (input ρ) :=
  ⟨h.estimate.plan false k hn,h.estimate.plan true k hn,
   by rw [first]; exact h.beginAt,by rw [first]; exact h.transition _⟩

theorem planar : Choice 1 (2/10^22) (4/10^15) (246/10^17) (35/10^22) (15/10^19) := by
  refine ⟨⟨by norm_num,by norm_num,by norm_num,by norm_num,planar_rate,
      by norm_num,by norm_num [wide]⟩,by norm_num,by norm_num [input,L],?_⟩
  intro i
  by_cases h : (i+1)%10000 = 0 <;> norm_num [input,L,factor,state,matrix,allowanceX,fee,h]

theorem spatial : Choice 2 (1/10^22) (2/10^15) (123/10^17) (175/10^23) (75/10^20) := by
  refine ⟨⟨by norm_num,by norm_num,by norm_num,by norm_num,spatial_rate,
      by norm_num,by norm_num [wide]⟩,by norm_num,by norm_num [input,L],?_⟩
  intro i
  by_cases h : (i+1)%10000 = 0 <;> norm_num [input,L,factor,state,matrix,allowanceX,fee,h]

end SJSUShift.Sparse
end
