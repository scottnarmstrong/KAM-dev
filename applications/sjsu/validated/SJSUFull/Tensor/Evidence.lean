/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Link
public import SJSUFull.Tensor.Sound
public import SJSUFull.Tensor.Reduction
import Mathlib.Tactic.Positivity

/-!
Select a single sequence of polynomials on the whole path and interpret
the arithmetic comparisons as the residual hypotheses of the long test.
-/

public section
noncomputable section
namespace SJSUQuadratic.Tensor
open SJSUReplay Long

structure Compatible (p : Limits) (d : Design) : Prop where
  plan : p.plan = d.plan
  frame : (p.frame : ℝ)/2^96 ≤ d.B
  bend : (p.bend : ℝ)/2^96 ≤ d.H
  join : 1/10^11 ≤ d.W
  error : 1/10^10 ≤ d.L

variable {p : Limits} {d : Design} {s t : Pin} {rev : Bool} {n : ℕ}

theorem extension (g : Compatible p d) (h : p.Segment rev 0 n s t) :
    ∃ (a : Series) (b : Extension), b.Checked a d rev n := by
  obtain ⟨hn,x,h₀,_,hk⟩ := h.tests
  have hs : (x 0).v.z = SJSUReplay.initial rev := by
    rw [h₀]
    funext j
    exact of_decide_eq_true (all12_true (h.origin rfl) j)
  have hg (i : ℕ) (hi : i ≤ n) : p.good (x i) = true := by
    cases i with
    | zero => exact (hk 0 (Nat.zero_le _) hn).first
    | succ i => exact (hk i (Nat.zero_le _) hi).last
  simp only [Limits.good,Bool.and_eq_true,decide_eq_true_eq] at hg
  have step (i : ℕ) : ∃ c : Piece, i < n → c.Test i (x i) (x (i+1)) := by
    by_cases hi : i < n
    · obtain ⟨c,hc⟩ := (hk i (Nat.zero_le _) hi).localTest
      exact ⟨c,fun _ => hc⟩
    obtain ⟨c,_⟩ := (hk 0 (Nat.zero_le _) hn).localTest
    exact ⟨c,fun hl => (hi hl).elim⟩
  let c := fun i => (step i).choose
  have ok (i : ℕ) (hi : i < n) : (c i).Test i (x i) (x (i+1)) := (step i).choose_spec hi
  let a : Series := ⟨fun i ↦ (x i).v,fun i ↦ (c i).d⟩
  let b : Extension := ⟨fun i ↦ bend (x i).z,fun i ↦ poly (c i).e.z,
    fun i ↦ accel (c i).e.z⟩
  refine ⟨a,b,⟨hs,?_,?_⟩,?_,fun i hi ↦ bounded (hg i hi).2 g.bend,
    fun i hi ↦ at_left (ok i hi).start,?_,fun i _ t _ ↦ derivative _ t,?_⟩
  · rw [← g.plan]
    exact fun i hi ↦ (hg i hi).1.1
  · exact fun i hi ↦ ⟨(c i).w,(ok i hi).first,(ok i hi).joint⟩
  · intro i hi
    have hc : ((x i).v.b : ℝ) ≤ p.frame := Nat.cast_le.mpr (hg i hi).1.2
    exact (div_le_div_of_nonneg_right hc (by positivity)).trans g.frame
  · intro i hi w
    exact (at_right (ok i hi).stop w).trans (mul_le_mul_of_nonneg_right g.join (sq_nonneg _))
  intro i hi t ht w
  have hh := Fast.reduction (ok i hi).first (ok i hi).second
  exact (defect (Giga.interval_pass (ok i hi).first).2 hh ht w).trans
    (mul_le_mul_of_nonneg_right g.error (sq_nonneg _))

/-- The two endpoint arrays on each side must match throughout the joins. -/
@[expose] def Both (p : Limits) (n : ℕ) : Prop :=
  ∃ s t u v, p.Segment false 0 n s t ∧ p.Segment true 0 n u v

theorem Both.evidence (g : Compatible p d) (h : Both p n) : Evidence d n := by
  obtain ⟨_,_,_,_,hf,hb⟩ := h
  obtain ⟨a,u,hu⟩ := extension g hf
  obtain ⟨b,v,hv⟩ := extension g hb
  exact ⟨a,b,u,v,hu,hv⟩

end SJSUQuadratic.Tensor
end
