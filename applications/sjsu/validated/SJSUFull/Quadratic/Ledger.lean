/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Records
public import SJSUFull.Quadratic.Boxes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Numerical summary for a full run. The first inverse and second
variation can have considerably better bounds at the epoch than the
worst bounds needed in the first block.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite
open SJSUAnalysis SJSURational

structure Ledger where
  rows : List Block
  C : ℚ
  H : ℚ
  r : ℚ
  s : ℚ

namespace Ledger
variable {d : Ledger} {a : Records} {x : Rectangle} {P : Square 2}
variable {p : Point 2} {ρ : ℚ}

@[expose] def check (d : Ledger) :=
  Schedule.check d.rows 0 d.r &&
    decide (0 ≤ d.s ∧ 0 ≤ d.r ∧ d.C*(2*d.H*d.r) < 1 ∧ d.s+d.C*(d.H*d.r^2) ≤ d.r)

structure Matches (d : Ledger) (a : Records) : Prop where
  pass : a.Pass d.rows
  inverse : (a.node 0).C ≤ d.C
  bend : (a.node 0).H ≤ d.H

@[expose] def witness (d : Ledger) (a : Records) := a.witness d.rows d.r

structure Started (d : Ledger) (a : Records) : Prop where
  tests : (d.witness a).Tests
  nonnegative : 0 ≤ d.s
  radius : 0 ≤ (d.witness a).r 0
  factor : Scalar.rate (a.node 0) ((d.witness a).r 0) < 1
  bound : d.s+(a.node 0).C*((a.node 0).H*((d.witness a).r 0)^2) ≤ (d.witness a).r 0

theorem Matches.start (h : d.Matches a) (ok : d.check = true) : d.Started a := by
  rw [check,Bool.and_eq_true] at ok
  obtain ⟨hs,hr,hf,hb⟩ := of_decide_eq_true ok.2
  have he : (d.witness a).r 0 = d.r := Schedule.start ok.1
  have hc : 0 ≤ (a.node 0).C := by unfold Node.C; positivity
  have hp := (h.pass.controls 0 (Nat.zero_le _)).nonneg
  have hc' := hc.trans h.inverse
  have hh := h.bend
  have hi := h.inverse
  refine ⟨h.pass.tests ok.1,hs,he.symm ▸ hr,?_,?_⟩
  · rw [he,Scalar.rate]
    exact (mul_le_mul hi (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by norm_num)) hr) (by positivity) hc').trans_lt hf
  rw [he]
  exact (add_le_add le_rfl (mul_le_mul hi
    (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) (by positivity) hc')).trans hb

theorem Matches.project (h : d.Matches a) (ok : d.check = true)
    (inv : matrixMul (a.node 0).point.F P = eye 2)
    (rows : ∀ i, x.bound (a.node 0).point.z P i ≤ d.s) :
    x.Entry (d.witness a) P d.s := by
  have e := h.start ok
  exact ⟨e.tests,inv,rows,e.nonnegative,e.radius,e.factor,e.bound⟩

theorem Matches.enter (h : d.Matches a) (ok : d.check = true)
    (ini : (a.node 0).point.z = p) (hr : 0 ≤ ρ) (margin : d.C*(ρ+1/2^160) ≤ d.s) :
    Entry (d.witness a) p ρ := by
  have e := h.start ok
  have hn := (mul_le_mul_of_nonneg_right h.inverse (by positivity : 0 ≤ ρ+1/2^160)).trans margin
  exact ⟨e.tests,ini,e.radius,e.factor,(add_le_add hn le_rfl).trans e.bound⟩

end Ledger
end SJSUQuadratic.Finite
end
