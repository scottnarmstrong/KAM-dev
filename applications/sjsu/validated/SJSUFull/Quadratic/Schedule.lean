/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Quadratic.Growth
import Mathlib.Tactic.Linarith

/-!
Glue a list of blocks. Every boundary uses a common radius on both
sides. The node at a boundary must satisfy both sets of upper bounds.
-/

public section
noncomputable section
namespace SJSUQuadratic.Finite.Schedule

@[expose] def check : List Block → ℕ → ℚ → Bool
  | [], k, _ => k == 4000000
  | a::rest, k, r => a.ready r && check rest (k+a.steps) a.stop

@[expose] def covers (x : ℕ → Node) : List Block → ℕ → Prop
  | [], _ => True
  | a::rest, k => (∀ j, j ≤ a.steps → a.fits (x (k+j))) ∧ covers x rest (k+a.steps)

@[expose] def radius : List Block → ℚ → ℕ → ℚ
  | [], r, _ => r
  | a::rest, r, i =>
    if i < a.steps then a.point r i else radius rest a.stop (i-a.steps)

@[expose] def cap : List Block → ℕ → ℚ
  | [], _ => 0
  | a::rest, i => if i < a.steps then a.stop else cap rest (i-a.steps)

variable {a : Block} {rows : List Block} {k i : ℕ} {r : ℚ} {x : ℕ → Node}

theorem start (h : check rows k r = true) : radius rows r 0 = r := by
  cases rows with
  | nil => rfl
  | cons a rest =>
    rw [check,Bool.and_eq_true] at h
    rw [radius,ite_eq_left (Block.valid h.1).positive,Block.point_zero]

theorem within (h : check (a::rows) k r = true) (hi : i ≤ a.steps) :
    radius (a::rows) r i = a.point r i := by
  rw [check,Bool.and_eq_true] at h
  rcases hi.eq_or_lt with he|hl
  · rw [he,radius,ite_eq_right (lt_irrefl _),Nat.sub_self,start h.2,(Block.valid h.1).end_eq]
  rw [radius,ite_eq_left hl]

theorem length (h : check rows k r = true) : k ≤ 4000000 := by
  induction rows generalizing r k with
  | nil => rw [check,beq_iff_eq] at h; exact h.le
  | cons a rest ih =>
    rw [check,Bool.and_eq_true] at h
    exact (Nat.le_add_right _ _).trans (ih h.2)

structure Paid (x y : Node) (u v R : ℚ) : Prop where
  step : Scalar.Test x y u v R
  left : Block.safe x u
  right : Block.safe y v

theorem charges (h : check rows k r = true) (fits : covers x rows k)
    (ok : ∀ i, i ≤ 4000000 → (x i).Test) (hi : k+i < 4000000) :
    Paid (x (k+i)) (x (k+(i+1))) (radius rows r i) (radius rows r (i+1)) (cap rows i) := by
  induction rows generalizing r k i with
  | nil => rw [check,beq_iff_eq] at h; omega
  | cons a rest ih =>
    have hh := h
    rw [check,Bool.and_eq_true] at hh
    rw [covers] at fits
    by_cases hj : i < a.steps
    · have ha := Block.valid hh.1
      have hx := ok (k+i) hi.le
      have hy := ok (k+(i+1)) (by omega)
      have fx := fits.1 i hj.le
      have fy := fits.1 (i+1) hj
      rw [within h hj.le,within h hj,cap,ite_eq_left hj]
      exact ⟨ha.step hx hy fx fy hj,ha.vertex hx fx hj.le,ha.vertex hy fy hj⟩
    have hg : ¬ i+1 < a.steps := by omega
    rw [radius,ite_eq_right hj,radius,ite_eq_right hg,cap,ite_eq_right hj]
    have hc := ih (k := k+a.steps) (i := i-a.steps) hh.2 fits.2 (by omega)
    rw [show i+1-a.steps = i-a.steps+1 by omega]
    rwa [show k+a.steps+(i-a.steps) = k+i by omega,
      show k+a.steps+(i-a.steps+1) = k+(i+1) by omega] at hc

end SJSUQuadratic.Finite.Schedule
end
