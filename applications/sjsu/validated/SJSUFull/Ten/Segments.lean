/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.SumStep
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Encodings for degree 80 positions and degree 48 frame columns. -/

public section
noncomputable section
namespace SJSUPacked.Ten
open Set SJSUAnalysis SJSUAnalysis.Edge
open SJSUPacked.SumTest (Squares first radius edge edges)

structure Segment (x : Plane) (d : Line) : Prop where
  pos : ∀ i, Code (fun t ↦ x t i) (d i) 80 160 (2^173)

variable {x : Plane} {d : Line}

theorem Segment.squares (h : Segment x d) :
    Code (fun t ↦ sqLen (x t)) (square d) 160 320 (2^347) := by
  have hh := ((h.pos 0).mul (h.pos 0)).add ((h.pos 1).mul (h.pos 1))
  have eq : (fun t ↦ sqLen (x t)) =
      (fun t ↦ x t 0 * x t 0 + x t 1 * x t 1) := by
    funext t
    rw [sqLen,Fin.sum_univ_two,sq,sq]
  rw [eq]
  exact hh.cap (by decide +kernel)

theorem factor_code (seg : Segment x d) (i k : Fin 2) :
    Code (fun t ↦ factor (x t) i k) (factorInt d i k) 160 320 (2^349) := by
  by_cases h : i = k
  · have h₁ := seg.squares.sub (((seg.pos i).times 3).mul (seg.pos k))
    simp only [Int.cast_ofNat] at h₁
    simp only [factor,factorInt,ite_eq_left h]
    exact h₁.cap (by decide +kernel)
  have h₁ := ((seg.pos i).times (-3)).mul (seg.pos k)
  simp only [Int.cast_neg,Int.cast_ofNat] at h₁
  simp only [factor,factorInt,ite_eq_right h]
  exact h₁.cap (by decide +kernel)


theorem point_segment {p : Track} (h : OnGrid p 80 165) (i : Fin 3) :
    Segment (point p 160 i) (coded p i) where
  pos := fun a ↦ (Code.checked_num 160 (h i a)).cap (by decide +kernel)

theorem point_pair {p : Track} (h : OnGrid p 80 165) (i k : Fin 3) :
    Segment (pairPoint p 160 i k) (coded p i - coded p k) where
  pos := fun a ↦ ((Code.checked_num 160 (h i a)).sub
    (Code.checked_num 160 (h k a))).cap (by decide +kernel)

theorem position_col {t : ℝ} {y : Track} (hy : OnGrid y 48 99) (ht : t ∈ window) :
    ‖atTime y 96 t‖ ≤ 11 := by
  apply config_bound (by norm_num)
  intro i a
  have hh := geometric (checked_geom (hy i a)) (window_abs ht)
  rw [atTime,actual,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^96)]
  apply (div_le_div_of_nonneg_right hh (by positivity)).trans
  norm_num

theorem action_code {j : TwoMatrix} {z : Plane} {d : Line}
    (hj : ∀ a b, checked (j a b) 46 99 = true)
    (hy : ∀ b, Code (fun r ↦ z r b) (d b) 48 96 (2^106)) (a : Fin 2) :
    Code (fun r ↦ action j r (z r) a) (actionI j a d) 94 192 (2^212) := by
  have h₀ := (Code.checked_num 96 (hj a 0)).mul (hy 0)
  have h₁ := (Code.checked_num 96 (hj a 1)).mul (hy 1)
  exact (h₀.add h₁).cap (by decide +kernel)

end SJSUPacked.Ten
end
