/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.RadialStart
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A planar edge and the exact sum of squares represented in the probes. -/
public section
noncomputable section
namespace SJSUPacked
open Set SJSUAnalysis SJSUAnalysis.Edge

abbrev Line := Fin 2 → ℤ
abbrev Plane := ℝ → Vec 2

@[expose] def square (d : Line) := d 0 * d 0 + d 1 * d 1
@[expose] def squareZ (d : Line) := d 0 ^ 2 + d 1 ^ 2
@[expose] def squareP (d u : Line) := 2 * (d 0 * u 0 + d 1 * u 1)
@[expose] def changeSq (x v : Plane) (t : ℝ) := 2*dot (x t) (v t)

structure Segment (x v : Plane) (d u z : Line) : Prop where
  pos : ∀ i, Code (fun t ↦ x t i) (d i) 74 160 (2^173)
  vel : ∀ i, Code (fun t ↦ v t i) (u i) 73 160 (2^180)
  start : ∀ i, x 0 i = (z i : ℝ)/2^160
  deriv : ∀ i t, HasDerivAt (fun s ↦ x s i) (v t i) t

variable {x v y w : Plane} {d u z a b c : Line}

theorem Segment.squares (h : Segment x v d u z) :
    Code (fun t ↦ sqLen (x t)) (square d) 148 320 (2^347) := by
  have hh := ((h.pos 0).mul (h.pos 0)).add ((h.pos 1).mul (h.pos 1))
  have eq : (fun t ↦ sqLen (x t)) =
      (fun t ↦ x t 0 * x t 0 + x t 1 * x t 1) := by
    funext t
    rw [sqLen,Fin.sum_univ_two,sq,sq]
  rw [eq]
  exact hh.cap (by decide +kernel)

theorem Segment.squaresP (h : Segment x v d u z) :
    Code (changeSq x v) (squareP d u) 147 320 (2^355) := by
  have hh := (((h.pos 0).mul (h.vel 0)).add ((h.pos 1).mul (h.vel 1))).times 2
  rw [Int.cast_ofNat] at hh
  have eq : changeSq x v =
      (fun t ↦ 2*(x t 0 * v t 0 + x t 1 * v t 1)) := by
    funext t
    rw [changeSq,dot,Fin.sum_univ_two]
  rw [eq]
  exact hh.cap (by decide +kernel)

theorem Segment.squaresZ (h : Segment x v d u z) :
    sqLen (x 0) = ((squareZ z : ℤ):ℝ)/2^320 := by
  rw [sqLen,Fin.sum_univ_two,h.start,h.start,squareZ,Int.cast_add,Int.cast_pow,
    Int.cast_pow,div_pow,div_pow,← add_div,← pow_mul]

theorem Segment.squaresDeriv (h : Segment x v d u z) (t : ℝ) :
    HasDerivAt (fun s ↦ sqLen (x s)) (changeSq x v t) t := by
  have hh := ((h.deriv 0 t).mul (h.deriv 0 t)).add ((h.deriv 1 t).mul (h.deriv 1 t))
  have eq : (fun s ↦ sqLen (x s)) =
      (fun s ↦ x s 0 * x s 0 + x s 1 * x s 1) := by
    funext s
    rw [sqLen,Fin.sum_univ_two,sq,sq]
  rw [eq,changeSq,dot,Fin.sum_univ_two]
  convert hh using 1
  ring

theorem window_abs {t : ℝ} (ht : t ∈ window) : |t| ≤ 1/4 :=
  (abs_of_nonneg ht.1).trans_le ht.2

end SJSUPacked
end
