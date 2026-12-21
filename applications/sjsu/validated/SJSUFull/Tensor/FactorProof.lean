/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.Checks
public import SJSUFull.Tensor.Accuracy
public import SJSUFull.Batched.Laws
import Mathlib.Tactic.NormNum

/-!
Derive the four polynomial inequalities on every edge from finite sums
of absolute coefficients. The numerator has degree at most 240 and
the cleared identity has degree at most 366.
-/

public section
noncomputable section
namespace SJSUQuadratic.Tensor
open SJSUAnalysis SJSUAnalysis.Edge SJSUPacked
open SJSUReplay (Jet all2_true all3_true all12_true)

theorem digits_eq (x : List Int) : digits x = pack x := by
  rw [digits,SJSUReplay.Batched.pack_eq,SJSUReplay.encode_eq]

theorem stored_eq (x : Track) : stored x = coded x := by
  funext i a
  exact digits_eq _

theorem cost_eq (p : ℤ) (n e a b : ℕ) :
    SJSUReplay.weighted 895 p n e a b = weighted p n e a b := by
  rw [SJSUReplay.weighted_eq,SJSUReplay.total_eq,weighted]

@[expose] def values (h : Series4) (t : ℝ) : Four := fun i j ↦ actual (h i j) 96 t

@[expose] def Factors.values (h : Factors) (t : ℝ) : Matrices :=
  ⟨fun i ↦ Tensor.values (h.sun i) t,fun i k ↦ Tensor.values (h.pair i k) t⟩

theorem numerator_code {q : SJSUPacked.Plane} {d : Line} (p : Ten.Segment q d)
    (i j : Axis) :
    Code (fun t ↦ numerator (q t) i j) (scaleNumerator d i j) 240 480 (2^526) := by
  have hh := ((((p.pos i).mul (p.pos i)).times 15).sub
    (p.squares.times (if i = j then 9 else 3))).mul (p.pos j)
  simp only [Int.cast_ite,Int.cast_ofNat] at hh
  simp only [numerator,pow_two]
  exact hh.cap (by split <;> decide +kernel)

theorem factor_ok {q : SJSUPacked.Plane} {d : Line} {h : Series4} {w : List Int}
    (p : Ten.Segment q d) (hw : checked w 78 162 = true)
    (ok : factorTest d w h = true) {t : ℝ} (ht : t ∈ window) :
    ComponentTest (q t) (actual w 160 t) (values h t) := by
  intro i j
  have h₀ := all2_true (all2_true ok i) j
  rw [Bool.and_eq_true,componentCost,cost_eq,digits_eq,digits_eq] at h₀
  have a := (((p.squares.mul p.squares).times 2).mul (Code.checked_num 96 h₀.1)).sub
    (((Code.checked_num 160 hw).mul (numerator_code p i j)).promote 96)
  have he := a.total_error (by decide +kernel) (by decide +kernel) h₀.2 (window_abs ht)
  simpa only [values,pow_two,Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,Nat.cast_pow] using he

variable {d : Jet} {h : Factors}

theorem factor_grids (ok : factors d h = true) :
    (∀ i a b, checked (h.sun i a b) 46 99 = true) ∧
    ∀ i j, i ≠ j → ∀ a b, checked (h.pair i j a b) 46 99 = true := by
  rw [factors,Bool.and_eq_true] at ok
  constructor
  · intro i a b
    exact (Bool.and_eq_true _ _ |>.mp (all2_true (all2_true (all3_true ok.1 i) a) b)).1
  intro i j ne a b
  have ht := all3_true (all3_true ok.2 i) j
  simp only [ne,decide_false,Bool.false_or] at ht
  exact (Bool.and_eq_true _ _ |>.mp (all2_true (all2_true ht a) b)).1

theorem verified (p : Giga.Probes SJSUReplay.solar massesI d.x d.y d.family d.squares)
    (ok : factors d h = true) {t : ℝ} (ht : t ∈ window) :
    Verified (h.values t) (SumTest.edges d.squares d.family) (path d.data) t := by
  simp only [factors,stored_eq,Bool.and_eq_true] at ok
  constructor
  · intro i
    exact factor_ok (Ten.point_segment p.stateGrid i) (p.tests.sun i).radial.weight
      (all3_true ok.1 i) ht
  intro i k ne
  have hh := all3_true (all3_true ok.2 i) k
  simp only [ne,decide_false,Bool.false_or] at hh
  exact factor_ok (Ten.point_pair p.stateGrid i k) (p.tests.pair i k ne).radial.weight hh ht

end SJSUQuadratic.Tensor
end
