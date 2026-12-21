/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Tensor.FactorProof
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
Verification of the mixed terms in the second variation, using the
signed polynomial encodings of the same center, first variation and
edge functions as the strict first-order check.
-/

public section
noncomputable section
namespace SJSUQuadratic.Tensor
open SJSUAnalysis SJSUPacked
open SJSUReplay (Jet all2_true all3_true all12_true)

variable {h : Factors} {d : Jet} {x y z : Track} {t : ℝ}

theorem cross_code {g : Series4} {u v : SJSUPacked.Plane} {b c : Line}
    (hg : ∀ i j, checked (g i j) 46 99 = true)
    (hu : ∀ i, Code (fun r ↦ u r i) (b i) 48 96 (2^106))
    (hv : ∀ i, Code (fun r ↦ v r i) (c i) 48 96 (2^106)) (a : Axis) :
    Code (fun r ↦ applyFour (values g r) (u r) (v r) a) (crossTerm g b c a)
      142 288 (2^322) := by
  have middle (i j : Axis) := (Code.checked_num 96 (hg i j)).mul
    (((hu 0).mul (hv 1)).add ((hu 1).mul (hv 0)))
  have total (i j : Axis) :=
    (((Code.checked_num 96 (hg 0 a)).mul ((hu 0).mul (hv 0))).add (middle i j)).add
      ((Code.checked_num 96 (hg 1 a)).mul ((hu 1).mul (hv 1)))
  simp only [applyFour,row,values,crossTerm,digits_eq]
  by_cases ha : a = 0
  · simp only [ite_eq_left ha]
    exact (total 0 1).cap (by decide +kernel)
  simp only [ite_eq_right ha]
  exact (total 1 0).cap (by decide +kernel)

@[expose] def crossI (h : Factors) (x y : Track) (a : Axis) (k : Fin 3) :=
  crossTerm (h.sun k) (coded x k) (coded y k) a

@[expose] def relativeI (h : Factors) (x y : Track) (a : Axis) (i k : Fin 3) :=
  crossTerm (h.pair i k) (coded x i-coded x k) (coded y i-coded y k) a

theorem mixed_code (hx : OnGrid x 48 99) (hy : OnGrid y 48 99)
    (ok : factors d h = true) (i : Fin 3) (a : Axis) :
    Code (fun r ↦ -approximate (h.values r) (mass massesI) (atTime x 96 r)
      (atTime y 96 r) i a) (combination massesI i (crossI h x y a) (relativeI h x y a i))
      142 448 (6*(2^322*2^160)) := by
  let f (r : ℝ) : Configuration 2 := fun l ↦
    applyFour (values (h.sun l) r) (atTime x 96 r l) (atTime y 96 r l)
  let g (r : ℝ) : Mutual 2 := fun l j ↦ applyFour (values (h.pair l j) r)
    (atTime x 96 r l-atTime x 96 r j) (atTime y 96 r l-atTime y 96 r j)
  apply assembled (f := f) (g := g) mass_size
  · intro l
    apply cross_code (u := point x 96 l) (v := point y 96 l) ((factor_grids ok).1 l)
    · exact fun b ↦ (Code.checked_num 96 (hx l b)).cap (by decide +kernel)
    exact fun b ↦ (Code.checked_num 96 (hy l b)).cap (by decide +kernel)
  intro l ne
  apply cross_code (u := pairPoint x 96 i l) (v := pairPoint y 96 i l)
    ((factor_grids ok).2 i l ne)
  · exact fun b ↦ ((Code.checked_num 96 (hx i b)).sub
      (Code.checked_num 96 (hx l b))).cap (by decide +kernel)
  exact fun b ↦ ((Code.checked_num 96 (hy i b)).sub
    (Code.checked_num 96 (hy l b))).cap (by decide +kernel)

theorem linear_code (hz : OnGrid z 48 99)
    (hp : Giga.EdgeSums d.x SJSUReplay.solar d.squares d.family) (i : Fin 3) (a : Axis) :
    Code (fun r ↦ -approximateTangent (SumTest.edges d.squares d.family) (mass massesI)
      r (atTime z 96 r) i a)
      (combination massesI i (tangentI z d.family a) (mutualI z d.family a i))
      94 352 (6*(2^212*2^160)) := by
  let f (r : ℝ) : Configuration 2 := fun l ↦ action (d.sun l).j r (atTime z 96 r l)
  let g (r : ℝ) : Mutual 2 :=
    fun l j ↦ action (d.pair l j).j r (atTime z 96 r l - atTime z 96 r j)
  apply assembled (f := f) (g := g) mass_size
  · intro l
    apply Ten.action_code (z := point z 96 l) (d := coded z l) (hp.sun l).grid
    exact fun b ↦ (Code.checked_num 96 (hz l b)).cap (by decide +kernel)
  intro l ne
  apply Ten.action_code (z := pairPoint z 96 i l) (d := coded z i - coded z l)
    (hp.pair i l ne).grid
  exact fun b ↦ ((Code.checked_num 96 (hz i b)).sub
    (Code.checked_num 96 (hz l b))).cap (by decide +kernel)

theorem entry_pass (hx : OnGrid x 48 99) (hy : OnGrid y 48 99) (hz : OnGrid z 48 99)
    (hp : Giga.EdgeSums d.x SJSUReplay.solar d.squares d.family)
    (ok : factors d h = true) (i : Fin 3) (a : Axis)
    (test : entry d h x y z i a = true) (ht : t ∈ window) :
    |approximateTangent (SumTest.edges d.squares d.family) (mass massesI) t (atTime z 96 t) i a +
      approximate (h.values t) (mass massesI) (atTime x 96 t) (atTime y 96 t) i a -
      atTime (speed (speed z)) 96 t i a| ≤ 1/(3*10^12) := by
  have lin := linear_code hz hp i a
  have mix := mixed_code hx hy ok i a
  have sum := (((Code.checked_dd (n := 46) 96 (hz i a)).promote 352).add
    (lin.promote 96)).add mix
  simp only [entry,columnCost,cost_eq,stored_eq,response,digits_eq] at test
  have e := sum.total_error (num := 1) (den := 3*10^12) (by decide +kernel)
    (by decide +kernel) test (window_abs ht)
  rw [add_assoc,← neg_add] at e
  exact (sub_bound e).trans (by norm_num)

end SJSUQuadratic.Tensor
end
