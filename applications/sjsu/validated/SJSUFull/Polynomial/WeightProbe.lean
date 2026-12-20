/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.Segments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The integer radial predicate implies every real radial hypothesis. -/
public section
noncomputable section
namespace SJSUPacked
open Set SJSUAnalysis SJSUAnalysis.Edge

@[expose] def radialPath (x v : Plane) (w : List Int) : Radial.Functions :=
  ⟨fun t ↦ sqLen (x t),actual w 160,changeSq x v,actual (derivative w) 160⟩

@[expose] def radialProbe (d u z : Line) (w : List Int) (m : ℤ) (star : Bool) :=
  radial (square d) (squareP d u) (pack w) (pack (derivative w)) (squareZ z)
    (w[0]?.getD 0) m star

variable {x v : Plane} {d u z : Line} {w : List Int} {κ : ℝ} {m : ℤ} {star : Bool}

theorem weight_change (seg : Segment x v d u z) (hw : checked w 72 162 = true)
    (test : bound (2*square d*pack (derivative w)+3*squareP d u*pack w) 219 (480-122) = true)
    {t : ℝ} (ht : t ∈ window) :
    |Radial.defect (sqLen (x t)) (actual w 160 t) (changeSq x v t)
      (actual (derivative w) 160 t)| ≤ planarTolerance.differential := by
  have hh := (((seg.squares.times 2).mul (Code.checked_d (n := 71) 160 hw))).add
    ((seg.squaresP.times 3).mul (Code.checked_num 160 hw))
  simp only [Int.cast_ofNat] at hh
  have h := hh.error (by decide +kernel) 122 (by decide) (by decide +kernel) test (window_abs ht)
  exact h.trans (by norm_num [planarTolerance])

theorem radial_pass (seg : Segment x v d u z)
    (hk : κ ∈ Icc (39:ℝ) 40) (hm : |κ - (m:ℝ)/2^160| ≤ 1/2^160)
    (hw : checked w 72 162 = true) (test : radialProbe d u z w m star = true) :
    Radial.Tests κ x (radialPath x v w) (lower star) planarTolerance.initial
      planarTolerance.differential planarTolerance.square := by
  simp only [radialProbe,radial,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨⟨⟨hl,hu⟩,hlane⟩,hp⟩,hz⟩,hd⟩ := test
  refine ⟨fun _ ht ↦ range_of_test (star := star) seg.squares seg.squaresZ hl hu hlane
    (window_abs ht), ?_,?_,?_, fun t _ ↦ seg.squaresDeriv t,
    fun t _ ↦ actual_diff w _ t, fun _ ht ↦ weight_change seg hw hd ht⟩
  · intro t _
    change |sqLen (x t) - sqLen (x t)| ≤ _
    norm_num [planarTolerance]
  · change 0 ≤ actual w 160 0
    rw [actual_zero]
    exact div_nonneg (by exact_mod_cast hp.le) (by positivity)
  change |sqLen (x 0)^3 * actual w 160 0 ^ 2 - κ^2| ≤ _
  rw [seg.squaresZ,actual_zero]
  apply radial_initial (squareZ z) (w[0]?.getD 0) m hk hm
  assumption

end SJSUPacked
end
