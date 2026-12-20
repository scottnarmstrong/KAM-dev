/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Polynomial.WeightedTest
public import SJSUFull.Polynomial.Tracks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The squared separation may itself be a rounded polynomial. It is
supplied at scale 2^320, padded at the high end to length 149. -/
public section
noncomputable section
namespace SJSUPacked.SumTest
open Set SJSUAnalysis SJSUAnalysis.Edge

@[expose] def first (s : List ℤ) := s[0]?.getD 0

@[expose] def radius (s w : List ℤ) : Radial.Functions :=
  ⟨actual s 320,actual w 160,actual (derivative s) 320,actual (derivative w) 160⟩

@[expose] def algebraic (s w : List ℤ) (m : ℤ) :=
  ((first s)^3*(first w)^2-m^2*2^960).natAbs ≤ 2^(1280-126)

structure RadiusTest (d : Line) (s w : List ℤ) (m : ℤ) (star : Bool) : Prop where
  grid : checked s 148 330 = true
  weight : checked w 72 162 = true
  lower : (if star then 22 else 10 : ℤ)*2^320 < first s
  upper : first s ≤ 1024*2^320
  range : lanes (pack s-first s) 148 (capAt star (first s)) 1 = true
  close : weighted (pack s-square d) 148 320 15 (10^38) = true
  initial : algebraic s w m
  positive : 0 < first w
  differential : weighted (2*pack s*pack (derivative w)+3*pack (derivative s)*pack w)
    219 480 2 (10^34) = true

variable {x v : Plane} {d u z : Line} {s w : List ℤ} {κ : ℝ} {m : ℤ} {star : Bool}

theorem RadiusTest.change (h : RadiusTest d s w m star) {t : ℝ} (ht : t ∈ window) :
    |Radial.defect (actual s 320 t) (actual w 160 t) (actual (derivative s) 320 t)
      (actual (derivative w) 160 t)| ≤ planarTolerance.differential := by
  have hh := ((((Code.checked_num 320 h.grid).times 2).mul
    (Code.checked_d (n := 71) 160 h.weight))).add
      (((Code.checked_d (n := 147) 320 h.grid).times 3).mul (Code.checked_num 160 h.weight))
  simp only [Int.cast_ofNat] at hh
  have he := hh.total_error (by decide +kernel) (by decide +kernel) h.differential (window_abs ht)
  exact he.trans (by norm_num [planarTolerance])

theorem RadiusTest.pass (h : RadiusTest d s w m star) (seg : Segment x v d u z)
    (hk : κ ∈ Icc (39:ℝ) 40) (hm : |κ - (m:ℝ)/2^160| ≤ 1/2^160) :
    Radial.Tests κ x (radius s w) (SJSUPacked.lower star) planarTolerance.initial
      planarTolerance.differential planarTolerance.square := by
  have hs := Code.checked_num 320 h.grid
  refine ⟨fun _ ht ↦ range_of_test (star := star) (hs.cap (by decide +kernel))
    (actual_zero _ _) h.lower h.upper h.range (window_abs ht), ?_,?_,?_,
    fun t _ ↦ actual_diff s _ t, fun t _ ↦ actual_diff w _ t, fun _ ↦ h.change⟩
  · intro t ht
    have he := (hs.sub seg.squares).total_error (by decide +kernel)
      (by decide +kernel) h.close (window_abs ht)
    exact he.trans (by norm_num [planarTolerance])
  · change 0 ≤ actual w 160 0
    rw [actual_zero]
    exact div_nonneg (by exact_mod_cast h.positive.le) (by positivity)
  change |(actual s 320 0)^3 * actual w 160 0 ^ 2 - κ^2| ≤ _
  rw [actual_zero,actual_zero]
  exact radial_initial (first s) (first w) m hk hm h.initial

end SJSUPacked.SumTest
end
