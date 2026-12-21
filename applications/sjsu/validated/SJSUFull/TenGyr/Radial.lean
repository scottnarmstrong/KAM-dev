/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Ten.Range
public import SJSUFull.TenGyr.Initial
public import SJSUFull.Ten.Segments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Absolute weighted sums for the radial approximation. -/

public section
noncomputable section
namespace SJSUPacked.TenGyr
open Set SJSUAnalysis SJSUAnalysis.Edge
open SJSUPacked.SumTest (Squares first)

@[expose] def radius (s w : List ℤ) : Radial.Functions :=
  ⟨actual s 320,actual w 192,actual (derivative s) 320,actual (derivative w) 192⟩

@[expose] def algebraic (s w : List ℤ) (m : ℤ) :=
  ((first s)^3*(first w)^2-m^2*2^1024).natAbs ≤ 2^(1344-155)

structure RadiusTest (d : Line) (s w : List ℤ) (m : ℤ) (star : Bool) : Prop where
  grid : checked s 160 330 = true
  weight : checked w 78 194 = true
  lower : (if star then 22 else 10 : ℤ)*2^320 < first s
  upper : first s ≤ 1024*2^320
  range : lanes (pack s-first s) 160 (capAt star (first s)) 1 = true
  close : weighted (pack s-square d) 160 320 1 (10^52) = true
  initial : algebraic s w m
  positive : 0 < first w
  differential : weighted (2*pack s*pack (derivative w)+3*pack (derivative s)*pack w)
    237 512 2 (10^48) = true

variable {x : Plane} {d : Line} {s w : List ℤ} {κ : ℝ} {m : ℤ} {star : Bool}

theorem RadiusTest.change (h : RadiusTest d s w m star) {t : ℝ} (ht : t ∈ window) :
    |Radial.defect (actual s 320 t) (actual w 192 t) (actual (derivative s) 320 t)
      (actual (derivative w) 192 t)| ≤ tenGyrTolerance.differential := by
  have hh := ((((Code.checked_num 320 h.grid).times 2).mul
    (Code.checked_d (n := 77) 192 h.weight))).add
      (((Code.checked_d (n := 159) 320 h.grid).times 3).mul (Code.checked_num 192 h.weight))
  simp only [Int.cast_ofNat] at hh
  have he := hh.total_error (by decide +kernel) (by decide +kernel) h.differential (window_abs ht)
  exact he.trans (by norm_num [tenGyrTolerance])

theorem RadiusTest.pass (h : RadiusTest d s w m star) (seg : Ten.Segment x d)
    (hk : κ ∈ Icc (39:ℝ) 40) (hm : |κ - (m:ℝ)/2^160| ≤ 1/2^160) :
    Radial.Tests κ x (radius s w) (SJSUPacked.lower star) tenGyrTolerance.initial
      tenGyrTolerance.differential tenGyrTolerance.square := by
  have hs := Code.checked_num 320 h.grid
  refine ⟨fun _ ht ↦ Ten.range_of_test (star := star) (hs.cap (by decide +kernel))
    (actual_zero _ _) h.lower h.upper h.range (window_abs ht), ?_,?_,?_,
    fun t _ ↦ actual_diff s _ t, fun t _ ↦ actual_diff w _ t, fun _ ↦ h.change⟩
  · intro t ht
    have he := (hs.sub seg.squares).total_error (by decide +kernel)
      (by decide +kernel) h.close (window_abs ht)
    exact he.trans (by norm_num [tenGyrTolerance])
  · change 0 ≤ actual w 192 0
    rw [actual_zero]
    exact div_nonneg (by exact_mod_cast h.positive.le) (by positivity)
  change |(actual s 320 0)^3 * actual w 192 0 ^ 2 - κ^2| ≤ _
  rw [actual_zero,actual_zero]
  exact radial_initial (first s) (first w) m hk hm h.initial

end SJSUPacked.TenGyr
end
