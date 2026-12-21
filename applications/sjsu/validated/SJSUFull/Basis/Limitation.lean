/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import SJSUFull.Basis.Flow
public import SJSUFull.Basis.RadiusForward
public import SJSUFull.Basis.RadiusBackward
import Mathlib.Tactic.Positivity

/-!
Separate the measured bounds for the central orbit from conditions on a
candidate frame. A gain function on the finite interval can be extended
outside it by clamping both arguments at the final time.
-/

public section
noncomputable section
namespace SJSUBasis.Radius.Flow

/-- Only four transfer estimates per pair, independent of the frame. -/
structure Measured (f : Flow) (s : Readings) : Prop where
  first : ∀ i < 199, (s i).a ≤ f.gain (left i 8) 0
  second : ∀ i < 199, (s i).b ≤ f.gain (right i 8) 0
  cross : ∀ i < 199, (s i).p ≤ f.gain (left i 8) (right i 8)
  back : ∀ i < 199, (s i).q ≤ f.gain (right i 8) (left i 8)

/-- The factors b and c apply at times i and j+1. The factor 1.01
allows a departure from the exact transported basis. -/
structure Fits (f : Flow) (x : Trial) : Prop where
  epoch : ∀ i < 4000000, f.gain i 0 ≤ (101/100) * x.b i * x.g
  pair : ∀ i < 4000000, ∀ j < 4000000,
    f.gain i (j+1) ≤ (101/100) * x.b i * x.c j

private theorem toLeft (i j : ℕ) : factor (left i 8) (left i j) = before j := by
  unfold factor left before
  exact congrArg (fun n : ℕ => (3/5:ℝ)^n) (by omega)

private theorem toRight (i j : ℕ) : factor (right i 8) (right i j) = before j := by
  unfold factor right left before
  exact congrArg (fun n : ℕ => (3/5:ℝ)^n) (by omega)

private theorem fromLeft (i j : ℕ) : factor (left i j+1) (left i 8) = after j := by
  unfold factor left after
  exact congrArg (fun n : ℕ => (3/5:ℝ)^n) (by omega)

private theorem fromRight (i j : ℕ) : factor (right i j+1) (right i 8) = after j := by
  unfold factor right left after
  exact congrArg (fun n : ℕ => (3/5:ℝ)^n) (by omega)

variable {f : Flow} {x : Trial} {s : Readings}

theorem observations (h : Measured f s) (k : Fits f x) {i j : ℕ} (hi : i < 199)
    (hj : j < 17) : Observed x (s i) i j := by
  obtain ⟨hl,hr⟩ := limits hi hj
  obtain ⟨hla,hra⟩ := limits hi (show 8 < 17 by decide)
  have hb : 0 ≤ before j := by unfold before; positivity
  have ha : 0 ≤ after j := by unfold after; positivity
  constructor
  · apply (mul_le_mul_of_nonneg_right (h.first i hi) hb).trans
    rw [← toLeft i]
    exact (f.shiftOutput (by omega) (by omega) 0).trans (k.epoch _ (by omega))
  · apply (mul_le_mul_of_nonneg_right (h.second i hi) hb).trans
    rw [← toRight i]
    exact (f.shiftOutput (by omega) (by omega) 0).trans (k.epoch _ (by omega))
  · apply (mul_le_mul_of_nonneg_right (h.cross i hi) (mul_nonneg hb ha)).trans
    rw [← toLeft i,← fromRight i]
    exact (f.shifted (by omega) (by omega) (by omega) (by omega)).trans
      (k.pair _ (by omega) _ (by omega))
  · apply (mul_le_mul_of_nonneg_right (h.back i hi) (mul_nonneg hb ha)).trans
    rw [← toRight i,← fromLeft i]
    exact (f.shifted (by omega) (by omega) (by omega) (by omega)).trans
      (k.pair _ (by omega) _ (by omega))

theorem exclude (h : Measured f s) (a : verify s = true) (adm : x.Admissible)
    (k : Fits f x) : False :=
  excluded a x adm (fun _ hi _ hj => observations h k hi hj)

theorem forward_limit (h : Measured f RadiusForward.data) (adm : x.Admissible)
    (k : Fits f x) : False :=
  exclude h RadiusForward.passes adm k

theorem backward_limit (h : Measured f RadiusBackward.data) (adm : x.Admissible)
    (k : Fits f x) : False :=
  exclude h RadiusBackward.passes adm k

end SJSUBasis.Radius.Flow
end
